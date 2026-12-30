// Lean compiler output
// Module: Lean.Meta.Tactic.Simp.LoopProtection
// Imports: public import Lean.Meta.Tactic.Simp.Types public import Lean.Linter.Init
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
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_MessageData_andList(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_warningAsError;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* l_Lean_MessageData_hint_x27(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Meta_Simp_UsedSimps_toArray(lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Origin_key(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
extern lean_object* l_Lean_Linter_linterMessageTag;
lean_object* lean_simp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Linter_linterSetsExt;
extern lean_object* l_Lean_Linter_instInhabitedLinterSetsState_default;
lean_object* l_Lean_instInhabitedPersistentEnvExtensionState___redArg(lean_object*);
lean_object* l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_Linter_getLinterValue(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Simp_SimpM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_SimpTheorem_getValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "linter"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "loopingSimpArgs"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(186, 218, 113, 226, 101, 176, 32, 79)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(127, 197, 78, 135, 53, 39, 179, 65)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 451, .m_capacity = 451, .m_length = 450, .m_data = "When enabled, `simp` will check if the theorems passed as simp arguments (`simp [thm1]`) are possibly looping in the current simp set.\n\nMore precisely, it tries to simplify the right-hand side of the theorem and complains if that fails, which it typically does because of running out of recursion depth.\n\nThis is a relatively expensive check, so it i disabled by default, and only run after a `simp` call actually failed with a recursion depth error."};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__6_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__6_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__6_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__7_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Simp"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__7_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__7_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__6_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__7_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(54, 38, 229, 237, 143, 62, 212, 6)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(203, 225, 37, 249, 29, 246, 11, 175)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(154, 143, 228, 91, 214, 79, 187, 139)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_linter_loopingSimpArgs;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__0;
static lean_once_cell_t l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__1;
static lean_once_cell_t l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_withFreshUsedTheorems___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_withFreshUsedTheorems(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_withFreshUsedTheorems___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "↓ "};
static const lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__1;
static const lean_string_object l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 4, .m_data = "↓ ← "};
static const lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__3;
static const lean_string_object l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "← "};
static const lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__1___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Simp_mkLoopWarningMsg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 95, .m_capacity = 95, .m_length = 94, .m_data = "You can disable a simp theorem from the default simp set by passing `- theoremName` to `simp`."};
static const lean_object* l_Lean_Meta_Simp_mkLoopWarningMsg___closed__0 = (const lean_object*)&l_Lean_Meta_Simp_mkLoopWarningMsg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Simp_mkLoopWarningMsg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_mkLoopWarningMsg___closed__1;
static lean_once_cell_t l_Lean_Meta_Simp_mkLoopWarningMsg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_mkLoopWarningMsg___closed__2;
static const lean_string_object l_Lean_Meta_Simp_mkLoopWarningMsg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Meta_Simp_mkLoopWarningMsg___closed__3 = (const lean_object*)&l_Lean_Meta_Simp_mkLoopWarningMsg___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Simp_mkLoopWarningMsg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_mkLoopWarningMsg___closed__4;
static const lean_string_object l_Lean_Meta_Simp_mkLoopWarningMsg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "Possibly looping simp theorem: `"};
static const lean_object* l_Lean_Meta_Simp_mkLoopWarningMsg___closed__5 = (const lean_object*)&l_Lean_Meta_Simp_mkLoopWarningMsg___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Simp_mkLoopWarningMsg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_mkLoopWarningMsg___closed__6;
static const lean_array_object l_Lean_Meta_Simp_mkLoopWarningMsg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Simp_mkLoopWarningMsg___closed__7 = (const lean_object*)&l_Lean_Meta_Simp_mkLoopWarningMsg___closed__7_value;
static const lean_string_object l_Lean_Meta_Simp_mkLoopWarningMsg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "Possibly caused by: "};
static const lean_object* l_Lean_Meta_Simp_mkLoopWarningMsg___closed__8 = (const lean_object*)&l_Lean_Meta_Simp_mkLoopWarningMsg___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Simp_mkLoopWarningMsg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_mkLoopWarningMsg___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_mkLoopWarningMsg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_mkLoopWarningMsg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_shouldCheckLoops(uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_shouldCheckLoops___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2_spec__6(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2_spec__6___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__6_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__7 = (const lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__7_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "This linter can be disabled with `set_option "};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__0 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__1;
static const lean_string_object l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " false`"};
static const lean_object* l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__2 = (const lean_object*)&l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__2_value;
static lean_once_cell_t l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Simp_checkLoops_spec__1_spec__2(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Simp_checkLoops_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_Meta_Simp_checkLoops_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_Meta_Simp_checkLoops_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Simp_checkLoops___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l_Lean_Meta_Simp_checkLoops___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Simp_checkLoops___lam__0___closed__0_value;
static const lean_string_object l_Lean_Meta_Simp_checkLoops___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "loopProtection"};
static const lean_object* l_Lean_Meta_Simp_checkLoops___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Simp_checkLoops___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Simp_checkLoops___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__6_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_Simp_checkLoops___lam__0___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_checkLoops___lam__0___closed__2_value_aux_0),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l_Lean_Meta_Simp_checkLoops___lam__0___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_checkLoops___lam__0___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Simp_checkLoops___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(166, 18, 104, 2, 176, 25, 65, 55)}};
static const lean_ctor_object l_Lean_Meta_Simp_checkLoops___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Simp_checkLoops___lam__0___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Simp_checkLoops___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(240, 184, 129, 165, 74, 170, 27, 160)}};
static const lean_object* l_Lean_Meta_Simp_checkLoops___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Simp_checkLoops___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Simp_checkLoops___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Simp_checkLoops___lam__0___closed__3 = (const lean_object*)&l_Lean_Meta_Simp_checkLoops___lam__0___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Simp_checkLoops___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_checkLoops___lam__0___closed__4;
static const lean_string_object l_Lean_Meta_Simp_checkLoops___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "loop protection for "};
static const lean_object* l_Lean_Meta_Simp_checkLoops___lam__0___closed__5 = (const lean_object*)&l_Lean_Meta_Simp_checkLoops___lam__0___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Simp_checkLoops___lam__0___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_checkLoops___lam__0___closed__6;
static const lean_string_object l_Lean_Meta_Simp_checkLoops___lam__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = ": got exception"};
static const lean_object* l_Lean_Meta_Simp_checkLoops___lam__0___closed__7 = (const lean_object*)&l_Lean_Meta_Simp_checkLoops___lam__0___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Simp_checkLoops___lam__0___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_checkLoops___lam__0___closed__8;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_checkLoops___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_checkLoops___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Simp_checkLoops___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_checkLoops___lam__1___closed__0;
static lean_once_cell_t l_Lean_Meta_Simp_checkLoops___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_checkLoops___lam__1___closed__1;
static lean_once_cell_t l_Lean_Meta_Simp_checkLoops___lam__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_checkLoops___lam__1___closed__2;
static lean_once_cell_t l_Lean_Meta_Simp_checkLoops___lam__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_checkLoops___lam__1___closed__3;
static lean_once_cell_t l_Lean_Meta_Simp_checkLoops___lam__1___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_checkLoops___lam__1___closed__4;
static lean_once_cell_t l_Lean_Meta_Simp_checkLoops___lam__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_checkLoops___lam__1___closed__5;
static lean_once_cell_t l_Lean_Meta_Simp_checkLoops___lam__1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Simp_checkLoops___lam__1___closed__6;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_checkLoops___lam__1(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_checkLoops___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_checkLoops(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_checkLoops___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_42_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4_));
v___x_43_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4_));
v___x_44_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4__spec__0(v___x_42_, v___x_43_, v___x_44_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4____boxed(lean_object* v_a_47_){
_start:
{
lean_object* v_res_48_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4_();
v_res_48_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_48_, 0, _res.v0);
}
return v_res_48_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___lam__0(lean_object* v_a_49_, lean_object* v_usedTheorems_50_, lean_object* v_a_x3f_51_){
_start:
{
lean_object* v___x_53_; lean_object* v_cache_54_; lean_object* v_hypCache_55_; lean_object* v_congrCache_56_; lean_object* v_dsimpCache_57_; lean_object* v_numSteps_58_; lean_object* v_diag_59_; lean_object* v_numRefused_60_; lean_object* v_refusal_x3f_61_; lean_object* v_resumeRewrite_x3f_62_; lean_object* v_lastRewrite_x3f_63_; lean_object* v_nextGuard_x3f_64_; lean_object* v___x_66_; uint8_t v_isShared_67_; uint8_t v_isSharedCheck_74_; 
v___x_53_ = lean_st_ref_take(v_a_49_);
v_cache_54_ = lean_ctor_get(v___x_53_, 0);
v_hypCache_55_ = lean_ctor_get(v___x_53_, 1);
v_congrCache_56_ = lean_ctor_get(v___x_53_, 2);
v_dsimpCache_57_ = lean_ctor_get(v___x_53_, 3);
v_numSteps_58_ = lean_ctor_get(v___x_53_, 5);
v_diag_59_ = lean_ctor_get(v___x_53_, 6);
v_numRefused_60_ = lean_ctor_get(v___x_53_, 7);
v_refusal_x3f_61_ = lean_ctor_get(v___x_53_, 8);
v_resumeRewrite_x3f_62_ = lean_ctor_get(v___x_53_, 9);
v_lastRewrite_x3f_63_ = lean_ctor_get(v___x_53_, 10);
v_nextGuard_x3f_64_ = lean_ctor_get(v___x_53_, 11);
v_isSharedCheck_74_ = !lean_is_exclusive(v___x_53_);
if (v_isSharedCheck_74_ == 0)
{
lean_object* v_unused_75_; 
v_unused_75_ = lean_ctor_get(v___x_53_, 4);
lean_dec(v_unused_75_);
v___x_66_ = v___x_53_;
v_isShared_67_ = v_isSharedCheck_74_;
goto v_resetjp_65_;
}
else
{
lean_inc(v_nextGuard_x3f_64_);
lean_inc(v_lastRewrite_x3f_63_);
lean_inc(v_resumeRewrite_x3f_62_);
lean_inc(v_refusal_x3f_61_);
lean_inc(v_numRefused_60_);
lean_inc(v_diag_59_);
lean_inc(v_numSteps_58_);
lean_inc(v_dsimpCache_57_);
lean_inc(v_congrCache_56_);
lean_inc(v_hypCache_55_);
lean_inc(v_cache_54_);
lean_dec(v___x_53_);
v___x_66_ = lean_box(0);
v_isShared_67_ = v_isSharedCheck_74_;
goto v_resetjp_65_;
}
v_resetjp_65_:
{
lean_object* v___x_68_; lean_object* v___x_70_; 
v___x_68_ = lean_box(0);
if (v_isShared_67_ == 0)
{
lean_ctor_set(v___x_66_, 4, v_usedTheorems_50_);
v___x_70_ = v___x_66_;
goto v_reusejp_69_;
}
else
{
lean_object* v_reuseFailAlloc_73_; 
v_reuseFailAlloc_73_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_73_, 0, v_cache_54_);
lean_ctor_set(v_reuseFailAlloc_73_, 1, v_hypCache_55_);
lean_ctor_set(v_reuseFailAlloc_73_, 2, v_congrCache_56_);
lean_ctor_set(v_reuseFailAlloc_73_, 3, v_dsimpCache_57_);
lean_ctor_set(v_reuseFailAlloc_73_, 4, v_usedTheorems_50_);
lean_ctor_set(v_reuseFailAlloc_73_, 5, v_numSteps_58_);
lean_ctor_set(v_reuseFailAlloc_73_, 6, v_diag_59_);
lean_ctor_set(v_reuseFailAlloc_73_, 7, v_numRefused_60_);
lean_ctor_set(v_reuseFailAlloc_73_, 8, v_refusal_x3f_61_);
lean_ctor_set(v_reuseFailAlloc_73_, 9, v_resumeRewrite_x3f_62_);
lean_ctor_set(v_reuseFailAlloc_73_, 10, v_lastRewrite_x3f_63_);
lean_ctor_set(v_reuseFailAlloc_73_, 11, v_nextGuard_x3f_64_);
v___x_70_ = v_reuseFailAlloc_73_;
goto v_reusejp_69_;
}
v_reusejp_69_:
{
lean_object* v___x_71_; uint8_t v_tag_72_; 
v___x_71_ = lean_st_ref_put(v_a_49_, v___x_70_);
v_tag_72_ = 0;
struct lean_results_1 _res = {v___x_68_, v_tag_72_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___lam__0___boxed(lean_object* v_a_76_, lean_object* v_usedTheorems_77_, lean_object* v_a_x3f_78_, lean_object* v___y_79_){
_start:
{
lean_object* v_res_80_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___lam__0(v_a_76_, v_usedTheorems_77_, v_a_x3f_78_);
v_res_80_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_80_, 0, _res.v0);
}
lean_dec(v_a_x3f_78_);
lean_dec(v_a_76_);
return v_res_80_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__0(void){
_start:
{
lean_object* v___x_81_; 
v___x_81_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_81_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__1(void){
_start:
{
lean_object* v___x_82_; lean_object* v___x_83_; 
v___x_82_ = lean_obj_once(&l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__0, &l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__0_once, _init_l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__0);
v___x_83_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_83_, 0, v___x_82_);
return v___x_83_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__2(void){
_start:
{
lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_84_ = lean_unsigned_to_nat(0u);
v___x_85_ = lean_obj_once(&l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__1, &l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__1_once, _init_l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__1);
v___x_86_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_86_, 0, v___x_85_);
lean_ctor_set(v___x_86_, 1, v___x_84_);
return v___x_86_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_withFreshUsedTheorems___redArg(lean_object* v_x_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_){
_start:
{
lean_object* v___x_96_; lean_object* v_usedTheorems_97_; lean_object* v___x_98_; lean_object* v_cache_99_; lean_object* v_hypCache_100_; lean_object* v_congrCache_101_; lean_object* v_dsimpCache_102_; lean_object* v_numSteps_103_; lean_object* v_diag_104_; lean_object* v_numRefused_105_; lean_object* v_refusal_x3f_106_; lean_object* v_resumeRewrite_x3f_107_; lean_object* v_lastRewrite_x3f_108_; lean_object* v_nextGuard_x3f_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_135_; 
v___x_96_ = lean_st_ref_get(v_a_90_);
v_usedTheorems_97_ = lean_ctor_get(v___x_96_, 4);
lean_inc_ref(v_usedTheorems_97_);
lean_dec(v___x_96_);
v___x_98_ = lean_st_ref_take(v_a_90_);
v_cache_99_ = lean_ctor_get(v___x_98_, 0);
v_hypCache_100_ = lean_ctor_get(v___x_98_, 1);
v_congrCache_101_ = lean_ctor_get(v___x_98_, 2);
v_dsimpCache_102_ = lean_ctor_get(v___x_98_, 3);
v_numSteps_103_ = lean_ctor_get(v___x_98_, 5);
v_diag_104_ = lean_ctor_get(v___x_98_, 6);
v_numRefused_105_ = lean_ctor_get(v___x_98_, 7);
v_refusal_x3f_106_ = lean_ctor_get(v___x_98_, 8);
v_resumeRewrite_x3f_107_ = lean_ctor_get(v___x_98_, 9);
v_lastRewrite_x3f_108_ = lean_ctor_get(v___x_98_, 10);
v_nextGuard_x3f_109_ = lean_ctor_get(v___x_98_, 11);
v_isSharedCheck_135_ = !lean_is_exclusive(v___x_98_);
if (v_isSharedCheck_135_ == 0)
{
lean_object* v_unused_136_; 
v_unused_136_ = lean_ctor_get(v___x_98_, 4);
lean_dec(v_unused_136_);
v___x_111_ = v___x_98_;
v_isShared_112_ = v_isSharedCheck_135_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_nextGuard_x3f_109_);
lean_inc(v_lastRewrite_x3f_108_);
lean_inc(v_resumeRewrite_x3f_107_);
lean_inc(v_refusal_x3f_106_);
lean_inc(v_numRefused_105_);
lean_inc(v_diag_104_);
lean_inc(v_numSteps_103_);
lean_inc(v_dsimpCache_102_);
lean_inc(v_congrCache_101_);
lean_inc(v_hypCache_100_);
lean_inc(v_cache_99_);
lean_dec(v___x_98_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_135_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
lean_object* v___x_113_; lean_object* v___x_115_; 
v___x_113_ = lean_obj_once(&l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__2, &l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__2_once, _init_l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__2);
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 4, v___x_113_);
v___x_115_ = v___x_111_;
goto v_reusejp_114_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v_cache_99_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v_hypCache_100_);
lean_ctor_set(v_reuseFailAlloc_134_, 2, v_congrCache_101_);
lean_ctor_set(v_reuseFailAlloc_134_, 3, v_dsimpCache_102_);
lean_ctor_set(v_reuseFailAlloc_134_, 4, v___x_113_);
lean_ctor_set(v_reuseFailAlloc_134_, 5, v_numSteps_103_);
lean_ctor_set(v_reuseFailAlloc_134_, 6, v_diag_104_);
lean_ctor_set(v_reuseFailAlloc_134_, 7, v_numRefused_105_);
lean_ctor_set(v_reuseFailAlloc_134_, 8, v_refusal_x3f_106_);
lean_ctor_set(v_reuseFailAlloc_134_, 9, v_resumeRewrite_x3f_107_);
lean_ctor_set(v_reuseFailAlloc_134_, 10, v_lastRewrite_x3f_108_);
lean_ctor_set(v_reuseFailAlloc_134_, 11, v_nextGuard_x3f_109_);
v___x_115_ = v_reuseFailAlloc_134_;
goto v_reusejp_114_;
}
v_reusejp_114_:
{
lean_object* v___x_116_; lean_object* v_r_117_; 
v___x_116_ = lean_st_ref_put(v_a_90_, v___x_115_);
lean_inc(v_a_94_);
lean_inc_ref(v_a_93_);
lean_inc(v_a_92_);
lean_inc_ref(v_a_91_);
lean_inc(v_a_90_);
lean_inc_ref(v_a_89_);
lean_inc(v_a_88_);
v_r_117_ = lean_apply_8(v_x_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_, lean_box(0));
if (lean_ptr_tag(v_r_117_) == 0)
{
lean_object* v_a_118_; lean_object* v___x_120_; uint8_t v_isShared_121_; uint8_t v_isSharedCheck_128_; 
v_a_118_ = lean_ctor_get(v_r_117_, 0);
v_isSharedCheck_128_ = !lean_is_exclusive(v_r_117_);
if (v_isSharedCheck_128_ == 0)
{
v___x_120_ = v_r_117_;
v_isShared_121_ = v_isSharedCheck_128_;
goto v_resetjp_119_;
}
else
{
lean_inc(v_a_118_);
lean_dec(v_r_117_);
v___x_120_ = lean_box(0);
v_isShared_121_ = v_isSharedCheck_128_;
goto v_resetjp_119_;
}
v_resetjp_119_:
{
lean_object* v___x_123_; 
lean_inc(v_a_118_);
if (v_isShared_121_ == 0)
{
lean_ctor_set_tag(v___x_120_, 1);
v___x_123_ = v___x_120_;
goto v_reusejp_122_;
}
else
{
lean_object* v_reuseFailAlloc_127_; 
v_reuseFailAlloc_127_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_127_, 0, v_a_118_);
v___x_123_ = v_reuseFailAlloc_127_;
goto v_reusejp_122_;
}
v_reusejp_122_:
{
lean_object* v___y_124_; uint8_t v___y_125_; uint8_t v_tag_126_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___lam__0(v_a_90_, v_usedTheorems_97_, v___x_123_);
v___y_124_ = _res.v0;
v___y_125_ = _res.v1;
}
lean_dec_ref(v___x_123_);
lean_dec(v___y_124_);
v_tag_126_ = 0;
struct lean_results_1 _res = {v_a_118_, v_tag_126_};
return _res;
}
}
}
else
{
lean_object* v_a_129_; lean_object* v___x_130_; lean_object* v___y_131_; uint8_t v___y_132_; uint8_t v_tag_133_; 
v_a_129_ = lean_ctor_get(v_r_117_, 0);
lean_inc(v_a_129_);
lean_dec_ref_known(v_r_117_, 1);
v___x_130_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___lam__0(v_a_90_, v_usedTheorems_97_, v___x_130_);
v___y_131_ = _res.v0;
v___y_132_ = _res.v1;
}
lean_dec(v___y_131_);
v_tag_133_ = 1;
struct lean_results_1 _res = {v_a_129_, v_tag_133_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___boxed(lean_object* v_x_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_){
_start:
{
lean_object* v_res_146_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_withFreshUsedTheorems___redArg(v_x_137_, v_a_138_, v_a_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_);
v_res_146_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_146_, 0, _res.v0);
}
lean_dec(v_a_144_);
lean_dec_ref(v_a_143_);
lean_dec(v_a_142_);
lean_dec_ref(v_a_141_);
lean_dec(v_a_140_);
lean_dec_ref(v_a_139_);
lean_dec(v_a_138_);
return v_res_146_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_withFreshUsedTheorems(lean_object* v_00_u03b1_147_, lean_object* v_x_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_){
_start:
{
lean_object* v___x_157_; lean_object* v_usedTheorems_158_; lean_object* v___x_159_; lean_object* v_cache_160_; lean_object* v_hypCache_161_; lean_object* v_congrCache_162_; lean_object* v_dsimpCache_163_; lean_object* v_numSteps_164_; lean_object* v_diag_165_; lean_object* v_numRefused_166_; lean_object* v_refusal_x3f_167_; lean_object* v_resumeRewrite_x3f_168_; lean_object* v_lastRewrite_x3f_169_; lean_object* v_nextGuard_x3f_170_; lean_object* v___x_172_; uint8_t v_isShared_173_; uint8_t v_isSharedCheck_196_; 
v___x_157_ = lean_st_ref_get(v_a_151_);
v_usedTheorems_158_ = lean_ctor_get(v___x_157_, 4);
lean_inc_ref(v_usedTheorems_158_);
lean_dec(v___x_157_);
v___x_159_ = lean_st_ref_take(v_a_151_);
v_cache_160_ = lean_ctor_get(v___x_159_, 0);
v_hypCache_161_ = lean_ctor_get(v___x_159_, 1);
v_congrCache_162_ = lean_ctor_get(v___x_159_, 2);
v_dsimpCache_163_ = lean_ctor_get(v___x_159_, 3);
v_numSteps_164_ = lean_ctor_get(v___x_159_, 5);
v_diag_165_ = lean_ctor_get(v___x_159_, 6);
v_numRefused_166_ = lean_ctor_get(v___x_159_, 7);
v_refusal_x3f_167_ = lean_ctor_get(v___x_159_, 8);
v_resumeRewrite_x3f_168_ = lean_ctor_get(v___x_159_, 9);
v_lastRewrite_x3f_169_ = lean_ctor_get(v___x_159_, 10);
v_nextGuard_x3f_170_ = lean_ctor_get(v___x_159_, 11);
v_isSharedCheck_196_ = !lean_is_exclusive(v___x_159_);
if (v_isSharedCheck_196_ == 0)
{
lean_object* v_unused_197_; 
v_unused_197_ = lean_ctor_get(v___x_159_, 4);
lean_dec(v_unused_197_);
v___x_172_ = v___x_159_;
v_isShared_173_ = v_isSharedCheck_196_;
goto v_resetjp_171_;
}
else
{
lean_inc(v_nextGuard_x3f_170_);
lean_inc(v_lastRewrite_x3f_169_);
lean_inc(v_resumeRewrite_x3f_168_);
lean_inc(v_refusal_x3f_167_);
lean_inc(v_numRefused_166_);
lean_inc(v_diag_165_);
lean_inc(v_numSteps_164_);
lean_inc(v_dsimpCache_163_);
lean_inc(v_congrCache_162_);
lean_inc(v_hypCache_161_);
lean_inc(v_cache_160_);
lean_dec(v___x_159_);
v___x_172_ = lean_box(0);
v_isShared_173_ = v_isSharedCheck_196_;
goto v_resetjp_171_;
}
v_resetjp_171_:
{
lean_object* v___x_174_; lean_object* v___x_176_; 
v___x_174_ = lean_obj_once(&l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__2, &l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__2_once, _init_l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__2);
if (v_isShared_173_ == 0)
{
lean_ctor_set(v___x_172_, 4, v___x_174_);
v___x_176_ = v___x_172_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v_cache_160_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v_hypCache_161_);
lean_ctor_set(v_reuseFailAlloc_195_, 2, v_congrCache_162_);
lean_ctor_set(v_reuseFailAlloc_195_, 3, v_dsimpCache_163_);
lean_ctor_set(v_reuseFailAlloc_195_, 4, v___x_174_);
lean_ctor_set(v_reuseFailAlloc_195_, 5, v_numSteps_164_);
lean_ctor_set(v_reuseFailAlloc_195_, 6, v_diag_165_);
lean_ctor_set(v_reuseFailAlloc_195_, 7, v_numRefused_166_);
lean_ctor_set(v_reuseFailAlloc_195_, 8, v_refusal_x3f_167_);
lean_ctor_set(v_reuseFailAlloc_195_, 9, v_resumeRewrite_x3f_168_);
lean_ctor_set(v_reuseFailAlloc_195_, 10, v_lastRewrite_x3f_169_);
lean_ctor_set(v_reuseFailAlloc_195_, 11, v_nextGuard_x3f_170_);
v___x_176_ = v_reuseFailAlloc_195_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
lean_object* v___x_177_; lean_object* v_r_178_; 
v___x_177_ = lean_st_ref_put(v_a_151_, v___x_176_);
lean_inc(v_a_155_);
lean_inc_ref(v_a_154_);
lean_inc(v_a_153_);
lean_inc_ref(v_a_152_);
lean_inc(v_a_151_);
lean_inc_ref(v_a_150_);
lean_inc(v_a_149_);
v_r_178_ = lean_apply_8(v_x_148_, v_a_149_, v_a_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_, lean_box(0));
if (lean_ptr_tag(v_r_178_) == 0)
{
lean_object* v_a_179_; lean_object* v___x_181_; uint8_t v_isShared_182_; uint8_t v_isSharedCheck_189_; 
v_a_179_ = lean_ctor_get(v_r_178_, 0);
v_isSharedCheck_189_ = !lean_is_exclusive(v_r_178_);
if (v_isSharedCheck_189_ == 0)
{
v___x_181_ = v_r_178_;
v_isShared_182_ = v_isSharedCheck_189_;
goto v_resetjp_180_;
}
else
{
lean_inc(v_a_179_);
lean_dec(v_r_178_);
v___x_181_ = lean_box(0);
v_isShared_182_ = v_isSharedCheck_189_;
goto v_resetjp_180_;
}
v_resetjp_180_:
{
lean_object* v___x_184_; 
lean_inc(v_a_179_);
if (v_isShared_182_ == 0)
{
lean_ctor_set_tag(v___x_181_, 1);
v___x_184_ = v___x_181_;
goto v_reusejp_183_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v_a_179_);
v___x_184_ = v_reuseFailAlloc_188_;
goto v_reusejp_183_;
}
v_reusejp_183_:
{
lean_object* v___y_185_; uint8_t v___y_186_; uint8_t v_tag_187_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___lam__0(v_a_151_, v_usedTheorems_158_, v___x_184_);
v___y_185_ = _res.v0;
v___y_186_ = _res.v1;
}
lean_dec_ref(v___x_184_);
lean_dec(v___y_185_);
v_tag_187_ = 0;
struct lean_results_1 _res = {v_a_179_, v_tag_187_};
return _res;
}
}
}
else
{
lean_object* v_a_190_; lean_object* v___x_191_; lean_object* v___y_192_; uint8_t v___y_193_; uint8_t v_tag_194_; 
v_a_190_ = lean_ctor_get(v_r_178_, 0);
lean_inc(v_a_190_);
lean_dec_ref_known(v_r_178_, 1);
v___x_191_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___lam__0(v_a_151_, v_usedTheorems_158_, v___x_191_);
v___y_192_ = _res.v0;
v___y_193_ = _res.v1;
}
lean_dec(v___y_192_);
v_tag_194_ = 1;
struct lean_results_1 _res = {v_a_190_, v_tag_194_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_withFreshUsedTheorems___boxed(lean_object* v_00_u03b1_198_, lean_object* v_x_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_){
_start:
{
lean_object* v_res_208_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_withFreshUsedTheorems(v_00_u03b1_198_, v_x_199_, v_a_200_, v_a_201_, v_a_202_, v_a_203_, v_a_204_, v_a_205_, v_a_206_);
v_res_208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_208_, 0, _res.v0);
}
lean_dec(v_a_206_);
lean_dec_ref(v_a_205_);
lean_dec(v_a_204_);
lean_dec_ref(v_a_203_);
lean_dec(v_a_202_);
lean_dec_ref(v_a_201_);
lean_dec(v_a_200_);
return v_res_208_;
}
}
static lean_object* _init_l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_210_ = ((lean_object*)(l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__0));
v___x_211_ = l_Lean_stringToMessageData(v___x_210_);
return v___x_211_;
}
}
static lean_object* _init_l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__3(void){
_start:
{
lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_213_ = ((lean_object*)(l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__2));
v___x_214_ = l_Lean_stringToMessageData(v___x_213_);
return v___x_214_;
}
}
static lean_object* _init_l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__5(void){
_start:
{
lean_object* v___x_216_; lean_object* v___x_217_; 
v___x_216_ = ((lean_object*)(l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__4));
v___x_217_ = l_Lean_stringToMessageData(v___x_216_);
return v___x_217_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg(lean_object* v_x_218_){
_start:
{
switch(lean_ptr_tag(v_x_218_))
{
case 0:
{
lean_object* v_declName_220_; uint8_t v_post_221_; uint8_t v_inv_222_; uint8_t v___x_223_; lean_object* v_r_224_; 
v_declName_220_ = lean_ctor_get(v_x_218_, 0);
lean_inc(v_declName_220_);
v_post_221_ = lean_ctor_get_uint8(v_x_218_, sizeof(void*)*1);
v_inv_222_ = lean_ctor_get_uint8(v_x_218_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v_x_218_, 1);
v___x_223_ = 0;
v_r_224_ = l_Lean_MessageData_ofConstName(v_declName_220_, v___x_223_);
if (v_post_221_ == 0)
{
if (v_inv_222_ == 0)
{
lean_object* v___x_225_; lean_object* v___x_226_; uint8_t v_tag_227_; 
v___x_225_ = lean_obj_once(&l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__1, &l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__1);
v___x_226_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_226_, 0, v___x_225_);
lean_ctor_set(v___x_226_, 1, v_r_224_);
v_tag_227_ = 0;
struct lean_results_1 _res = {v___x_226_, v_tag_227_};
return _res;
}
else
{
lean_object* v___x_228_; lean_object* v___x_229_; uint8_t v_tag_230_; 
v___x_228_ = lean_obj_once(&l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__3, &l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__3_once, _init_l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__3);
v___x_229_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_229_, 0, v___x_228_);
lean_ctor_set(v___x_229_, 1, v_r_224_);
v_tag_230_ = 0;
struct lean_results_1 _res = {v___x_229_, v_tag_230_};
return _res;
}
}
else
{
if (v_inv_222_ == 0)
{
uint8_t v_tag_231_; 
v_tag_231_ = 0;
struct lean_results_1 _res = {v_r_224_, v_tag_231_};
return _res;
}
else
{
lean_object* v___x_232_; lean_object* v___x_233_; uint8_t v_tag_234_; 
v___x_232_ = lean_obj_once(&l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__5, &l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__5_once, _init_l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__5);
v___x_233_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_233_, 0, v___x_232_);
lean_ctor_set(v___x_233_, 1, v_r_224_);
v_tag_234_ = 0;
struct lean_results_1 _res = {v___x_233_, v_tag_234_};
return _res;
}
}
}
case 1:
{
lean_object* v_fvarId_235_; lean_object* v___x_236_; lean_object* v___x_237_; uint8_t v_tag_238_; 
v_fvarId_235_ = lean_ctor_get(v_x_218_, 0);
lean_inc(v_fvarId_235_);
lean_dec_ref_known(v_x_218_, 1);
v___x_236_ = l_Lean_mkFVar(v_fvarId_235_);
v___x_237_ = l_Lean_MessageData_ofExpr(v___x_236_);
v_tag_238_ = 0;
struct lean_results_1 _res = {v___x_237_, v_tag_238_};
return _res;
}
case 2:
{
lean_object* v_ref_239_; lean_object* v___x_240_; uint8_t v_tag_241_; 
v_ref_239_ = lean_ctor_get(v_x_218_, 1);
lean_inc(v_ref_239_);
lean_dec_ref_known(v_x_218_, 2);
v___x_240_ = l_Lean_MessageData_ofSyntax(v_ref_239_);
v_tag_241_ = 0;
struct lean_results_1 _res = {v___x_240_, v_tag_241_};
return _res;
}
case 3:
{
lean_object* v_name_242_; lean_object* v___x_243_; uint8_t v_tag_244_; 
v_name_242_ = lean_ctor_get(v_x_218_, 0);
lean_inc(v_name_242_);
lean_dec_ref_known(v_x_218_, 1);
v___x_243_ = l_Lean_MessageData_ofName(v_name_242_);
v_tag_244_ = 0;
struct lean_results_1 _res = {v___x_243_, v_tag_244_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___boxed(lean_object* v_x_245_, lean_object* v___y_246_){
_start:
{
lean_object* v_res_247_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg(v_x_245_);
v_res_247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_247_, 0, _res.v0);
}
return v_res_247_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0(lean_object* v_x_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_){
_start:
{
return l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg(v_x_248_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___boxed(lean_object* v_x_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_){
_start:
{
lean_object* v_res_262_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0(v_x_256_, v___y_257_, v___y_258_, v___y_259_, v___y_260_);
v_res_262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_262_, 0, _res.v0);
}
lean_dec(v___y_260_);
lean_dec_ref(v___y_259_);
lean_dec(v___y_258_);
lean_dec_ref(v___y_257_);
return v_res_262_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1___closed__1(void){
_start:
{
lean_object* v___x_264_; lean_object* v___x_265_; 
v___x_264_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1___closed__0));
v___x_265_ = l_Lean_stringToMessageData(v___x_264_);
return v___x_265_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1(size_t v_sz_266_, size_t v_i_267_, lean_object* v_bs_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_){
_start:
{
uint8_t v___x_274_; 
v___x_274_ = lean_usize_dec_lt(v_i_267_, v_sz_266_);
if (v___x_274_ == 0)
{
uint8_t v_tag_275_; 
v_tag_275_ = 0;
struct lean_results_1 _res = {v_bs_268_, v_tag_275_};
return _res;
}
else
{
lean_object* v_v_276_; lean_object* v___x_277_; lean_object* v_bs_x27_278_; lean_object* v___y_279_; uint8_t v___y_280_; 
v_v_276_ = lean_array_uget(v_bs_268_, v_i_267_);
v___x_277_ = lean_unsigned_to_nat(0u);
v_bs_x27_278_ = lean_array_uset(v_bs_268_, v_i_267_, v___x_277_);
{
struct lean_results_1 _res = l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg(v_v_276_);
v___y_279_ = _res.v0;
v___y_280_ = _res.v1;
}
if (v___y_280_ == 0)
{
lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; size_t v___x_284_; size_t v___x_285_; lean_object* v___x_286_; 
v___x_281_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1___closed__1);
v___x_282_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_282_, 0, v___x_281_);
lean_ctor_set(v___x_282_, 1, v___y_279_);
v___x_283_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_283_, 0, v___x_282_);
lean_ctor_set(v___x_283_, 1, v___x_281_);
v___x_284_ = ((size_t)1ULL);
v___x_285_ = lean_usize_add(v_i_267_, v___x_284_);
v___x_286_ = lean_array_uset(v_bs_x27_278_, v_i_267_, v___x_283_);
v_i_267_ = v___x_285_;
v_bs_268_ = v___x_286_;
goto _start;
}
else
{
uint8_t v_tag_289_; 
lean_dec_ref(v_bs_x27_278_);
v_tag_289_ = 1;
struct lean_results_1 _res = {v___y_279_, v_tag_289_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1___boxed(lean_object* v_sz_290_, lean_object* v_i_291_, lean_object* v_bs_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_, lean_object* v___y_297_){
_start:
{
size_t v_sz_boxed_298_; size_t v_i_boxed_299_; lean_object* v_res_300_; 
v_sz_boxed_298_ = lean_unbox_usize(v_sz_290_);
lean_dec(v_sz_290_);
v_i_boxed_299_ = lean_unbox_usize(v_i_291_);
lean_dec(v_i_291_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1(v_sz_boxed_298_, v_i_boxed_299_, v_bs_292_, v___y_293_, v___y_294_, v___y_295_, v___y_296_);
v_res_300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_300_, 0, _res.v0);
}
lean_dec(v___y_296_);
lean_dec_ref(v___y_295_);
lean_dec(v___y_294_);
lean_dec_ref(v___y_293_);
return v_res_300_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins(lean_object* v_origins_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_){
_start:
{
size_t v_sz_307_; size_t v___x_308_; lean_object* v___y_309_; uint8_t v___y_310_; 
v_sz_307_ = lean_array_size(v_origins_301_);
v___x_308_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1(v_sz_307_, v___x_308_, v_origins_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_);
v___y_309_ = _res.v0;
v___y_310_ = _res.v1;
}
if (v___y_310_ == 0)
{
lean_object* v___x_311_; lean_object* v___x_312_; uint8_t v_tag_313_; 
v___x_311_ = lean_array_to_list(v___y_309_);
v___x_312_ = l_Lean_MessageData_andList(v___x_311_);
v_tag_313_ = 0;
struct lean_results_1 _res = {v___x_312_, v_tag_313_};
return _res;
}
else
{
uint8_t v_tag_314_; 
v_tag_314_ = 1;
struct lean_results_1 _res = {v___y_309_, v_tag_314_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins___boxed(lean_object* v_origins_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_){
_start:
{
lean_object* v_res_321_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins(v_origins_315_, v_a_316_, v_a_317_, v_a_318_, v_a_319_);
v_res_321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_321_, 0, _res.v0);
}
lean_dec(v_a_319_);
lean_dec_ref(v_a_318_);
lean_dec(v_a_317_);
lean_dec_ref(v_a_316_);
return v_res_321_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__0___redArg(lean_object* v_x_322_){
_start:
{
switch(lean_ptr_tag(v_x_322_))
{
case 0:
{
lean_object* v_declName_324_; uint8_t v_post_325_; uint8_t v_inv_326_; uint8_t v___x_327_; lean_object* v_r_328_; 
v_declName_324_ = lean_ctor_get(v_x_322_, 0);
lean_inc(v_declName_324_);
v_post_325_ = lean_ctor_get_uint8(v_x_322_, sizeof(void*)*1);
v_inv_326_ = lean_ctor_get_uint8(v_x_322_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v_x_322_, 1);
v___x_327_ = 0;
v_r_328_ = l_Lean_MessageData_ofConstName(v_declName_324_, v___x_327_);
if (v_post_325_ == 0)
{
if (v_inv_326_ == 0)
{
lean_object* v___x_329_; lean_object* v___x_330_; uint8_t v_tag_331_; 
v___x_329_ = lean_obj_once(&l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__1, &l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__1_once, _init_l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__1);
v___x_330_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_330_, 0, v___x_329_);
lean_ctor_set(v___x_330_, 1, v_r_328_);
v_tag_331_ = 0;
struct lean_results_1 _res = {v___x_330_, v_tag_331_};
return _res;
}
else
{
lean_object* v___x_332_; lean_object* v___x_333_; uint8_t v_tag_334_; 
v___x_332_ = lean_obj_once(&l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__3, &l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__3_once, _init_l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__3);
v___x_333_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_333_, 0, v___x_332_);
lean_ctor_set(v___x_333_, 1, v_r_328_);
v_tag_334_ = 0;
struct lean_results_1 _res = {v___x_333_, v_tag_334_};
return _res;
}
}
else
{
if (v_inv_326_ == 0)
{
uint8_t v_tag_335_; 
v_tag_335_ = 0;
struct lean_results_1 _res = {v_r_328_, v_tag_335_};
return _res;
}
else
{
lean_object* v___x_336_; lean_object* v___x_337_; uint8_t v_tag_338_; 
v___x_336_ = lean_obj_once(&l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__5, &l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__5_once, _init_l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__0___redArg___closed__5);
v___x_337_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_337_, 0, v___x_336_);
lean_ctor_set(v___x_337_, 1, v_r_328_);
v_tag_338_ = 0;
struct lean_results_1 _res = {v___x_337_, v_tag_338_};
return _res;
}
}
}
case 1:
{
lean_object* v_fvarId_339_; lean_object* v___x_340_; lean_object* v___x_341_; uint8_t v_tag_342_; 
v_fvarId_339_ = lean_ctor_get(v_x_322_, 0);
lean_inc(v_fvarId_339_);
lean_dec_ref_known(v_x_322_, 1);
v___x_340_ = l_Lean_mkFVar(v_fvarId_339_);
v___x_341_ = l_Lean_MessageData_ofExpr(v___x_340_);
v_tag_342_ = 0;
struct lean_results_1 _res = {v___x_341_, v_tag_342_};
return _res;
}
case 2:
{
lean_object* v_ref_343_; lean_object* v___x_344_; uint8_t v_tag_345_; 
v_ref_343_ = lean_ctor_get(v_x_322_, 1);
lean_inc(v_ref_343_);
lean_dec_ref_known(v_x_322_, 2);
v___x_344_ = l_Lean_MessageData_ofSyntax(v_ref_343_);
v_tag_345_ = 0;
struct lean_results_1 _res = {v___x_344_, v_tag_345_};
return _res;
}
case 3:
{
lean_object* v_name_346_; lean_object* v___x_347_; uint8_t v_tag_348_; 
v_name_346_ = lean_ctor_get(v_x_322_, 0);
lean_inc(v_name_346_);
lean_dec_ref_known(v_x_322_, 1);
v___x_347_ = l_Lean_MessageData_ofName(v_name_346_);
v_tag_348_ = 0;
struct lean_results_1 _res = {v___x_347_, v_tag_348_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__0___redArg___boxed(lean_object* v_x_349_, lean_object* v___y_350_){
_start:
{
lean_object* v_res_351_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__0___redArg(v_x_349_);
v_res_351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_351_, 0, _res.v0);
}
return v_res_351_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__0(lean_object* v_x_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_){
_start:
{
return l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__0___redArg(v_x_352_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__0___boxed(lean_object* v_x_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_){
_start:
{
lean_object* v_res_372_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__0(v_x_363_, v___y_364_, v___y_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_, v___y_370_);
v_res_372_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_372_, 0, _res.v0);
}
lean_dec(v___y_370_);
lean_dec_ref(v___y_369_);
lean_dec(v___y_368_);
lean_dec_ref(v___y_367_);
lean_dec(v___y_366_);
lean_dec_ref(v___y_365_);
lean_dec(v___y_364_);
return v_res_372_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__1___redArg(lean_object* v___x_373_, lean_object* v_as_374_, size_t v_sz_375_, size_t v_i_376_, lean_object* v_b_377_){
_start:
{
lean_object* v_a_380_; uint8_t v___x_385_; 
v___x_385_ = lean_usize_dec_lt(v_i_376_, v_sz_375_);
if (v___x_385_ == 0)
{
uint8_t v_tag_386_; 
v_tag_386_ = 0;
struct lean_results_1 _res = {v_b_377_, v_tag_386_};
return _res;
}
else
{
lean_object* v_a_387_; uint8_t v___y_391_; 
v_a_387_ = lean_array_uget_borrowed(v_as_374_, v_i_376_);
if (lean_obj_tag(v_a_387_) == 0)
{
if (lean_ptr_tag(v___x_373_) == 0)
{
lean_object* v_declName_392_; uint8_t v_inv_393_; lean_object* v_declName_394_; uint8_t v_inv_395_; uint8_t v___x_396_; 
v_declName_392_ = lean_ctor_get(v_a_387_, 0);
v_inv_393_ = lean_ctor_get_uint8(v_a_387_, sizeof(void*)*1 + 1);
v_declName_394_ = lean_ctor_get(v___x_373_, 0);
v_inv_395_ = lean_ctor_get_uint8(v___x_373_, sizeof(void*)*1 + 1);
v___x_396_ = lean_name_eq(v_declName_392_, v_declName_394_);
if (v___x_396_ == 0)
{
goto v___jp_388_;
}
else
{
if (v_inv_395_ == 0)
{
if (v_inv_393_ == 0)
{
v_a_380_ = v_b_377_;
goto v___jp_379_;
}
else
{
goto v___jp_388_;
}
}
else
{
v___y_391_ = v_inv_393_;
goto v___jp_390_;
}
}
}
else
{
goto v___jp_388_;
}
}
else
{
if (lean_ptr_tag(v___x_373_) == 0)
{
goto v___jp_388_;
}
else
{
lean_object* v___x_397_; lean_object* v___x_398_; uint8_t v___x_399_; 
v___x_397_ = l_Lean_Meta_Origin_key(v_a_387_);
v___x_398_ = l_Lean_Meta_Origin_key(v___x_373_);
v___x_399_ = lean_name_eq(v___x_397_, v___x_398_);
lean_dec(v___x_398_);
lean_dec(v___x_397_);
v___y_391_ = v___x_399_;
goto v___jp_390_;
}
}
v___jp_388_:
{
lean_object* v___x_389_; 
lean_inc(v_a_387_);
v___x_389_ = lean_array_push(v_b_377_, v_a_387_);
v_a_380_ = v___x_389_;
goto v___jp_379_;
}
v___jp_390_:
{
if (v___y_391_ == 0)
{
goto v___jp_388_;
}
else
{
v_a_380_ = v_b_377_;
goto v___jp_379_;
}
}
}
v___jp_379_:
{
size_t v___x_381_; size_t v___x_382_; 
v___x_381_ = ((size_t)1ULL);
v___x_382_ = lean_usize_add(v_i_376_, v___x_381_);
v_i_376_ = v___x_382_;
v_b_377_ = v_a_380_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__1___redArg___boxed(lean_object* v___x_400_, lean_object* v_as_401_, lean_object* v_sz_402_, lean_object* v_i_403_, lean_object* v_b_404_, lean_object* v___y_405_){
_start:
{
size_t v_sz_boxed_406_; size_t v_i_boxed_407_; lean_object* v_res_408_; 
v_sz_boxed_406_ = lean_unbox_usize(v_sz_402_);
lean_dec(v_sz_402_);
v_i_boxed_407_ = lean_unbox_usize(v_i_403_);
lean_dec(v_i_403_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__1___redArg(v___x_400_, v_as_401_, v_sz_boxed_406_, v_i_boxed_407_, v_b_404_);
v_res_408_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_408_, 0, _res.v0);
}
lean_dec_ref(v_as_401_);
lean_dec_ref(v___x_400_);
return v_res_408_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_mkLoopWarningMsg___closed__1(void){
_start:
{
lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_410_ = ((lean_object*)(l_Lean_Meta_Simp_mkLoopWarningMsg___closed__0));
v___x_411_ = l_Lean_stringToMessageData(v___x_410_);
return v___x_411_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_mkLoopWarningMsg___closed__2(void){
_start:
{
lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_412_ = lean_obj_once(&l_Lean_Meta_Simp_mkLoopWarningMsg___closed__1, &l_Lean_Meta_Simp_mkLoopWarningMsg___closed__1_once, _init_l_Lean_Meta_Simp_mkLoopWarningMsg___closed__1);
v___x_413_ = l_Lean_MessageData_hint_x27(v___x_412_);
return v___x_413_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_mkLoopWarningMsg___closed__4(void){
_start:
{
lean_object* v___x_415_; lean_object* v_msg_416_; 
v___x_415_ = ((lean_object*)(l_Lean_Meta_Simp_mkLoopWarningMsg___closed__3));
v_msg_416_ = l_Lean_stringToMessageData(v___x_415_);
return v_msg_416_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_mkLoopWarningMsg___closed__6(void){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_418_ = ((lean_object*)(l_Lean_Meta_Simp_mkLoopWarningMsg___closed__5));
v___x_419_ = l_Lean_stringToMessageData(v___x_418_);
return v___x_419_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_mkLoopWarningMsg___closed__9(void){
_start:
{
lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_423_ = ((lean_object*)(l_Lean_Meta_Simp_mkLoopWarningMsg___closed__8));
v___x_424_ = l_Lean_stringToMessageData(v___x_423_);
return v___x_424_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_mkLoopWarningMsg(lean_object* v_thm_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_){
_start:
{
lean_object* v_msg_435_; lean_object* v_origin_439_; lean_object* v_msg_440_; lean_object* v___y_441_; uint8_t v___y_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v_usedTheorems_451_; lean_object* v___x_452_; size_t v_sz_453_; size_t v___x_454_; lean_object* v___y_455_; uint8_t v___y_456_; 
v_origin_439_ = lean_ctor_get(v_thm_425_, 4);
lean_inc_ref_n(v_origin_439_, 2);
lean_dec_ref(v_thm_425_);
v_msg_440_ = lean_obj_once(&l_Lean_Meta_Simp_mkLoopWarningMsg___closed__4, &l_Lean_Meta_Simp_mkLoopWarningMsg___closed__4_once, _init_l_Lean_Meta_Simp_mkLoopWarningMsg___closed__4);
{
struct lean_results_1 _res = l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__0___redArg(v_origin_439_);
v___y_441_ = _res.v0;
v___y_442_ = _res.v1;
}
v___x_443_ = lean_obj_once(&l_Lean_Meta_Simp_mkLoopWarningMsg___closed__6, &l_Lean_Meta_Simp_mkLoopWarningMsg___closed__6_once, _init_l_Lean_Meta_Simp_mkLoopWarningMsg___closed__6);
v___x_444_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_444_, 0, v___x_443_);
lean_ctor_set(v___x_444_, 1, v___y_441_);
v___x_445_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins_spec__1___closed__1);
v___x_446_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_446_, 0, v___x_444_);
lean_ctor_set(v___x_446_, 1, v___x_445_);
v___x_447_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_447_, 0, v_msg_440_);
lean_ctor_set(v___x_447_, 1, v___x_446_);
v___x_448_ = lean_unsigned_to_nat(0u);
v___x_449_ = ((lean_object*)(l_Lean_Meta_Simp_mkLoopWarningMsg___closed__7));
v___x_450_ = lean_st_ref_get(v_a_428_);
v_usedTheorems_451_ = lean_ctor_get(v___x_450_, 4);
lean_inc_ref(v_usedTheorems_451_);
lean_dec(v___x_450_);
v___x_452_ = l_Lean_Meta_Simp_UsedSimps_toArray(v_usedTheorems_451_);
lean_dec_ref(v_usedTheorems_451_);
v_sz_453_ = lean_array_size(v___x_452_);
v___x_454_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__1___redArg(v_origin_439_, v___x_452_, v_sz_453_, v___x_454_, v___x_449_);
v___y_455_ = _res.v0;
v___y_456_ = _res.v1;
}
lean_dec_ref(v___x_452_);
lean_dec_ref(v_origin_439_);
if (v___y_456_ == 0)
{
lean_object* v___x_457_; uint8_t v___x_458_; 
v___x_457_ = lean_array_get_size(v___y_455_);
v___x_458_ = lean_nat_dec_eq(v___x_457_, v___x_448_);
if (v___x_458_ == 0)
{
lean_object* v___y_459_; uint8_t v___y_460_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_ppOrigins(v___y_455_, v_a_429_, v_a_430_, v_a_431_, v_a_432_);
v___y_459_ = _res.v0;
v___y_460_ = _res.v1;
}
if (v___y_460_ == 0)
{
lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; 
v___x_461_ = lean_obj_once(&l_Lean_Meta_Simp_mkLoopWarningMsg___closed__9, &l_Lean_Meta_Simp_mkLoopWarningMsg___closed__9_once, _init_l_Lean_Meta_Simp_mkLoopWarningMsg___closed__9);
v___x_462_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_462_, 0, v___x_461_);
lean_ctor_set(v___x_462_, 1, v___y_459_);
v___x_463_ = l_Lean_MessageData_note(v___x_462_);
v___x_464_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_464_, 0, v___x_447_);
lean_ctor_set(v___x_464_, 1, v___x_463_);
v_msg_435_ = v___x_464_;
goto v___jp_434_;
}
else
{
lean_dec_ref_known(v___x_447_, 2);
struct lean_results_1 _res = {v___y_459_, v___y_460_};
return _res;
}
}
else
{
lean_dec(v___y_455_);
v_msg_435_ = v___x_447_;
goto v___jp_434_;
}
}
else
{
uint8_t v_tag_465_; 
lean_dec_ref_known(v___x_447_, 2);
v_tag_465_ = 1;
struct lean_results_1 _res = {v___y_455_, v_tag_465_};
return _res;
}
v___jp_434_:
{
lean_object* v___x_436_; lean_object* v___x_437_; uint8_t v_tag_438_; 
v___x_436_ = lean_obj_once(&l_Lean_Meta_Simp_mkLoopWarningMsg___closed__2, &l_Lean_Meta_Simp_mkLoopWarningMsg___closed__2_once, _init_l_Lean_Meta_Simp_mkLoopWarningMsg___closed__2);
v___x_437_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_437_, 0, v_msg_435_);
lean_ctor_set(v___x_437_, 1, v___x_436_);
v_tag_438_ = 0;
struct lean_results_1 _res = {v___x_437_, v_tag_438_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_mkLoopWarningMsg___boxed(lean_object* v_thm_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_){
_start:
{
lean_object* v_res_475_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mkLoopWarningMsg(v_thm_466_, v_a_467_, v_a_468_, v_a_469_, v_a_470_, v_a_471_, v_a_472_, v_a_473_);
v_res_475_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_475_, 0, _res.v0);
}
lean_dec(v_a_473_);
lean_dec_ref(v_a_472_);
lean_dec(v_a_471_);
lean_dec_ref(v_a_470_);
lean_dec(v_a_469_);
lean_dec_ref(v_a_468_);
lean_dec(v_a_467_);
return v_res_475_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__1(lean_object* v___x_476_, lean_object* v_as_477_, size_t v_sz_478_, size_t v_i_479_, lean_object* v_b_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__1___redArg(v___x_476_, v_as_477_, v_sz_478_, v_i_479_, v_b_480_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__1___boxed(lean_object* v___x_491_, lean_object* v_as_492_, lean_object* v_sz_493_, lean_object* v_i_494_, lean_object* v_b_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_){
_start:
{
size_t v_sz_boxed_504_; size_t v_i_boxed_505_; lean_object* v_res_506_; 
v_sz_boxed_504_ = lean_unbox_usize(v_sz_493_);
lean_dec(v_sz_493_);
v_i_boxed_505_ = lean_unbox_usize(v_i_494_);
lean_dec(v_i_494_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__1(v___x_491_, v_as_492_, v_sz_boxed_504_, v_i_boxed_505_, v_b_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_);
v_res_506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_506_, 0, _res.v0);
}
lean_dec(v___y_502_);
lean_dec_ref(v___y_501_);
lean_dec(v___y_500_);
lean_dec_ref(v___y_499_);
lean_dec(v___y_498_);
lean_dec_ref(v___y_497_);
lean_dec(v___y_496_);
lean_dec_ref(v_as_492_);
lean_dec_ref(v___x_491_);
return v_res_506_;
}
}
static lean_object* _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_507_; lean_object* v___x_508_; 
v___x_507_ = l_Lean_Linter_instInhabitedLinterSetsState_default;
v___x_508_ = l_Lean_instInhabitedPersistentEnvExtensionState___redArg(v___x_507_);
return v___x_508_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0___redArg(lean_object* v_o_509_, lean_object* v___y_510_){
_start:
{
lean_object* v___x_512_; lean_object* v_env_513_; lean_object* v___x_514_; lean_object* v_toEnvExtension_515_; lean_object* v_asyncMode_516_; lean_object* v___x_517_; uint8_t v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v_state_521_; lean_object* v_merged_522_; lean_object* v___x_524_; uint8_t v_isShared_525_; uint8_t v_isSharedCheck_530_; 
v___x_512_ = lean_st_ref_get(v___y_510_);
v_env_513_ = lean_ctor_get(v___x_512_, 0);
lean_inc_ref(v_env_513_);
lean_dec(v___x_512_);
v___x_514_ = l_Lean_Linter_linterSetsExt;
v_toEnvExtension_515_ = lean_ctor_get(v___x_514_, 0);
v_asyncMode_516_ = lean_ctor_get(v_toEnvExtension_515_, 2);
v___x_517_ = lean_box(0);
v___x_518_ = 0;
v___x_519_ = lean_obj_once(&l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0___redArg___closed__0, &l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0___redArg___closed__0);
v___x_520_ = l___private_Lean_Environment_0__Lean_EnvExtension_getStateUnsafe___redArg(v___x_519_, v_toEnvExtension_515_, v_env_513_, v_asyncMode_516_, v___x_517_, v___x_518_);
lean_dec_ref(v_env_513_);
v_state_521_ = lean_ctor_get(v___x_520_, 1);
lean_inc(v_state_521_);
lean_dec(v___x_520_);
v_merged_522_ = lean_ctor_get(v_state_521_, 0);
v_isSharedCheck_530_ = !lean_is_exclusive(v_state_521_);
if (v_isSharedCheck_530_ == 0)
{
lean_object* v_unused_531_; 
v_unused_531_ = lean_ctor_get(v_state_521_, 1);
lean_dec(v_unused_531_);
v___x_524_ = v_state_521_;
v_isShared_525_ = v_isSharedCheck_530_;
goto v_resetjp_523_;
}
else
{
lean_inc(v_merged_522_);
lean_dec(v_state_521_);
v___x_524_ = lean_box(0);
v_isShared_525_ = v_isSharedCheck_530_;
goto v_resetjp_523_;
}
v_resetjp_523_:
{
lean_object* v___x_527_; 
if (v_isShared_525_ == 0)
{
lean_ctor_set(v___x_524_, 1, v_merged_522_);
lean_ctor_set(v___x_524_, 0, v_o_509_);
v___x_527_ = v___x_524_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_529_; 
v_reuseFailAlloc_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_529_, 0, v_o_509_);
lean_ctor_set(v_reuseFailAlloc_529_, 1, v_merged_522_);
v___x_527_ = v_reuseFailAlloc_529_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
uint8_t v_tag_528_; 
v_tag_528_ = 0;
struct lean_results_1 _res = {v___x_527_, v_tag_528_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0___redArg___boxed(lean_object* v_o_532_, lean_object* v___y_533_, lean_object* v___y_534_){
_start:
{
lean_object* v_res_535_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0___redArg(v_o_532_, v___y_533_);
v_res_535_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_535_, 0, _res.v0);
}
lean_dec(v___y_533_);
return v_res_535_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0(lean_object* v___y_536_, lean_object* v___y_537_){
_start:
{
lean_object* v___x_539_; 
v___x_539_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_536_);
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0___redArg(v___x_539_, v___y_537_);
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0___boxed(lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_){
_start:
{
lean_object* v_res_545_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0(v___y_542_, v___y_543_);
v_res_545_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_545_, 0, _res.v0);
}
lean_dec(v___y_543_);
lean_dec_ref(v___y_542_);
return v_res_545_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_shouldCheckLoops(uint8_t v_force_546_, lean_object* v_ctxt_547_, lean_object* v_a_548_, lean_object* v_a_549_){
_start:
{
lean_object* v_config_551_; uint8_t v_singlePass_552_; 
v_config_551_ = lean_ctor_get(v_ctxt_547_, 0);
v_singlePass_552_ = lean_ctor_get_uint8(v_config_551_, sizeof(void*)*3 + 2);
if (v_singlePass_552_ == 0)
{
if (v_force_546_ == 0)
{
lean_object* v___y_553_; uint8_t v___y_554_; lean_object* v___x_555_; uint8_t v___x_556_; uint8_t v_tag_557_; lean_object* v___x_558_; 
{
struct lean_results_1 _res = l_Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0(v_a_548_, v_a_549_);
v___y_553_ = _res.v0;
v___y_554_ = _res.v1;
}
v___x_555_ = l_Lean_Meta_Simp_linter_loopingSimpArgs;
v___x_556_ = l_Lean_Linter_getLinterValue(v___x_555_, v___y_553_);
lean_dec(v___y_553_);
v_tag_557_ = 0;
v___x_558_ = lean_box(v___x_556_);
struct lean_results_1 _res = {v___x_558_, v_tag_557_};
return _res;
}
else
{
uint8_t v_tag_559_; lean_object* v___x_560_; 
v_tag_559_ = 0;
v___x_560_ = lean_box(v_force_546_);
struct lean_results_1 _res = {v___x_560_, v_tag_559_};
return _res;
}
}
else
{
uint8_t v___x_561_; uint8_t v_tag_562_; lean_object* v___x_563_; 
v___x_561_ = 0;
v_tag_562_ = 0;
v___x_563_ = lean_box(v___x_561_);
struct lean_results_1 _res = {v___x_563_, v_tag_562_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_shouldCheckLoops___boxed(lean_object* v_force_564_, lean_object* v_ctxt_565_, lean_object* v_a_566_, lean_object* v_a_567_, lean_object* v_a_568_){
_start:
{
uint8_t v_force_boxed_569_; lean_object* v_res_570_; 
v_force_boxed_569_ = lean_unbox(v_force_564_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_shouldCheckLoops(v_force_boxed_569_, v_ctxt_565_, v_a_566_, v_a_567_);
v_res_570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_570_, 0, _res.v0);
}
lean_dec(v_a_567_);
lean_dec_ref(v_a_566_);
lean_dec_ref(v_ctxt_565_);
return v_res_570_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0(lean_object* v_o_571_, lean_object* v___y_572_, lean_object* v___y_573_){
_start:
{
return l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0___redArg(v_o_571_, v___y_573_);
}
}
LEAN_EXPORT lean_object* l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0___boxed(lean_object* v_o_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_){
_start:
{
lean_object* v_res_581_; 
{
struct lean_results_1 _res = l_Lean_Options_toLinterOptions___at___00Lean_Linter_getLinterOptions___at___00Lean_Meta_Simp_shouldCheckLoops_spec__0_spec__0(v_o_577_, v___y_578_, v___y_579_);
v_res_581_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_581_, 0, _res.v0);
}
lean_dec(v___y_579_);
lean_dec_ref(v___y_578_);
return v_res_581_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3___redArg___lam__0(lean_object* v_k_582_, lean_object* v_b_583_, lean_object* v_c_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_){
_start:
{
lean_object* v___x_590_; 
lean_inc(v___y_588_);
lean_inc_ref(v___y_587_);
lean_inc(v___y_586_);
lean_inc_ref(v___y_585_);
v___x_590_ = lean_apply_7(v_k_582_, v_b_583_, v_c_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_590_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_590_);
lean_dec_ref(v___x_590_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3___redArg___lam__0___boxed(lean_object* v_k_591_, lean_object* v_b_592_, lean_object* v_c_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_){
_start:
{
lean_object* v_res_599_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3___redArg___lam__0(v_k_591_, v_b_592_, v_c_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_);
v_res_599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_599_, 0, _res.v0);
}
lean_dec(v___y_597_);
lean_dec_ref(v___y_596_);
lean_dec(v___y_595_);
lean_dec_ref(v___y_594_);
return v_res_599_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3___redArg(lean_object* v_type_600_, lean_object* v_k_601_, uint8_t v_cleanupAnnotations_602_, uint8_t v_whnfType_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_){
_start:
{
lean_object* v___f_609_; lean_object* v___y_610_; uint8_t v___y_611_; 
v___f_609_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_609_, 0, v_k_601_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_600_, v___f_609_, v_cleanupAnnotations_602_, v_whnfType_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_);
v___y_610_ = _res.v0;
v___y_611_ = _res.v1;
}
if (v___y_611_ == 0)
{
uint8_t v_tag_612_; 
v_tag_612_ = 0;
struct lean_results_1 _res = {v___y_610_, v_tag_612_};
return _res;
}
else
{
uint8_t v_tag_613_; 
v_tag_613_ = 1;
struct lean_results_1 _res = {v___y_610_, v_tag_613_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3___redArg___boxed(lean_object* v_type_614_, lean_object* v_k_615_, lean_object* v_cleanupAnnotations_616_, lean_object* v_whnfType_617_, lean_object* v___y_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_623_; uint8_t v_whnfType_boxed_624_; lean_object* v_res_625_; 
v_cleanupAnnotations_boxed_623_ = lean_unbox(v_cleanupAnnotations_616_);
v_whnfType_boxed_624_ = lean_unbox(v_whnfType_617_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3___redArg(v_type_614_, v_k_615_, v_cleanupAnnotations_boxed_623_, v_whnfType_boxed_624_, v___y_618_, v___y_619_, v___y_620_, v___y_621_);
v_res_625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_625_, 0, _res.v0);
}
lean_dec(v___y_621_);
lean_dec_ref(v___y_620_);
lean_dec(v___y_619_);
lean_dec_ref(v___y_618_);
return v_res_625_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3(lean_object* v_00_u03b1_626_, lean_object* v_type_627_, lean_object* v_k_628_, uint8_t v_cleanupAnnotations_629_, uint8_t v_whnfType_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3___redArg(v_type_627_, v_k_628_, v_cleanupAnnotations_629_, v_whnfType_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3___boxed(lean_object* v_00_u03b1_638_, lean_object* v_type_639_, lean_object* v_k_640_, lean_object* v_cleanupAnnotations_641_, lean_object* v_whnfType_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_648_; uint8_t v_whnfType_boxed_649_; lean_object* v_res_650_; 
v_cleanupAnnotations_boxed_648_ = lean_unbox(v_cleanupAnnotations_641_);
v_whnfType_boxed_649_ = lean_unbox(v_whnfType_642_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3(v_00_u03b1_638_, v_type_639_, v_k_640_, v_cleanupAnnotations_boxed_648_, v_whnfType_boxed_649_, v___y_643_, v___y_644_, v___y_645_, v___y_646_);
v_res_650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_650_, 0, _res.v0);
}
lean_dec(v___y_646_);
lean_dec_ref(v___y_645_);
lean_dec(v___y_644_);
lean_dec_ref(v___y_643_);
return v_res_650_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2_spec__4(lean_object* v_msgData_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_){
_start:
{
lean_object* v___x_657_; lean_object* v_env_658_; uint8_t v___x_659_; lean_object* v_env_660_; lean_object* v___x_661_; lean_object* v_toCold_662_; lean_object* v_mctx_663_; lean_object* v_lctx_664_; lean_object* v_options_665_; lean_object* v___x_666_; lean_object* v___x_667_; uint8_t v_tag_668_; 
v___x_657_ = lean_st_ref_get(v___y_655_);
v_env_658_ = lean_ctor_get(v___x_657_, 0);
lean_inc_ref(v_env_658_);
lean_dec(v___x_657_);
v___x_659_ = 0;
v_env_660_ = l_Lean_Environment_setRecordingDeps(v_env_658_, v___x_659_);
v___x_661_ = lean_st_ref_get(v___y_653_);
v_toCold_662_ = lean_ctor_get(v___y_654_, 0);
v_mctx_663_ = lean_ctor_get(v___x_661_, 0);
lean_inc_ref(v_mctx_663_);
lean_dec(v___x_661_);
v_lctx_664_ = lean_ctor_get(v___y_652_, 2);
v_options_665_ = lean_ctor_get(v_toCold_662_, 2);
lean_inc_ref(v_options_665_);
lean_inc_ref(v_lctx_664_);
v___x_666_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_666_, 0, v_env_660_);
lean_ctor_set(v___x_666_, 1, v_mctx_663_);
lean_ctor_set(v___x_666_, 2, v_lctx_664_);
lean_ctor_set(v___x_666_, 3, v_options_665_);
v___x_667_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_667_, 0, v___x_666_);
lean_ctor_set(v___x_667_, 1, v_msgData_651_);
v_tag_668_ = 0;
struct lean_results_1 _res = {v___x_667_, v_tag_668_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2_spec__4___boxed(lean_object* v_msgData_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_){
_start:
{
lean_object* v_res_675_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2_spec__4(v_msgData_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_);
v_res_675_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_675_, 0, _res.v0);
}
lean_dec(v___y_673_);
lean_dec_ref(v___y_672_);
lean_dec(v___y_671_);
lean_dec_ref(v___y_670_);
return v_res_675_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2___redArg(lean_object* v_cls_678_, lean_object* v_msg_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_){
_start:
{
lean_object* v_ref_685_; lean_object* v___y_686_; uint8_t v___y_687_; lean_object* v___x_688_; lean_object* v_traceState_689_; lean_object* v_env_690_; lean_object* v_nextMacroScope_691_; lean_object* v_ngen_692_; lean_object* v_auxDeclNGen_693_; lean_object* v_cache_694_; lean_object* v_recordedDeps_695_; lean_object* v_messages_696_; lean_object* v_infoState_697_; lean_object* v_snapshotTasks_698_; lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_726_; 
v_ref_685_ = lean_ctor_get(v___y_682_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2_spec__4(v_msg_679_, v___y_680_, v___y_681_, v___y_682_, v___y_683_);
v___y_686_ = _res.v0;
v___y_687_ = _res.v1;
}
v___x_688_ = lean_st_ref_take(v___y_683_);
v_traceState_689_ = lean_ctor_get(v___x_688_, 4);
v_env_690_ = lean_ctor_get(v___x_688_, 0);
v_nextMacroScope_691_ = lean_ctor_get(v___x_688_, 1);
v_ngen_692_ = lean_ctor_get(v___x_688_, 2);
v_auxDeclNGen_693_ = lean_ctor_get(v___x_688_, 3);
v_cache_694_ = lean_ctor_get(v___x_688_, 5);
v_recordedDeps_695_ = lean_ctor_get(v___x_688_, 6);
v_messages_696_ = lean_ctor_get(v___x_688_, 7);
v_infoState_697_ = lean_ctor_get(v___x_688_, 8);
v_snapshotTasks_698_ = lean_ctor_get(v___x_688_, 9);
v_isSharedCheck_726_ = !lean_is_exclusive(v___x_688_);
if (v_isSharedCheck_726_ == 0)
{
v___x_700_ = v___x_688_;
v_isShared_701_ = v_isSharedCheck_726_;
goto v_resetjp_699_;
}
else
{
lean_inc(v_snapshotTasks_698_);
lean_inc(v_infoState_697_);
lean_inc(v_messages_696_);
lean_inc(v_recordedDeps_695_);
lean_inc(v_cache_694_);
lean_inc(v_traceState_689_);
lean_inc(v_auxDeclNGen_693_);
lean_inc(v_ngen_692_);
lean_inc(v_nextMacroScope_691_);
lean_inc(v_env_690_);
lean_dec(v___x_688_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_726_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
uint64_t v_tid_702_; lean_object* v_traces_703_; lean_object* v___x_705_; uint8_t v_isShared_706_; uint8_t v_isSharedCheck_725_; 
v_tid_702_ = lean_ctor_get_uint64(v_traceState_689_, sizeof(void*)*1);
v_traces_703_ = lean_ctor_get(v_traceState_689_, 0);
v_isSharedCheck_725_ = !lean_is_exclusive(v_traceState_689_);
if (v_isSharedCheck_725_ == 0)
{
v___x_705_ = v_traceState_689_;
v_isShared_706_ = v_isSharedCheck_725_;
goto v_resetjp_704_;
}
else
{
lean_inc(v_traces_703_);
lean_dec(v_traceState_689_);
v___x_705_ = lean_box(0);
v_isShared_706_ = v_isSharedCheck_725_;
goto v_resetjp_704_;
}
v_resetjp_704_:
{
lean_object* v___x_707_; lean_object* v___x_708_; double v___x_709_; uint8_t v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_718_; 
v___x_707_ = lean_box(0);
v___x_708_ = lean_box(0);
v___x_709_ = lean_float_of_bits(0ULL);
v___x_710_ = 0;
v___x_711_ = ((lean_object*)(l_Lean_Meta_Simp_mkLoopWarningMsg___closed__3));
v___x_712_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_712_, 0, v_cls_678_);
lean_ctor_set(v___x_712_, 1, v___x_708_);
lean_ctor_set(v___x_712_, 2, v___x_711_);
lean_ctor_set_float(v___x_712_, sizeof(void*)*3, v___x_709_);
lean_ctor_set_float(v___x_712_, sizeof(void*)*3 + 8, v___x_709_);
lean_ctor_set_uint8(v___x_712_, sizeof(void*)*3 + 16, v___x_710_);
v___x_713_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2___redArg___closed__0));
v___x_714_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_714_, 0, v___x_712_);
lean_ctor_set(v___x_714_, 1, v___y_686_);
lean_ctor_set(v___x_714_, 2, v___x_713_);
lean_inc(v_ref_685_);
v___x_715_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_715_, 0, v_ref_685_);
lean_ctor_set(v___x_715_, 1, v___x_714_);
v___x_716_ = l_Lean_PersistentArray_push___redArg(v_traces_703_, v___x_715_);
if (v_isShared_706_ == 0)
{
lean_ctor_set(v___x_705_, 0, v___x_716_);
v___x_718_ = v___x_705_;
goto v_reusejp_717_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v___x_716_);
lean_ctor_set_uint64(v_reuseFailAlloc_724_, sizeof(void*)*1, v_tid_702_);
v___x_718_ = v_reuseFailAlloc_724_;
goto v_reusejp_717_;
}
v_reusejp_717_:
{
lean_object* v___x_720_; 
if (v_isShared_701_ == 0)
{
lean_ctor_set(v___x_700_, 4, v___x_718_);
v___x_720_ = v___x_700_;
goto v_reusejp_719_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v_env_690_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v_nextMacroScope_691_);
lean_ctor_set(v_reuseFailAlloc_723_, 2, v_ngen_692_);
lean_ctor_set(v_reuseFailAlloc_723_, 3, v_auxDeclNGen_693_);
lean_ctor_set(v_reuseFailAlloc_723_, 4, v___x_718_);
lean_ctor_set(v_reuseFailAlloc_723_, 5, v_cache_694_);
lean_ctor_set(v_reuseFailAlloc_723_, 6, v_recordedDeps_695_);
lean_ctor_set(v_reuseFailAlloc_723_, 7, v_messages_696_);
lean_ctor_set(v_reuseFailAlloc_723_, 8, v_infoState_697_);
lean_ctor_set(v_reuseFailAlloc_723_, 9, v_snapshotTasks_698_);
v___x_720_ = v_reuseFailAlloc_723_;
goto v_reusejp_719_;
}
v_reusejp_719_:
{
lean_object* v___x_721_; uint8_t v_tag_722_; 
v___x_721_ = lean_st_ref_put(v___y_683_, v___x_720_);
v_tag_722_ = 0;
struct lean_results_1 _res = {v___x_707_, v_tag_722_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2___redArg___boxed(lean_object* v_cls_727_, lean_object* v_msg_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_){
_start:
{
lean_object* v_res_734_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2___redArg(v_cls_727_, v_msg_728_, v___y_729_, v___y_730_, v___y_731_, v___y_732_);
v_res_734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_734_, 0, _res.v0);
}
lean_dec(v___y_732_);
lean_dec_ref(v___y_731_);
lean_dec(v___y_730_);
lean_dec_ref(v___y_729_);
return v_res_734_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2_spec__6(lean_object* v_opts_735_, lean_object* v_opt_736_){
_start:
{
lean_object* v_name_737_; lean_object* v_defValue_738_; lean_object* v_map_739_; lean_object* v___x_740_; 
v_name_737_ = lean_ctor_get(v_opt_736_, 0);
v_defValue_738_ = lean_ctor_get(v_opt_736_, 1);
v_map_739_ = lean_ctor_get(v_opts_735_, 0);
v___x_740_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_739_, v_name_737_);
if (!lean_is_scalar(v___x_740_))
{
lean_object* v_val_742_; 
v_val_742_ = lean_ctor_get(v___x_740_, 0);
lean_inc(v_val_742_);
lean_dec_ref_known(v___x_740_, 1);
if (lean_obj_tag(v_val_742_) == 1)
{
uint8_t v_v_743_; 
v_v_743_ = lean_ctor_get_uint8(v_val_742_, 0);
lean_dec_ref_known(v_val_742_, 0);
return v_v_743_;
}
else
{
uint8_t v___x_744_; 
lean_dec(v_val_742_);
v___x_744_ = lean_unbox(v_defValue_738_);
return v___x_744_;
}
}
else
{
uint8_t v___x_741_; 
v___x_741_ = lean_unbox(v_defValue_738_);
return v___x_741_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2_spec__6___boxed(lean_object* v_opts_745_, lean_object* v_opt_746_){
_start:
{
uint8_t v_res_747_; lean_object* v_r_748_; 
v_res_747_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2_spec__6(v_opts_745_, v_opt_746_);
lean_dec_ref(v_opt_746_);
lean_dec_ref(v_opts_745_);
v_r_748_ = lean_box(v_res_747_);
return v_r_748_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0(uint8_t v_suppressElabErrors_757_, lean_object* v_x_758_){
_start:
{
if (lean_obj_tag(v_x_758_) == 1)
{
lean_object* v_pre_759_; 
v_pre_759_ = lean_ctor_get(v_x_758_, 0);
switch(lean_obj_tag(v_pre_759_))
{
case 1:
{
lean_object* v_pre_760_; 
v_pre_760_ = lean_ctor_get(v_pre_759_, 0);
switch(lean_obj_tag(v_pre_760_))
{
case 0:
{
lean_object* v_str_761_; lean_object* v_str_762_; lean_object* v___x_763_; uint8_t v___x_764_; 
v_str_761_ = lean_ctor_get(v_x_758_, 1);
v_str_762_ = lean_ctor_get(v_pre_759_, 1);
v___x_763_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__0));
v___x_764_ = lean_string_dec_eq(v_str_762_, v___x_763_);
if (v___x_764_ == 0)
{
lean_object* v___x_765_; uint8_t v___x_766_; 
v___x_765_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__1));
v___x_766_ = lean_string_dec_eq(v_str_762_, v___x_765_);
if (v___x_766_ == 0)
{
return v___x_766_;
}
else
{
lean_object* v___x_767_; uint8_t v___x_768_; 
v___x_767_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__2));
v___x_768_ = lean_string_dec_eq(v_str_761_, v___x_767_);
if (v___x_768_ == 0)
{
return v___x_768_;
}
else
{
return v_suppressElabErrors_757_;
}
}
}
else
{
lean_object* v___x_769_; uint8_t v___x_770_; 
v___x_769_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__3));
v___x_770_ = lean_string_dec_eq(v_str_761_, v___x_769_);
if (v___x_770_ == 0)
{
return v___x_770_;
}
else
{
return v_suppressElabErrors_757_;
}
}
}
case 1:
{
lean_object* v_pre_771_; 
v_pre_771_ = lean_ctor_get(v_pre_760_, 0);
if (lean_obj_tag(v_pre_771_) == 0)
{
lean_object* v_str_772_; lean_object* v_str_773_; lean_object* v_str_774_; lean_object* v___x_775_; uint8_t v___x_776_; 
v_str_772_ = lean_ctor_get(v_x_758_, 1);
v_str_773_ = lean_ctor_get(v_pre_759_, 1);
v_str_774_ = lean_ctor_get(v_pre_760_, 1);
v___x_775_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__4));
v___x_776_ = lean_string_dec_eq(v_str_774_, v___x_775_);
if (v___x_776_ == 0)
{
return v___x_776_;
}
else
{
lean_object* v___x_777_; uint8_t v___x_778_; 
v___x_777_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__5));
v___x_778_ = lean_string_dec_eq(v_str_773_, v___x_777_);
if (v___x_778_ == 0)
{
return v___x_778_;
}
else
{
lean_object* v___x_779_; uint8_t v___x_780_; 
v___x_779_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__6));
v___x_780_ = lean_string_dec_eq(v_str_772_, v___x_779_);
if (v___x_780_ == 0)
{
return v___x_780_;
}
else
{
return v_suppressElabErrors_757_;
}
}
}
}
else
{
uint8_t v___x_781_; 
v___x_781_ = 0;
return v___x_781_;
}
}
default: 
{
uint8_t v___x_782_; 
v___x_782_ = 0;
return v___x_782_;
}
}
}
case 0:
{
lean_object* v_str_783_; lean_object* v___x_784_; uint8_t v___x_785_; 
v_str_783_ = lean_ctor_get(v_x_758_, 1);
v___x_784_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___closed__7));
v___x_785_ = lean_string_dec_eq(v_str_783_, v___x_784_);
if (v___x_785_ == 0)
{
return v___x_785_;
}
else
{
return v_suppressElabErrors_757_;
}
}
default: 
{
uint8_t v___x_786_; 
v___x_786_ = 0;
return v___x_786_;
}
}
}
else
{
uint8_t v___x_787_; 
v___x_787_ = 0;
return v___x_787_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___boxed(lean_object* v_suppressElabErrors_788_, lean_object* v_x_789_){
_start:
{
uint8_t v_suppressElabErrors_boxed_790_; uint8_t v_res_791_; lean_object* v_r_792_; 
v_suppressElabErrors_boxed_790_ = lean_unbox(v_suppressElabErrors_788_);
v_res_791_ = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0(v_suppressElabErrors_boxed_790_, v_x_789_);
lean_dec(v_x_789_);
v_r_792_ = lean_box(v_res_791_);
return v_r_792_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg(lean_object* v_ref_793_, lean_object* v_msgData_794_, uint8_t v_severity_795_, uint8_t v_isSilent_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_){
_start:
{
lean_object* v___y_803_; lean_object* v___y_804_; uint8_t v___y_805_; lean_object* v___y_806_; lean_object* v___y_807_; uint8_t v___y_808_; lean_object* v___y_809_; lean_object* v_toCold_810_; lean_object* v___y_811_; lean_object* v___y_840_; lean_object* v___y_841_; lean_object* v___y_842_; uint8_t v___y_843_; uint8_t v___y_844_; uint8_t v___y_845_; lean_object* v___y_846_; lean_object* v___y_847_; lean_object* v___y_861_; lean_object* v___y_862_; uint8_t v___y_863_; uint8_t v___y_864_; uint8_t v___y_865_; lean_object* v___y_866_; lean_object* v___y_867_; uint8_t v___y_871_; uint8_t v___y_872_; uint8_t v___x_882_; uint8_t v___y_884_; uint8_t v___x_890_; 
v___x_882_ = 2;
v___x_890_ = l_Lean_instBEqMessageSeverity_beq(v_severity_795_, v___x_882_);
if (v___x_890_ == 0)
{
v___y_884_ = v___x_890_;
goto v___jp_883_;
}
else
{
uint8_t v___x_891_; 
lean_inc_ref(v_msgData_794_);
v___x_891_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_794_);
if (v___x_891_ == 0)
{
v___y_884_ = v___x_891_;
goto v___jp_883_;
}
else
{
lean_object* v___x_892_; uint8_t v_tag_893_; 
lean_dec_ref(v_msgData_794_);
v___x_892_ = lean_box(0);
v_tag_893_ = 0;
struct lean_results_1 _res = {v___x_892_, v_tag_893_};
return _res;
}
}
v___jp_802_:
{
lean_object* v_currNamespace_812_; lean_object* v_openDecls_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v_env_818_; lean_object* v_nextMacroScope_819_; lean_object* v_ngen_820_; lean_object* v_auxDeclNGen_821_; lean_object* v_traceState_822_; lean_object* v_cache_823_; lean_object* v_recordedDeps_824_; lean_object* v_messages_825_; lean_object* v_infoState_826_; lean_object* v_snapshotTasks_827_; lean_object* v___x_829_; uint8_t v_isShared_830_; uint8_t v_isSharedCheck_838_; 
v_currNamespace_812_ = lean_ctor_get(v_toCold_810_, 4);
v_openDecls_813_ = lean_ctor_get(v_toCold_810_, 5);
lean_inc(v_openDecls_813_);
lean_inc(v_currNamespace_812_);
v___x_814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_814_, 0, v_currNamespace_812_);
lean_ctor_set(v___x_814_, 1, v_openDecls_813_);
v___x_815_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_815_, 0, v___x_814_);
lean_ctor_set(v___x_815_, 1, v___y_806_);
lean_inc_ref(v___y_807_);
lean_inc_ref(v___y_809_);
v___x_816_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_816_, 0, v___y_809_);
lean_ctor_set(v___x_816_, 1, v___y_804_);
lean_ctor_set(v___x_816_, 2, v___y_803_);
lean_ctor_set(v___x_816_, 3, v___y_807_);
lean_ctor_set(v___x_816_, 4, v___x_815_);
lean_ctor_set_uint8(v___x_816_, sizeof(void*)*5, v___y_808_);
lean_ctor_set_uint8(v___x_816_, sizeof(void*)*5 + 1, v___y_805_);
lean_ctor_set_uint8(v___x_816_, sizeof(void*)*5 + 2, v_isSilent_796_);
v___x_817_ = lean_st_ref_take(v___y_811_);
v_env_818_ = lean_ctor_get(v___x_817_, 0);
v_nextMacroScope_819_ = lean_ctor_get(v___x_817_, 1);
v_ngen_820_ = lean_ctor_get(v___x_817_, 2);
v_auxDeclNGen_821_ = lean_ctor_get(v___x_817_, 3);
v_traceState_822_ = lean_ctor_get(v___x_817_, 4);
v_cache_823_ = lean_ctor_get(v___x_817_, 5);
v_recordedDeps_824_ = lean_ctor_get(v___x_817_, 6);
v_messages_825_ = lean_ctor_get(v___x_817_, 7);
v_infoState_826_ = lean_ctor_get(v___x_817_, 8);
v_snapshotTasks_827_ = lean_ctor_get(v___x_817_, 9);
v_isSharedCheck_838_ = !lean_is_exclusive(v___x_817_);
if (v_isSharedCheck_838_ == 0)
{
v___x_829_ = v___x_817_;
v_isShared_830_ = v_isSharedCheck_838_;
goto v_resetjp_828_;
}
else
{
lean_inc(v_snapshotTasks_827_);
lean_inc(v_infoState_826_);
lean_inc(v_messages_825_);
lean_inc(v_recordedDeps_824_);
lean_inc(v_cache_823_);
lean_inc(v_traceState_822_);
lean_inc(v_auxDeclNGen_821_);
lean_inc(v_ngen_820_);
lean_inc(v_nextMacroScope_819_);
lean_inc(v_env_818_);
lean_dec(v___x_817_);
v___x_829_ = lean_box(0);
v_isShared_830_ = v_isSharedCheck_838_;
goto v_resetjp_828_;
}
v_resetjp_828_:
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_834_; 
v___x_831_ = lean_box(0);
v___x_832_ = l_Lean_MessageLog_add(v___x_816_, v_messages_825_);
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 7, v___x_832_);
v___x_834_ = v___x_829_;
goto v_reusejp_833_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v_env_818_);
lean_ctor_set(v_reuseFailAlloc_837_, 1, v_nextMacroScope_819_);
lean_ctor_set(v_reuseFailAlloc_837_, 2, v_ngen_820_);
lean_ctor_set(v_reuseFailAlloc_837_, 3, v_auxDeclNGen_821_);
lean_ctor_set(v_reuseFailAlloc_837_, 4, v_traceState_822_);
lean_ctor_set(v_reuseFailAlloc_837_, 5, v_cache_823_);
lean_ctor_set(v_reuseFailAlloc_837_, 6, v_recordedDeps_824_);
lean_ctor_set(v_reuseFailAlloc_837_, 7, v___x_832_);
lean_ctor_set(v_reuseFailAlloc_837_, 8, v_infoState_826_);
lean_ctor_set(v_reuseFailAlloc_837_, 9, v_snapshotTasks_827_);
v___x_834_ = v_reuseFailAlloc_837_;
goto v_reusejp_833_;
}
v_reusejp_833_:
{
lean_object* v___x_835_; uint8_t v_tag_836_; 
v___x_835_ = lean_st_ref_put(v___y_811_, v___x_834_);
v_tag_836_ = 0;
struct lean_results_1 _res = {v___x_831_, v_tag_836_};
return _res;
}
}
}
v___jp_839_:
{
lean_object* v_fileName_848_; lean_object* v_fileMap_849_; lean_object* v___x_850_; lean_object* v___y_851_; uint8_t v___y_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; 
v_fileName_848_ = lean_ctor_get(v___y_842_, 0);
v_fileMap_849_ = lean_ctor_get(v___y_842_, 1);
v___x_850_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_794_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2_spec__4(v___x_850_, v___y_797_, v___y_798_, v___y_799_, v___y_800_);
v___y_851_ = _res.v0;
v___y_852_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_849_, 2);
v___x_853_ = l_Lean_FileMap_toPosition(v_fileMap_849_, v___y_846_);
lean_dec(v___y_846_);
v___x_854_ = l_Lean_FileMap_toPosition(v_fileMap_849_, v___y_847_);
lean_dec(v___y_847_);
v___x_855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_855_, 0, v___x_854_);
v___x_856_ = ((lean_object*)(l_Lean_Meta_Simp_mkLoopWarningMsg___closed__3));
if (v___y_844_ == 0)
{
lean_dec_ref(v___y_841_);
v___y_803_ = v___x_855_;
v___y_804_ = v___x_853_;
v___y_805_ = v___y_843_;
v___y_806_ = v___y_851_;
v___y_807_ = v___x_856_;
v___y_808_ = v___y_845_;
v___y_809_ = v_fileName_848_;
v_toCold_810_ = v___y_840_;
v___y_811_ = v___y_800_;
goto v___jp_802_;
}
else
{
uint8_t v___x_857_; 
lean_inc(v___y_851_);
v___x_857_ = l_Lean_MessageData_hasTag(v___y_841_, v___y_851_);
if (v___x_857_ == 0)
{
lean_object* v___x_858_; uint8_t v_tag_859_; 
lean_dec_ref_known(v___x_855_, 1);
lean_dec_ref(v___x_853_);
lean_dec(v___y_851_);
v___x_858_ = lean_box(0);
v_tag_859_ = 0;
struct lean_results_1 _res = {v___x_858_, v_tag_859_};
return _res;
}
else
{
v___y_803_ = v___x_855_;
v___y_804_ = v___x_853_;
v___y_805_ = v___y_843_;
v___y_806_ = v___y_851_;
v___y_807_ = v___x_856_;
v___y_808_ = v___y_845_;
v___y_809_ = v_fileName_848_;
v_toCold_810_ = v___y_840_;
v___y_811_ = v___y_800_;
goto v___jp_802_;
}
}
}
v___jp_860_:
{
lean_object* v___x_868_; 
v___x_868_ = l_Lean_Syntax_getTailPos_x3f(v___y_866_, v___y_865_);
lean_dec(v___y_866_);
if (!lean_is_scalar(v___x_868_))
{
lean_object* v_val_869_; 
v_val_869_ = lean_ctor_get(v___x_868_, 0);
lean_inc(v_val_869_);
lean_dec_ref_known(v___x_868_, 1);
v___y_840_ = v___y_861_;
v___y_841_ = v___y_862_;
v___y_842_ = v___y_861_;
v___y_843_ = v___y_864_;
v___y_844_ = v___y_863_;
v___y_845_ = v___y_865_;
v___y_846_ = v___y_867_;
v___y_847_ = v_val_869_;
goto v___jp_839_;
}
else
{
lean_inc(v___y_867_);
v___y_840_ = v___y_861_;
v___y_841_ = v___y_862_;
v___y_842_ = v___y_861_;
v___y_843_ = v___y_864_;
v___y_844_ = v___y_863_;
v___y_845_ = v___y_865_;
v___y_846_ = v___y_867_;
v___y_847_ = v___y_867_;
goto v___jp_839_;
}
}
v___jp_870_:
{
lean_object* v_toCold_873_; lean_object* v_ref_874_; uint8_t v_suppressElabErrors_875_; lean_object* v___x_876_; lean_object* v___f_877_; lean_object* v_ref_878_; lean_object* v___x_879_; 
v_toCold_873_ = lean_ctor_get(v___y_799_, 0);
v_ref_874_ = lean_ctor_get(v___y_799_, 2);
v_suppressElabErrors_875_ = lean_ctor_get_uint8(v___y_799_, sizeof(void*)*3 + 2);
v___x_876_ = lean_box(v_suppressElabErrors_875_);
v___f_877_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_877_, 0, v___x_876_);
v_ref_878_ = l_Lean_replaceRef(v_ref_793_, v_ref_874_);
v___x_879_ = l_Lean_Syntax_getPos_x3f(v_ref_878_, v___y_871_);
if (!lean_is_scalar(v___x_879_))
{
lean_object* v_val_881_; 
v_val_881_ = lean_ctor_get(v___x_879_, 0);
lean_inc(v_val_881_);
lean_dec_ref_known(v___x_879_, 1);
v___y_861_ = v_toCold_873_;
v___y_862_ = v___f_877_;
v___y_863_ = v_suppressElabErrors_875_;
v___y_864_ = v___y_872_;
v___y_865_ = v___y_871_;
v___y_866_ = v_ref_878_;
v___y_867_ = v_val_881_;
goto v___jp_860_;
}
else
{
lean_object* v___x_880_; 
v___x_880_ = lean_unsigned_to_nat(0u);
v___y_861_ = v_toCold_873_;
v___y_862_ = v___f_877_;
v___y_863_ = v_suppressElabErrors_875_;
v___y_864_ = v___y_872_;
v___y_865_ = v___y_871_;
v___y_866_ = v_ref_878_;
v___y_867_ = v___x_880_;
goto v___jp_860_;
}
}
v___jp_883_:
{
uint8_t v___x_885_; uint8_t v___x_886_; 
v___x_885_ = 1;
v___x_886_ = l_Lean_instBEqMessageSeverity_beq(v_severity_795_, v___x_885_);
if (v___x_886_ == 0)
{
v___y_871_ = v___y_884_;
v___y_872_ = v_severity_795_;
goto v___jp_870_;
}
else
{
lean_object* v___x_887_; lean_object* v___x_888_; uint8_t v___x_889_; 
v___x_887_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_799_);
v___x_888_ = l_Lean_warningAsError;
v___x_889_ = l_Lean_Option_get___at___00Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2_spec__6(v___x_887_, v___x_888_);
lean_dec_ref(v___x_887_);
if (v___x_889_ == 0)
{
v___y_871_ = v___y_884_;
v___y_872_ = v_severity_795_;
goto v___jp_870_;
}
else
{
v___y_871_ = v___y_884_;
v___y_872_ = v___x_882_;
goto v___jp_870_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_ref_894_, lean_object* v_msgData_895_, lean_object* v_severity_896_, lean_object* v_isSilent_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_){
_start:
{
uint8_t v_severity_boxed_903_; uint8_t v_isSilent_boxed_904_; lean_object* v_res_905_; 
v_severity_boxed_903_ = lean_unbox(v_severity_896_);
v_isSilent_boxed_904_ = lean_unbox(v_isSilent_897_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg(v_ref_894_, v_msgData_895_, v_severity_boxed_903_, v_isSilent_boxed_904_, v___y_898_, v___y_899_, v___y_900_, v___y_901_);
v_res_905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_905_, 0, _res.v0);
}
lean_dec(v___y_901_);
lean_dec_ref(v___y_900_);
lean_dec(v___y_899_);
lean_dec_ref(v___y_898_);
lean_dec(v_ref_894_);
return v_res_905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0(lean_object* v_ref_906_, lean_object* v_msgData_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_){
_start:
{
uint8_t v___x_916_; uint8_t v___x_917_; 
v___x_916_ = 1;
v___x_917_ = 0;
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg(v_ref_906_, v_msgData_907_, v___x_916_, v___x_917_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0___boxed(lean_object* v_ref_920_, lean_object* v_msgData_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_){
_start:
{
lean_object* v_res_930_; 
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0(v_ref_920_, v_msgData_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_);
v_res_930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_930_, 0, _res.v0);
}
lean_dec(v___y_928_);
lean_dec_ref(v___y_927_);
lean_dec(v___y_926_);
lean_dec_ref(v___y_925_);
lean_dec(v___y_924_);
lean_dec_ref(v___y_923_);
lean_dec(v___y_922_);
lean_dec(v_ref_920_);
return v_res_930_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__1(void){
_start:
{
lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_932_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__0));
v___x_933_ = l_Lean_stringToMessageData(v___x_932_);
return v___x_933_;
}
}
static lean_object* _init_l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__3(void){
_start:
{
lean_object* v___x_935_; lean_object* v___x_936_; 
v___x_935_ = ((lean_object*)(l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__2));
v___x_936_ = l_Lean_stringToMessageData(v___x_935_);
return v___x_936_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0(lean_object* v_linterOption_937_, lean_object* v_stx_938_, lean_object* v_msg_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_){
_start:
{
lean_object* v_name_948_; lean_object* v___x_950_; uint8_t v_isShared_951_; uint8_t v_isSharedCheck_967_; 
v_name_948_ = lean_ctor_get(v_linterOption_937_, 0);
v_isSharedCheck_967_ = !lean_is_exclusive(v_linterOption_937_);
if (v_isSharedCheck_967_ == 0)
{
lean_object* v_unused_968_; 
v_unused_968_ = lean_ctor_get(v_linterOption_937_, 1);
lean_dec(v_unused_968_);
v___x_950_ = v_linterOption_937_;
v_isShared_951_ = v_isSharedCheck_967_;
goto v_resetjp_949_;
}
else
{
lean_inc(v_name_948_);
lean_dec(v_linterOption_937_);
v___x_950_ = lean_box(0);
v_isShared_951_ = v_isSharedCheck_967_;
goto v_resetjp_949_;
}
v_resetjp_949_:
{
lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_955_; 
v___x_952_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__1, &l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__1_once, _init_l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__1);
lean_inc(v_name_948_);
v___x_953_ = l_Lean_MessageData_ofName(v_name_948_);
if (v_isShared_951_ == 0)
{
lean_ctor_set_tag(v___x_950_, 8);
lean_ctor_set(v___x_950_, 1, v___x_953_);
lean_ctor_set(v___x_950_, 0, v___x_952_);
v___x_955_ = v___x_950_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_966_; 
v_reuseFailAlloc_966_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_966_, 0, v___x_952_);
lean_ctor_set(v_reuseFailAlloc_966_, 1, v___x_953_);
v___x_955_ = v_reuseFailAlloc_966_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v_disable_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___y_964_; uint8_t v___y_965_; 
v___x_956_ = lean_obj_once(&l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__3, &l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__3_once, _init_l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___closed__3);
v___x_957_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_957_, 0, v___x_955_);
lean_ctor_set(v___x_957_, 1, v___x_956_);
v_disable_958_ = l_Lean_MessageData_note(v___x_957_);
v___x_959_ = l_Lean_Linter_linterMessageTag;
v___x_960_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_960_, 0, v_msg_939_);
lean_ctor_set(v___x_960_, 1, v_disable_958_);
v___x_961_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_961_, 0, v___x_959_);
lean_ctor_set(v___x_961_, 1, v___x_960_);
v___x_962_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_962_, 0, v_name_948_);
lean_ctor_set(v___x_962_, 1, v___x_961_);
lean_inc(v_stx_938_);
v___x_963_ = lean_alloc_ctor(12, 2, 0);
lean_ctor_set(v___x_963_, 0, v_stx_938_);
lean_ctor_set(v___x_963_, 1, v___x_962_);
{
struct lean_results_1 _res = l_Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0(v_stx_938_, v___x_963_, v___y_940_, v___y_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_);
v___y_964_ = _res.v0;
v___y_965_ = _res.v1;
}
lean_dec(v_stx_938_);
struct lean_results_1 _res = {v___y_964_, v___y_965_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0___boxed(lean_object* v_linterOption_969_, lean_object* v_stx_970_, lean_object* v_msg_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_, lean_object* v___y_977_, lean_object* v___y_978_, lean_object* v___y_979_){
_start:
{
lean_object* v_res_980_; 
{
struct lean_results_1 _res = l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0(v_linterOption_969_, v_stx_970_, v_msg_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_, v___y_976_, v___y_977_, v___y_978_);
v_res_980_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_980_, 0, _res.v0);
}
lean_dec(v___y_978_);
lean_dec_ref(v___y_977_);
lean_dec(v___y_976_);
lean_dec_ref(v___y_975_);
lean_dec(v___y_974_);
lean_dec_ref(v___y_973_);
lean_dec(v___y_972_);
return v_res_980_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Simp_checkLoops_spec__1_spec__2(lean_object* v_msgData_981_, uint8_t v_severity_982_, uint8_t v_isSilent_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_){
_start:
{
lean_object* v_ref_992_; 
v_ref_992_ = lean_ctor_get(v___y_989_, 2);
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg(v_ref_992_, v_msgData_981_, v_severity_982_, v_isSilent_983_, v___y_987_, v___y_988_, v___y_989_, v___y_990_);
}
}
LEAN_EXPORT lean_object* l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Simp_checkLoops_spec__1_spec__2___boxed(lean_object* v_msgData_995_, lean_object* v_severity_996_, lean_object* v_isSilent_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_){
_start:
{
uint8_t v_severity_boxed_1006_; uint8_t v_isSilent_boxed_1007_; lean_object* v_res_1008_; 
v_severity_boxed_1006_ = lean_unbox(v_severity_996_);
v_isSilent_boxed_1007_ = lean_unbox(v_isSilent_997_);
{
struct lean_results_1 _res = l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Simp_checkLoops_spec__1_spec__2(v_msgData_995_, v_severity_boxed_1006_, v_isSilent_boxed_1007_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_);
v_res_1008_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1008_, 0, _res.v0);
}
lean_dec(v___y_1004_);
lean_dec_ref(v___y_1003_);
lean_dec(v___y_1002_);
lean_dec_ref(v___y_1001_);
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec(v___y_998_);
return v_res_1008_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logWarning___at___00Lean_Meta_Simp_checkLoops_spec__1(lean_object* v_msgData_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_){
_start:
{
uint8_t v___x_1018_; uint8_t v___x_1019_; 
v___x_1018_ = 1;
v___x_1019_ = 0;
return l_Lean_log___at___00Lean_logWarning___at___00Lean_Meta_Simp_checkLoops_spec__1_spec__2(v_msgData_1009_, v___x_1018_, v___x_1019_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_);
}
}
LEAN_EXPORT lean_object* l_Lean_logWarning___at___00Lean_Meta_Simp_checkLoops_spec__1___boxed(lean_object* v_msgData_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_){
_start:
{
lean_object* v_res_1031_; 
{
struct lean_results_1 _res = l_Lean_logWarning___at___00Lean_Meta_Simp_checkLoops_spec__1(v_msgData_1022_, v___y_1023_, v___y_1024_, v___y_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_);
v_res_1031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1031_, 0, _res.v0);
}
lean_dec(v___y_1029_);
lean_dec_ref(v___y_1028_);
lean_dec(v___y_1027_);
lean_dec_ref(v___y_1026_);
lean_dec(v___y_1025_);
lean_dec_ref(v___y_1024_);
lean_dec(v___y_1023_);
return v_res_1031_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_checkLoops___lam__0___closed__4(void){
_start:
{
lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1043_; 
v___x_1041_ = ((lean_object*)(l_Lean_Meta_Simp_checkLoops___lam__0___closed__2));
v___x_1042_ = ((lean_object*)(l_Lean_Meta_Simp_checkLoops___lam__0___closed__3));
v___x_1043_ = l_Lean_Name_append(v___x_1042_, v___x_1041_);
return v___x_1043_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_checkLoops___lam__0___closed__6(void){
_start:
{
lean_object* v___x_1045_; lean_object* v___x_1046_; 
v___x_1045_ = ((lean_object*)(l_Lean_Meta_Simp_checkLoops___lam__0___closed__5));
v___x_1046_ = l_Lean_stringToMessageData(v___x_1045_);
return v___x_1046_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_checkLoops___lam__0___closed__8(void){
_start:
{
lean_object* v___x_1048_; lean_object* v___x_1049_; 
v___x_1048_ = ((lean_object*)(l_Lean_Meta_Simp_checkLoops___lam__0___closed__7));
v___x_1049_ = l_Lean_stringToMessageData(v___x_1048_);
return v___x_1049_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_checkLoops___lam__0(uint8_t v_force_1050_, lean_object* v_thm_1051_, lean_object* v___x_1052_, lean_object* v_origin_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_){
_start:
{
lean_object* v___x_1075_; 
v___x_1075_ = lean_simp(v___x_1052_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_);
if (lean_ptr_tag(v___x_1075_) == 0)
{
lean_object* v___x_1076_; uint8_t v_tag_1077_; 
lean_dec_ref_known(v___x_1075_, 1);
lean_dec_ref(v_origin_1053_);
lean_dec_ref(v_thm_1051_);
v___x_1076_ = lean_box(0);
v_tag_1077_ = 0;
struct lean_results_1 _res = {v___x_1076_, v_tag_1077_};
return _res;
}
else
{
lean_object* v_a_1078_; uint8_t v___x_1079_; 
v_a_1078_ = lean_ctor_get(v___x_1075_, 0);
lean_inc(v_a_1078_);
lean_dec_ref_known(v___x_1075_, 1);
v___x_1079_ = l_Lean_Exception_isInterrupt(v_a_1078_);
if (v___x_1079_ == 0)
{
lean_object* v_toCold_1080_; lean_object* v_options_1081_; uint8_t v_hasTrace_1082_; 
v_toCold_1080_ = lean_ctor_get(v___y_1059_, 0);
v_options_1081_ = lean_ctor_get(v_toCold_1080_, 2);
v_hasTrace_1082_ = lean_ctor_get_uint8(v_options_1081_, sizeof(void*)*1);
if (v_hasTrace_1082_ == 0)
{
lean_dec(v_a_1078_);
lean_dec_ref(v_origin_1053_);
goto v___jp_1062_;
}
else
{
lean_object* v_inheritedTraceOptions_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; uint8_t v___x_1086_; 
v_inheritedTraceOptions_1083_ = lean_ctor_get(v_toCold_1080_, 11);
v___x_1084_ = ((lean_object*)(l_Lean_Meta_Simp_checkLoops___lam__0___closed__2));
v___x_1085_ = lean_obj_once(&l_Lean_Meta_Simp_checkLoops___lam__0___closed__4, &l_Lean_Meta_Simp_checkLoops___lam__0___closed__4_once, _init_l_Lean_Meta_Simp_checkLoops___lam__0___closed__4);
v___x_1086_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1083_, v_options_1081_, v___x_1085_);
if (v___x_1086_ == 0)
{
lean_dec(v_a_1078_);
lean_dec_ref(v_origin_1053_);
goto v___jp_1062_;
}
else
{
lean_object* v___y_1087_; uint8_t v___y_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___y_1096_; uint8_t v___y_1097_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppOrigin___at___00Lean_Meta_Simp_mkLoopWarningMsg_spec__0___redArg(v_origin_1053_);
v___y_1087_ = _res.v0;
v___y_1088_ = _res.v1;
}
v___x_1089_ = lean_obj_once(&l_Lean_Meta_Simp_checkLoops___lam__0___closed__6, &l_Lean_Meta_Simp_checkLoops___lam__0___closed__6_once, _init_l_Lean_Meta_Simp_checkLoops___lam__0___closed__6);
v___x_1090_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1090_, 0, v___x_1089_);
lean_ctor_set(v___x_1090_, 1, v___y_1087_);
v___x_1091_ = lean_obj_once(&l_Lean_Meta_Simp_checkLoops___lam__0___closed__8, &l_Lean_Meta_Simp_checkLoops___lam__0___closed__8_once, _init_l_Lean_Meta_Simp_checkLoops___lam__0___closed__8);
v___x_1092_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1092_, 0, v___x_1090_);
lean_ctor_set(v___x_1092_, 1, v___x_1091_);
v___x_1093_ = l_Lean_Exception_toMessageData(v_a_1078_);
lean_dec(v_a_1078_);
v___x_1094_ = l_Lean_indentD(v___x_1093_);
v___x_1095_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1095_, 0, v___x_1092_);
lean_ctor_set(v___x_1095_, 1, v___x_1094_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2___redArg(v___x_1084_, v___x_1095_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_);
v___y_1096_ = _res.v0;
v___y_1097_ = _res.v1;
}
if (v___y_1097_ == 0)
{
lean_dec(v___y_1096_);
goto v___jp_1062_;
}
else
{
lean_dec_ref(v_thm_1051_);
struct lean_results_1 _res = {v___y_1096_, v___y_1097_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1098_; 
lean_dec_ref(v_origin_1053_);
lean_dec_ref(v_thm_1051_);
v_tag_1098_ = 1;
struct lean_results_1 _res = {v_a_1078_, v_tag_1098_};
return _res;
}
}
v___jp_1062_:
{
if (v_force_1050_ == 0)
{
lean_object* v_ref_1063_; lean_object* v___y_1064_; uint8_t v___y_1065_; 
v_ref_1063_ = lean_ctor_get(v___y_1059_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mkLoopWarningMsg(v_thm_1051_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_);
v___y_1064_ = _res.v0;
v___y_1065_ = _res.v1;
}
if (v___y_1065_ == 0)
{
lean_object* v___x_1066_; 
v___x_1066_ = l_Lean_Meta_Simp_linter_loopingSimpArgs;
lean_inc(v_ref_1063_);
return l_Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0(v___x_1066_, v_ref_1063_, v___y_1064_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_);
}
else
{
uint8_t v_tag_1069_; 
v_tag_1069_ = 1;
struct lean_results_1 _res = {v___y_1064_, v_tag_1069_};
return _res;
}
}
else
{
lean_object* v___y_1070_; uint8_t v___y_1071_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_mkLoopWarningMsg(v_thm_1051_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_);
v___y_1070_ = _res.v0;
v___y_1071_ = _res.v1;
}
if (v___y_1071_ == 0)
{
return l_Lean_logWarning___at___00Lean_Meta_Simp_checkLoops_spec__1(v___y_1070_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_);
}
else
{
uint8_t v_tag_1074_; 
v_tag_1074_ = 1;
struct lean_results_1 _res = {v___y_1070_, v_tag_1074_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_checkLoops___lam__0___boxed(lean_object* v_force_1099_, lean_object* v_thm_1100_, lean_object* v___x_1101_, lean_object* v_origin_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_){
_start:
{
uint8_t v_force_boxed_1111_; lean_object* v_res_1112_; 
v_force_boxed_1111_ = lean_unbox(v_force_1099_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_checkLoops___lam__0(v_force_boxed_1111_, v_thm_1100_, v___x_1101_, v_origin_1102_, v___y_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_, v___y_1109_);
v_res_1112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1112_, 0, _res.v0);
}
lean_dec(v___y_1109_);
lean_dec_ref(v___y_1108_);
lean_dec(v___y_1107_);
lean_dec_ref(v___y_1106_);
lean_dec(v___y_1105_);
lean_dec_ref(v___y_1104_);
lean_dec(v___y_1103_);
return v_res_1112_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__0(void){
_start:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; 
v___x_1113_ = lean_box(0);
v___x_1114_ = lean_unsigned_to_nat(16u);
v___x_1115_ = lean_mk_array(v___x_1114_, v___x_1113_);
return v___x_1115_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__1(void){
_start:
{
lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; 
v___x_1116_ = lean_obj_once(&l_Lean_Meta_Simp_checkLoops___lam__1___closed__0, &l_Lean_Meta_Simp_checkLoops___lam__1___closed__0_once, _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__0);
v___x_1117_ = lean_unsigned_to_nat(0u);
v___x_1118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1118_, 0, v___x_1117_);
lean_ctor_set(v___x_1118_, 1, v___x_1116_);
return v___x_1118_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__2(void){
_start:
{
lean_object* v___x_1119_; lean_object* v___x_1120_; 
v___x_1119_ = lean_obj_once(&l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__0, &l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__0_once, _init_l_Lean_Meta_Simp_withFreshUsedTheorems___redArg___closed__0);
v___x_1120_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1120_, 0, v___x_1119_);
return v___x_1120_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__3(void){
_start:
{
lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; 
v___x_1121_ = lean_unsigned_to_nat(0u);
v___x_1122_ = lean_obj_once(&l_Lean_Meta_Simp_checkLoops___lam__1___closed__2, &l_Lean_Meta_Simp_checkLoops___lam__1___closed__2_once, _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__2);
v___x_1123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1123_, 0, v___x_1122_);
lean_ctor_set(v___x_1123_, 1, v___x_1121_);
return v___x_1123_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__4(void){
_start:
{
lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; 
v___x_1124_ = lean_unsigned_to_nat(32u);
v___x_1125_ = lean_mk_empty_array_with_capacity(v___x_1124_);
v___x_1126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1126_, 0, v___x_1125_);
return v___x_1126_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__5(void){
_start:
{
size_t v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; 
v___x_1127_ = ((size_t)5ULL);
v___x_1128_ = lean_unsigned_to_nat(0u);
v___x_1129_ = lean_unsigned_to_nat(32u);
v___x_1130_ = lean_mk_empty_array_with_capacity(v___x_1129_);
v___x_1131_ = lean_obj_once(&l_Lean_Meta_Simp_checkLoops___lam__1___closed__4, &l_Lean_Meta_Simp_checkLoops___lam__1___closed__4_once, _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__4);
v___x_1132_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1132_, 0, v___x_1131_);
lean_ctor_set(v___x_1132_, 1, v___x_1130_);
lean_ctor_set(v___x_1132_, 2, v___x_1128_);
lean_ctor_set(v___x_1132_, 3, v___x_1128_);
lean_ctor_set_usize(v___x_1132_, 4, v___x_1127_);
return v___x_1132_;
}
}
static lean_object* _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__6(void){
_start:
{
lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; 
v___x_1133_ = lean_obj_once(&l_Lean_Meta_Simp_checkLoops___lam__1___closed__5, &l_Lean_Meta_Simp_checkLoops___lam__1___closed__5_once, _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__5);
v___x_1134_ = lean_obj_once(&l_Lean_Meta_Simp_checkLoops___lam__1___closed__2, &l_Lean_Meta_Simp_checkLoops___lam__1___closed__2_once, _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__2);
v___x_1135_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1135_, 0, v___x_1134_);
lean_ctor_set(v___x_1135_, 1, v___x_1134_);
lean_ctor_set(v___x_1135_, 2, v___x_1134_);
lean_ctor_set(v___x_1135_, 3, v___x_1133_);
return v___x_1135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_checkLoops___lam__1(uint8_t v_force_1136_, lean_object* v_thm_1137_, lean_object* v_origin_1138_, uint8_t v_a_1139_, lean_object* v_ctxt_1140_, lean_object* v_methods_1141_, lean_object* v___xs_1142_, lean_object* v_type_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_){
_start:
{
lean_object* v___x_1149_; 
v___x_1149_ = lean_whnf(v_type_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_);
if (lean_ptr_tag(v___x_1149_) == 0)
{
lean_object* v_a_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___f_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; lean_object* v___x_1160_; lean_object* v___x_1161_; lean_object* v___y_1162_; uint8_t v___y_1163_; 
v_a_1150_ = lean_ctor_get(v___x_1149_, 0);
lean_inc(v_a_1150_);
lean_dec_ref_known(v___x_1149_, 1);
v___x_1151_ = l_Lean_Expr_appArg_x21(v_a_1150_);
lean_dec(v_a_1150_);
v___x_1152_ = lean_box(v_force_1136_);
v___f_1153_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_checkLoops___lam__0___boxed), 12, 4);
lean_closure_set(v___f_1153_, 0, v___x_1152_);
lean_closure_set(v___f_1153_, 1, v_thm_1137_);
lean_closure_set(v___f_1153_, 2, v___x_1151_);
lean_closure_set(v___f_1153_, 3, v_origin_1138_);
v___x_1154_ = lean_unsigned_to_nat(0u);
v___x_1155_ = lean_obj_once(&l_Lean_Meta_Simp_checkLoops___lam__1___closed__1, &l_Lean_Meta_Simp_checkLoops___lam__1___closed__1_once, _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__1);
v___x_1156_ = lean_obj_once(&l_Lean_Meta_Simp_checkLoops___lam__1___closed__2, &l_Lean_Meta_Simp_checkLoops___lam__1___closed__2_once, _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__2);
v___x_1157_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1157_, 0, v___x_1155_);
lean_ctor_set(v___x_1157_, 1, v___x_1156_);
lean_ctor_set_uint8(v___x_1157_, sizeof(void*)*2, v_a_1139_);
v___x_1158_ = lean_obj_once(&l_Lean_Meta_Simp_checkLoops___lam__1___closed__3, &l_Lean_Meta_Simp_checkLoops___lam__1___closed__3_once, _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__3);
v___x_1159_ = lean_obj_once(&l_Lean_Meta_Simp_checkLoops___lam__1___closed__6, &l_Lean_Meta_Simp_checkLoops___lam__1___closed__6_once, _init_l_Lean_Meta_Simp_checkLoops___lam__1___closed__6);
v___x_1160_ = lean_box(0);
v___x_1161_ = lean_alloc_ctor(0, 12, 0);
lean_ctor_set(v___x_1161_, 0, v___x_1157_);
lean_ctor_set(v___x_1161_, 1, v___x_1155_);
lean_ctor_set(v___x_1161_, 2, v___x_1155_);
lean_ctor_set(v___x_1161_, 3, v___x_1155_);
lean_ctor_set(v___x_1161_, 4, v___x_1158_);
lean_ctor_set(v___x_1161_, 5, v___x_1154_);
lean_ctor_set(v___x_1161_, 6, v___x_1159_);
lean_ctor_set(v___x_1161_, 7, v___x_1154_);
lean_ctor_set(v___x_1161_, 8, v___x_1160_);
lean_ctor_set(v___x_1161_, 9, v___x_1160_);
lean_ctor_set(v___x_1161_, 10, v___x_1160_);
lean_ctor_set(v___x_1161_, 11, v___x_1160_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_SimpM_run___redArg(v_ctxt_1140_, v___x_1161_, v_methods_1141_, v___f_1153_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_);
v___y_1162_ = _res.v0;
v___y_1163_ = _res.v1;
}
if (v___y_1163_ == 0)
{
lean_object* v___x_1164_; uint8_t v_tag_1165_; 
lean_dec(v___y_1162_);
v___x_1164_ = lean_box(0);
v_tag_1165_ = 0;
struct lean_results_1 _res = {v___x_1164_, v_tag_1165_};
return _res;
}
else
{
uint8_t v_tag_1166_; 
v_tag_1166_ = 1;
struct lean_results_1 _res = {v___y_1162_, v_tag_1166_};
return _res;
}
}
else
{
lean_object* v_a_1167_; uint8_t v_tag_1168_; 
lean_dec_ref(v_methods_1141_);
lean_dec_ref(v_ctxt_1140_);
lean_dec_ref(v_origin_1138_);
lean_dec_ref(v_thm_1137_);
v_a_1167_ = lean_ctor_get(v___x_1149_, 0);
lean_inc(v_a_1167_);
lean_dec_ref_known(v___x_1149_, 1);
v_tag_1168_ = 1;
struct lean_results_1 _res = {v_a_1167_, v_tag_1168_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_checkLoops___lam__1___boxed(lean_object* v_force_1169_, lean_object* v_thm_1170_, lean_object* v_origin_1171_, lean_object* v_a_1172_, lean_object* v_ctxt_1173_, lean_object* v_methods_1174_, lean_object* v___xs_1175_, lean_object* v_type_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_){
_start:
{
uint8_t v_force_boxed_1182_; uint8_t v_a_19890__boxed_1183_; lean_object* v_res_1184_; 
v_force_boxed_1182_ = lean_unbox(v_force_1169_);
v_a_19890__boxed_1183_ = lean_unbox(v_a_1172_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_checkLoops___lam__1(v_force_boxed_1182_, v_thm_1170_, v_origin_1171_, v_a_19890__boxed_1183_, v_ctxt_1173_, v_methods_1174_, v___xs_1175_, v_type_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_);
v_res_1184_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1184_, 0, _res.v0);
}
lean_dec(v___y_1180_);
lean_dec_ref(v___y_1179_);
lean_dec(v___y_1178_);
lean_dec_ref(v___y_1177_);
lean_dec_ref(v___xs_1175_);
return v_res_1184_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Simp_checkLoops(uint8_t v_force_1185_, lean_object* v_ctxt_1186_, lean_object* v_methods_1187_, lean_object* v_thm_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_){
_start:
{
lean_object* v___y_1194_; uint8_t v___y_1195_; 
{
struct lean_results_1 _res = l_Lean_Meta_Simp_shouldCheckLoops(v_force_1185_, v_ctxt_1186_, v_a_1191_, v_a_1192_);
v___y_1194_ = _res.v0;
v___y_1195_ = _res.v1;
}
if (v___y_1195_ == 0)
{
uint8_t v___x_1196_; 
v___x_1196_ = lean_unbox(v___y_1194_);
if (v___x_1196_ == 0)
{
lean_object* v___x_1197_; uint8_t v_tag_1198_; 
lean_dec(v___y_1194_);
lean_dec_ref(v_thm_1188_);
lean_dec_ref(v_methods_1187_);
lean_dec_ref(v_ctxt_1186_);
v___x_1197_ = lean_box(0);
v_tag_1198_ = 0;
struct lean_results_1 _res = {v___x_1197_, v_tag_1198_};
return _res;
}
else
{
lean_object* v_proof_1199_; lean_object* v_origin_1200_; uint8_t v___x_1201_; 
v_proof_1199_ = lean_ctor_get(v_thm_1188_, 2);
v_origin_1200_ = lean_ctor_get(v_thm_1188_, 4);
v___x_1201_ = l_Lean_Expr_hasFVar(v_proof_1199_);
if (v___x_1201_ == 0)
{
lean_object* v___x_1202_; lean_object* v___f_1203_; lean_object* v___y_1204_; uint8_t v___y_1205_; 
v___x_1202_ = lean_box(v_force_1185_);
lean_inc_ref(v_origin_1200_);
lean_inc_ref(v_thm_1188_);
v___f_1203_ = lean_alloc_closure((void*)(l_Lean_Meta_Simp_checkLoops___lam__1___boxed), 13, 6);
lean_closure_set(v___f_1203_, 0, v___x_1202_);
lean_closure_set(v___f_1203_, 1, v_thm_1188_);
lean_closure_set(v___f_1203_, 2, v_origin_1200_);
lean_closure_set(v___f_1203_, 3, v___y_1194_);
lean_closure_set(v___f_1203_, 4, v_ctxt_1186_);
lean_closure_set(v___f_1203_, 5, v_methods_1187_);
{
struct lean_results_1 _res = l_Lean_Meta_SimpTheorem_getValue(v_thm_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_);
v___y_1204_ = _res.v0;
v___y_1205_ = _res.v1;
}
if (v___y_1205_ == 0)
{
lean_object* v___x_1206_; 
v___x_1206_ = lean_infer_type(v___y_1204_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_);
if (lean_ptr_tag(v___x_1206_) == 0)
{
lean_object* v_a_1207_; 
v_a_1207_ = lean_ctor_get(v___x_1206_, 0);
lean_inc(v_a_1207_);
lean_dec_ref_known(v___x_1206_, 1);
return l_Lean_Meta_forallTelescopeReducing___at___00Lean_Meta_Simp_checkLoops_spec__3___redArg(v_a_1207_, v___f_1203_, v___x_1201_, v___x_1201_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_);
}
else
{
lean_object* v_a_1210_; uint8_t v_tag_1211_; 
lean_dec_ref(v___f_1203_);
v_a_1210_ = lean_ctor_get(v___x_1206_, 0);
lean_inc(v_a_1210_);
lean_dec_ref_known(v___x_1206_, 1);
v_tag_1211_ = 1;
struct lean_results_1 _res = {v_a_1210_, v_tag_1211_};
return _res;
}
}
else
{
uint8_t v_tag_1212_; 
lean_dec_ref(v___f_1203_);
v_tag_1212_ = 1;
struct lean_results_1 _res = {v___y_1204_, v_tag_1212_};
return _res;
}
}
else
{
lean_object* v___x_1213_; uint8_t v_tag_1214_; 
lean_dec(v___y_1194_);
lean_dec_ref(v_thm_1188_);
lean_dec_ref(v_methods_1187_);
lean_dec_ref(v_ctxt_1186_);
v___x_1213_ = lean_box(0);
v_tag_1214_ = 0;
struct lean_results_1 _res = {v___x_1213_, v_tag_1214_};
return _res;
}
}
}
else
{
uint8_t v_tag_1215_; 
lean_dec_ref(v_thm_1188_);
lean_dec_ref(v_methods_1187_);
lean_dec_ref(v_ctxt_1186_);
v_tag_1215_ = 1;
struct lean_results_1 _res = {v___y_1194_, v_tag_1215_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Simp_checkLoops___boxed(lean_object* v_force_1216_, lean_object* v_ctxt_1217_, lean_object* v_methods_1218_, lean_object* v_thm_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_){
_start:
{
uint8_t v_force_boxed_1225_; lean_object* v_res_1226_; 
v_force_boxed_1225_ = lean_unbox(v_force_1216_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_checkLoops(v_force_boxed_1225_, v_ctxt_1217_, v_methods_1218_, v_thm_1219_, v_a_1220_, v_a_1221_, v_a_1222_, v_a_1223_);
v_res_1226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1226_, 0, _res.v0);
}
lean_dec(v_a_1223_);
lean_dec_ref(v_a_1222_);
lean_dec(v_a_1221_);
lean_dec_ref(v_a_1220_);
return v_res_1226_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2(lean_object* v_cls_1227_, lean_object* v_msg_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2___redArg(v_cls_1227_, v_msg_1228_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2___boxed(lean_object* v_cls_1239_, lean_object* v_msg_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_){
_start:
{
lean_object* v_res_1249_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Simp_checkLoops_spec__2(v_cls_1239_, v_msg_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_);
v_res_1249_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1249_, 0, _res.v0);
}
lean_dec(v___y_1247_);
lean_dec_ref(v___y_1246_);
lean_dec(v___y_1245_);
lean_dec_ref(v___y_1244_);
lean_dec(v___y_1243_);
lean_dec_ref(v___y_1242_);
lean_dec(v___y_1241_);
return v_res_1249_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2(lean_object* v_ref_1250_, lean_object* v_msgData_1251_, uint8_t v_severity_1252_, uint8_t v_isSilent_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_){
_start:
{
return l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___redArg(v_ref_1250_, v_msgData_1251_, v_severity_1252_, v_isSilent_1253_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_);
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2___boxed(lean_object* v_ref_1264_, lean_object* v_msgData_1265_, lean_object* v_severity_1266_, lean_object* v_isSilent_1267_, lean_object* v___y_1268_, lean_object* v___y_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_){
_start:
{
uint8_t v_severity_boxed_1276_; uint8_t v_isSilent_boxed_1277_; lean_object* v_res_1278_; 
v_severity_boxed_1276_ = lean_unbox(v_severity_1266_);
v_isSilent_boxed_1277_ = lean_unbox(v_isSilent_1267_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logWarningAt___at___00Lean_Linter_logLint___at___00Lean_Meta_Simp_checkLoops_spec__0_spec__0_spec__2(v_ref_1264_, v_msgData_1265_, v_severity_boxed_1276_, v_isSilent_boxed_1277_, v___y_1268_, v___y_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_, v___y_1274_);
v_res_1278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1278_, 0, _res.v0);
}
lean_dec(v___y_1274_);
lean_dec_ref(v___y_1273_);
lean_dec(v___y_1272_);
lean_dec_ref(v___y_1271_);
lean_dec(v___y_1270_);
lean_dec_ref(v___y_1269_);
lean_dec(v___y_1268_);
lean_dec(v_ref_1264_);
return v_res_1278_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Linter_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_LoopProtection(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Simp_LoopProtection_0__Lean_Meta_Simp_initFn_00___x40_Lean_Meta_Tactic_Simp_LoopProtection_3636494630____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_Simp_linter_loopingSimpArgs = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_Simp_linter_loopingSimpArgs);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Simp_LoopProtection(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Simp_Types(uint8_t builtin);
lean_object* initialize_Lean_Linter_Init(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Simp_LoopProtection(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Simp_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Linter_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_LoopProtection(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Simp_LoopProtection(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Simp_LoopProtection(builtin);
}
#ifdef __cplusplus
}
#endif
