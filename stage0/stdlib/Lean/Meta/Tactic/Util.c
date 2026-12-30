// Lean compiler output
// Module: Lean.Meta.Tactic.Util
// Imports: public import Lean.Util.ForEachExprWhere public import Lean.Meta.PPGoal import Lean.Meta.AppBuilder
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
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_hasValue(lean_object*, uint8_t);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* l_Lean_Expr_isFVar___boxed(lean_object*);
extern lean_object* l_Lean_ForEachExprWhere_initCache;
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_mod(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint64_t l_Lean_Expr_hash(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_value_x3f(lean_object*, uint8_t);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_mkLabeledSorry(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_MetavarContext_setMVarUserName(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
struct lean_results_1 l_Lean_MVarId_setType___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
struct lean_results_1 l_Lean_Meta_synthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkMVar(lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_register_option(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_mkAppM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
lean_object* l_Lean_MessageData_kind(lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
extern lean_object* l_Lean_instEmptyCollectionFVarIdHashSet;
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l_Lean_extractMacroScopes(lean_object*);
lean_object* l_Lean_MacroScopesView_review(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_array_to_list(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "terminalTacticsAsSorry"};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(40, 215, 222, 176, 152, 52, 0, 225)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(232, 90, 215, 151, 242, 202, 226, 151)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 139, .m_capacity = 139, .m_length = 138, .m_data = "when enabled, terminal tactics such as `grind` and `omega` are replaced with `sorry`. Useful for debugging and fixing bootstrapping issues"};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(69, 233, 55, 94, 186, 188, 252, 158)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(137, 217, 134, 189, 91, 246, 107, 44)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_debug_terminalTacticsAsSorry;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_getTag___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_setTag___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_setTag___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_setTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_setTag___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_appendTag___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_appendTag___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_appendTag(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_appendTag___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_appendTagSuffix(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_appendTagSuffix___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkTacticExMsg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Tactic `"};
static const lean_object* l_Lean_Meta_mkTacticExMsg___closed__0 = (const lean_object*)&l_Lean_Meta_mkTacticExMsg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_mkTacticExMsg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkTacticExMsg___closed__1;
static const lean_string_object l_Lean_Meta_mkTacticExMsg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "` failed"};
static const lean_object* l_Lean_Meta_mkTacticExMsg___closed__2 = (const lean_object*)&l_Lean_Meta_mkTacticExMsg___closed__2_value;
static lean_once_cell_t l_Lean_Meta_mkTacticExMsg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkTacticExMsg___closed__3;
static const lean_string_object l_Lean_Meta_mkTacticExMsg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\n\n"};
static const lean_object* l_Lean_Meta_mkTacticExMsg___closed__4 = (const lean_object*)&l_Lean_Meta_mkTacticExMsg___closed__4_value;
static lean_once_cell_t l_Lean_Meta_mkTacticExMsg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkTacticExMsg___closed__5;
static const lean_string_object l_Lean_Meta_mkTacticExMsg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Meta_mkTacticExMsg___closed__6 = (const lean_object*)&l_Lean_Meta_mkTacticExMsg___closed__6_value;
static lean_once_cell_t l_Lean_Meta_mkTacticExMsg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkTacticExMsg___closed__7;
static const lean_string_object l_Lean_Meta_mkTacticExMsg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l_Lean_Meta_mkTacticExMsg___closed__8 = (const lean_object*)&l_Lean_Meta_mkTacticExMsg___closed__8_value;
static lean_once_cell_t l_Lean_Meta_mkTacticExMsg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkTacticExMsg___closed__9;
static const lean_ctor_object l_Lean_Meta_mkTacticExMsg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_mkTacticExMsg___closed__6_value)}};
static const lean_object* l_Lean_Meta_mkTacticExMsg___closed__10 = (const lean_object*)&l_Lean_Meta_mkTacticExMsg___closed__10_value;
static const lean_ctor_object l_Lean_Meta_mkTacticExMsg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_mkTacticExMsg___closed__10_value)}};
static const lean_object* l_Lean_Meta_mkTacticExMsg___closed__11 = (const lean_object*)&l_Lean_Meta_mkTacticExMsg___closed__11_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkTacticExMsg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkTacticExMsg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwTacticEx___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_throwTacticEx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwTacticEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_throwNestedTacticEx___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "` failed with a nested error:\n"};
static const lean_object* l_Lean_Meta_throwNestedTacticEx___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_throwNestedTacticEx___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_throwNestedTacticEx___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_throwNestedTacticEx___redArg___closed__1;
static const lean_string_object l_Lean_Meta_throwNestedTacticEx___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "nested"};
static const lean_object* l_Lean_Meta_throwNestedTacticEx___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_throwNestedTacticEx___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Meta_throwNestedTacticEx___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_throwNestedTacticEx___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(201, 50, 115, 245, 92, 68, 45, 137)}};
static const lean_object* l_Lean_Meta_throwNestedTacticEx___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_throwNestedTacticEx___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_throwNestedTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwNestedTacticEx___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_throwNestedTacticEx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_throwNestedTacticEx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_checkNotAssigned___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "The metavariable below has already been assigned"};
static const lean_object* l_Lean_MVarId_checkNotAssigned___closed__0 = (const lean_object*)&l_Lean_MVarId_checkNotAssigned___closed__0_value;
static lean_once_cell_t l_Lean_MVarId_checkNotAssigned___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_checkNotAssigned___closed__1;
static const lean_string_object l_Lean_MVarId_checkNotAssigned___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 70, .m_capacity = 70, .m_length = 69, .m_data = "This likely indicates an internal error in this tactic or a prior one"};
static const lean_object* l_Lean_MVarId_checkNotAssigned___closed__2 = (const lean_object*)&l_Lean_MVarId_checkNotAssigned___closed__2_value;
static const lean_ctor_object l_Lean_MVarId_checkNotAssigned___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MVarId_checkNotAssigned___closed__2_value)}};
static const lean_object* l_Lean_MVarId_checkNotAssigned___closed__3 = (const lean_object*)&l_Lean_MVarId_checkNotAssigned___closed__3_value;
static const lean_ctor_object l_Lean_MVarId_checkNotAssigned___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MVarId_checkNotAssigned___closed__3_value)}};
static const lean_object* l_Lean_MVarId_checkNotAssigned___closed__4 = (const lean_object*)&l_Lean_MVarId_checkNotAssigned___closed__4_value;
static lean_once_cell_t l_Lean_MVarId_checkNotAssigned___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_checkNotAssigned___closed__5;
static lean_once_cell_t l_Lean_MVarId_checkNotAssigned___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_checkNotAssigned___closed__6;
static lean_once_cell_t l_Lean_MVarId_checkNotAssigned___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_MVarId_checkNotAssigned___closed__7;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_checkNotAssigned___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_getType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_getType_x27_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_getType_x27_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_getType_x27_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_getType_x27_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getType_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_getType_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(195, 68, 87, 56, 63, 220, 109, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Util"};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(73, 80, 134, 96, 135, 241, 87, 25)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(12, 105, 212, 82, 205, 98, 36, 208)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(141, 108, 151, 68, 40, 185, 49, 39)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(69, 35, 20, 40, 241, 13, 114, 59)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(76, 161, 8, 73, 13, 24, 41, 207)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(37, 240, 21, 38, 82, 97, 50, 244)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(240, 251, 182, 143, 63, 208, 115, 135)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(124, 226, 182, 237, 212, 141, 147, 41)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(185, 251, 116, 130, 175, 2, 54, 62)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(139, 96, 175, 63, 15, 15, 160, 172)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1901113268) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(57, 118, 41, 237, 158, 247, 69, 133)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(170, 149, 39, 205, 173, 64, 129, 232)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(214, 101, 131, 162, 224, 178, 204, 187)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__25_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(23, 46, 117, 252, 169, 255, 192, 57)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__25_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__25_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_admit_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_admit_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_admit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_admit_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__4___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_admit___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_admit___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_admit___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "admit"};
static const lean_object* l_Lean_MVarId_admit___closed__0 = (const lean_object*)&l_Lean_MVarId_admit___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_admit___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_admit___closed__0_value),LEAN_SCALAR_PTR_LITERAL(26, 138, 207, 107, 141, 184, 85, 68)}};
static const lean_object* l_Lean_MVarId_admit___closed__1 = (const lean_object*)&l_Lean_MVarId_admit___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_admit(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_admit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__4(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_headBetaType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_headBetaType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getNondepPropHyps___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_getNondepPropHyps___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getNondepPropHyps___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_getNondepPropHyps___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10_spec__16___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10_spec__16___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18_spec__26_spec__30___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18_spec__26___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Expr_isFVar___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5_spec__8_spec__14___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2___redArg(lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___closed__0_value;
static const lean_closure_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__12_spec__18(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__12_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__12(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__11(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_MVarId_getNondepPropHyps_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_MVarId_getNondepPropHyps_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19_spec__24___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19_spec__24___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__18(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12_spec__21___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12_spec__21___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_MVarId_getNondepPropHyps___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_MVarId_getNondepPropHyps___lam__2___closed__0 = (const lean_object*)&l_Lean_MVarId_getNondepPropHyps___lam__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getNondepPropHyps___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_getNondepPropHyps___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_MVarId_getNondepPropHyps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MVarId_getNondepPropHyps___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MVarId_getNondepPropHyps___closed__0 = (const lean_object*)&l_Lean_MVarId_getNondepPropHyps___closed__0_value;
static const lean_closure_object l_Lean_MVarId_getNondepPropHyps___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_MVarId_getNondepPropHyps___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_MVarId_getNondepPropHyps___closed__1 = (const lean_object*)&l_Lean_MVarId_getNondepPropHyps___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getNondepPropHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_getNondepPropHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_MVarId_getNondepPropHyps_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_MVarId_getNondepPropHyps_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12_spec__21(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12_spec__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5_spec__8_spec__14(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19_spec__24(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19_spec__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10_spec__16(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10_spec__16___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18_spec__26(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18_spec__26_spec__30(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "runtime"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__0_value;
static const lean_string_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "maxRecDepth"};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__1_value;
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 128, 123, 132, 117, 90, 116, 101)}};
static const lean_ctor_object l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(88, 230, 219, 180, 63, 89, 202, 3)}};
static const lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__3;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__4;
static lean_once_cell_t l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_saturate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_saturate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_exactlyOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_exactlyOne___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ensureAtMostOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ensureAtMostOne___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__2_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__1_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getPropHyps(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_getPropHyps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_inferInstance___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 50, .m_capacity = 50, .m_length = 49, .m_data = "`infer_instance` tactic failed to assign instance"};
static const lean_object* l_Lean_MVarId_inferInstance___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_inferInstance___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_inferInstance___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_MVarId_inferInstance___lam__0___closed__0_value)}};
static const lean_object* l_Lean_MVarId_inferInstance___lam__0___closed__1 = (const lean_object*)&l_Lean_MVarId_inferInstance___lam__0___closed__1_value;
static const lean_ctor_object l_Lean_MVarId_inferInstance___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_MVarId_inferInstance___lam__0___closed__1_value)}};
static const lean_object* l_Lean_MVarId_inferInstance___lam__0___closed__2 = (const lean_object*)&l_Lean_MVarId_inferInstance___lam__0___closed__2_value;
static const lean_ctor_object l_Lean_MVarId_inferInstance___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_MVarId_inferInstance___lam__0___closed__2_value)}};
static const lean_object* l_Lean_MVarId_inferInstance___lam__0___closed__3 = (const lean_object*)&l_Lean_MVarId_inferInstance___lam__0___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_inferInstance___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_inferInstance___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_inferInstance___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "infer_instance"};
static const lean_object* l_Lean_MVarId_inferInstance___closed__0 = (const lean_object*)&l_Lean_MVarId_inferInstance___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_inferInstance___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_inferInstance___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 181, 58, 140, 126, 222, 16, 71)}};
static const lean_object* l_Lean_MVarId_inferInstance___closed__1 = (const lean_object*)&l_Lean_MVarId_inferInstance___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_inferInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_inferInstance___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_closed_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_closed_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_noChange_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_noChange_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_modified_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_modified_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_MVarId_isSubsingleton___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Subsingleton"};
static const lean_object* l_Lean_MVarId_isSubsingleton___closed__0 = (const lean_object*)&l_Lean_MVarId_isSubsingleton___closed__0_value;
static const lean_ctor_object l_Lean_MVarId_isSubsingleton___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_MVarId_isSubsingleton___closed__0_value),LEAN_SCALAR_PTR_LITERAL(23, 130, 42, 228, 248, 162, 23, 186)}};
static const lean_object* l_Lean_MVarId_isSubsingleton___closed__1 = (const lean_object*)&l_Lean_MVarId_isSubsingleton___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isSubsingleton(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isSubsingleton___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "skipAssignedInstances"};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(99, 76, 33, 121, 85, 143, 17, 224)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(166, 172, 231, 36, 182, 217, 37, 75)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 113, .m_capacity = 113, .m_length = 112, .m_data = "in the `rw` and `simp` tactics, if an instance implicit argument is assigned, do not try to synthesize instance."};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(6, 82, 89, 96, 183, 68, 254, 125)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value),LEAN_SCALAR_PTR_LITERAL(199, 5, 107, 131, 111, 226, 218, 126)}};
static const lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_tactic_skipAssignedInstances;
LEAN_EXPORT struct lean_results_1 l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__spec__0(lean_object* v_name_1_, lean_object* v_decl_2_, lean_object* v_ref_3_){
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
LEAN_EXPORT lean_object* l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__spec__0___boxed(lean_object* v_name_16_, lean_object* v_decl_17_, lean_object* v_ref_18_, lean_object* v_a_19_){
_start:
{
lean_object* v_res_20_; 
{
struct lean_results_1 _res = l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__spec__0(v_name_16_, v_decl_17_, v_ref_18_);
v_res_20_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_20_, 0, _res.v0);
}
lean_dec_ref(v_decl_17_);
return v_res_20_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_40_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4_));
v___x_41_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4_));
v___x_42_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__spec__0(v___x_40_, v___x_41_, v___x_42_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4____boxed(lean_object* v_a_45_){
_start:
{
lean_object* v_res_46_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4_();
v_res_46_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_46_, 0, _res.v0);
}
return v_res_46_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getTag(lean_object* v_mvarId_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
lean_object* v___y_53_; uint8_t v___y_54_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_47_, v_a_48_, v_a_49_, v_a_50_, v_a_51_);
v___y_53_ = _res.v0;
v___y_54_ = _res.v1;
}
if (v___y_54_ == 0)
{
lean_object* v_userName_55_; uint8_t v_tag_56_; 
v_userName_55_ = lean_ctor_get(v___y_53_, 0);
lean_inc(v_userName_55_);
lean_dec(v___y_53_);
v_tag_56_ = 0;
struct lean_results_1 _res = {v_userName_55_, v_tag_56_};
return _res;
}
else
{
uint8_t v_tag_57_; 
v_tag_57_ = 1;
struct lean_results_1 _res = {v___y_53_, v_tag_57_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_getTag___boxed(lean_object* v_mvarId_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
lean_object* v_res_64_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_);
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
lean_dec(v_a_62_);
lean_dec_ref(v_a_61_);
lean_dec(v_a_60_);
lean_dec_ref(v_a_59_);
return v_res_64_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_setTag___redArg(lean_object* v_mvarId_65_, lean_object* v_tag_66_, lean_object* v_a_67_){
_start:
{
lean_object* v___x_69_; lean_object* v_mctx_70_; lean_object* v_cache_71_; lean_object* v_zetaDeltaFVarIds_72_; lean_object* v_postponed_73_; lean_object* v_diag_74_; lean_object* v___x_76_; uint8_t v_isShared_77_; uint8_t v_isSharedCheck_85_; 
v___x_69_ = lean_st_ref_take(v_a_67_);
v_mctx_70_ = lean_ctor_get(v___x_69_, 0);
v_cache_71_ = lean_ctor_get(v___x_69_, 1);
v_zetaDeltaFVarIds_72_ = lean_ctor_get(v___x_69_, 2);
v_postponed_73_ = lean_ctor_get(v___x_69_, 3);
v_diag_74_ = lean_ctor_get(v___x_69_, 4);
v_isSharedCheck_85_ = !lean_is_exclusive(v___x_69_);
if (v_isSharedCheck_85_ == 0)
{
v___x_76_ = v___x_69_;
v_isShared_77_ = v_isSharedCheck_85_;
goto v_resetjp_75_;
}
else
{
lean_inc(v_diag_74_);
lean_inc(v_postponed_73_);
lean_inc(v_zetaDeltaFVarIds_72_);
lean_inc(v_cache_71_);
lean_inc(v_mctx_70_);
lean_dec(v___x_69_);
v___x_76_ = lean_box(0);
v_isShared_77_ = v_isSharedCheck_85_;
goto v_resetjp_75_;
}
v_resetjp_75_:
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_81_; 
v___x_78_ = lean_box(0);
v___x_79_ = l_Lean_MetavarContext_setMVarUserName(v_mctx_70_, v_mvarId_65_, v_tag_66_);
if (v_isShared_77_ == 0)
{
lean_ctor_set(v___x_76_, 0, v___x_79_);
v___x_81_ = v___x_76_;
goto v_reusejp_80_;
}
else
{
lean_object* v_reuseFailAlloc_84_; 
v_reuseFailAlloc_84_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_84_, 0, v___x_79_);
lean_ctor_set(v_reuseFailAlloc_84_, 1, v_cache_71_);
lean_ctor_set(v_reuseFailAlloc_84_, 2, v_zetaDeltaFVarIds_72_);
lean_ctor_set(v_reuseFailAlloc_84_, 3, v_postponed_73_);
lean_ctor_set(v_reuseFailAlloc_84_, 4, v_diag_74_);
v___x_81_ = v_reuseFailAlloc_84_;
goto v_reusejp_80_;
}
v_reusejp_80_:
{
lean_object* v___x_82_; uint8_t v_tag_83_; 
v___x_82_ = lean_st_ref_put(v_a_67_, v___x_81_);
v_tag_83_ = 0;
struct lean_results_1 _res = {v___x_78_, v_tag_83_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_setTag___redArg___boxed(lean_object* v_mvarId_86_, lean_object* v_tag_87_, lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l_Lean_MVarId_setTag___redArg(v_mvarId_86_, v_tag_87_, v_a_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v_a_88_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_setTag(lean_object* v_mvarId_91_, lean_object* v_tag_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_){
_start:
{
return l_Lean_MVarId_setTag___redArg(v_mvarId_91_, v_tag_92_, v_a_94_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_setTag___boxed(lean_object* v_mvarId_100_, lean_object* v_tag_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_){
_start:
{
lean_object* v_res_107_; 
{
struct lean_results_1 _res = l_Lean_MVarId_setTag(v_mvarId_100_, v_tag_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_);
v_res_107_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_107_, 0, _res.v0);
}
lean_dec(v_a_105_);
lean_dec_ref(v_a_104_);
lean_dec(v_a_103_);
lean_dec_ref(v_a_102_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_appendTag___lam__0(lean_object* v_suffix_108_, lean_object* v_x_109_){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = l_Lean_Name_eraseMacroScopes(v_suffix_108_);
v___x_111_ = l_Lean_Name_append(v_x_109_, v___x_110_);
return v___x_111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_appendTag___lam__0___boxed(lean_object* v_suffix_112_, lean_object* v_x_113_){
_start:
{
lean_object* v_res_114_; 
v_res_114_ = l_Lean_Meta_appendTag___lam__0(v_suffix_112_, v_x_113_);
lean_dec(v_suffix_112_);
return v_res_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_appendTag(lean_object* v_tag_115_, lean_object* v_suffix_116_){
_start:
{
uint8_t v___x_117_; 
v___x_117_ = l_Lean_Name_hasMacroScopes(v_tag_115_);
if (v___x_117_ == 0)
{
lean_object* v___x_118_; 
v___x_118_ = l_Lean_Meta_appendTag___lam__0(v_suffix_116_, v_tag_115_);
return v___x_118_;
}
else
{
lean_object* v_view_119_; lean_object* v_name_120_; lean_object* v_imported_121_; lean_object* v_ctx_122_; lean_object* v_scopes_123_; lean_object* v___x_125_; uint8_t v_isShared_126_; uint8_t v_isSharedCheck_132_; 
v_view_119_ = l_Lean_extractMacroScopes(v_tag_115_);
v_name_120_ = lean_ctor_get(v_view_119_, 0);
v_imported_121_ = lean_ctor_get(v_view_119_, 1);
v_ctx_122_ = lean_ctor_get(v_view_119_, 2);
v_scopes_123_ = lean_ctor_get(v_view_119_, 3);
v_isSharedCheck_132_ = !lean_is_exclusive(v_view_119_);
if (v_isSharedCheck_132_ == 0)
{
v___x_125_ = v_view_119_;
v_isShared_126_ = v_isSharedCheck_132_;
goto v_resetjp_124_;
}
else
{
lean_inc(v_scopes_123_);
lean_inc(v_ctx_122_);
lean_inc(v_imported_121_);
lean_inc(v_name_120_);
lean_dec(v_view_119_);
v___x_125_ = lean_box(0);
v_isShared_126_ = v_isSharedCheck_132_;
goto v_resetjp_124_;
}
v_resetjp_124_:
{
lean_object* v___x_127_; lean_object* v___x_129_; 
v___x_127_ = l_Lean_Meta_appendTag___lam__0(v_suffix_116_, v_name_120_);
if (v_isShared_126_ == 0)
{
lean_ctor_set(v___x_125_, 0, v___x_127_);
v___x_129_ = v___x_125_;
goto v_reusejp_128_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v___x_127_);
lean_ctor_set(v_reuseFailAlloc_131_, 1, v_imported_121_);
lean_ctor_set(v_reuseFailAlloc_131_, 2, v_ctx_122_);
lean_ctor_set(v_reuseFailAlloc_131_, 3, v_scopes_123_);
v___x_129_ = v_reuseFailAlloc_131_;
goto v_reusejp_128_;
}
v_reusejp_128_:
{
lean_object* v___x_130_; 
v___x_130_ = l_Lean_MacroScopesView_review(v___x_129_);
return v___x_130_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_appendTag___boxed(lean_object* v_tag_133_, lean_object* v_suffix_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l_Lean_Meta_appendTag(v_tag_133_, v_suffix_134_);
lean_dec(v_suffix_134_);
return v_res_135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_appendTagSuffix(lean_object* v_mvarId_136_, lean_object* v_suffix_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_){
_start:
{
lean_object* v___y_143_; uint8_t v___y_144_; 
lean_inc(v_mvarId_136_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_136_, v_a_138_, v_a_139_, v_a_140_, v_a_141_);
v___y_143_ = _res.v0;
v___y_144_ = _res.v1;
}
if (v___y_144_ == 0)
{
lean_object* v___x_145_; 
v___x_145_ = l_Lean_Meta_appendTag(v___y_143_, v_suffix_137_);
return l_Lean_MVarId_setTag___redArg(v_mvarId_136_, v___x_145_, v_a_139_);
}
else
{
uint8_t v_tag_148_; 
lean_dec(v_mvarId_136_);
v_tag_148_ = 1;
struct lean_results_1 _res = {v___y_143_, v_tag_148_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_appendTagSuffix___boxed(lean_object* v_mvarId_149_, lean_object* v_suffix_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_){
_start:
{
lean_object* v_res_156_; 
{
struct lean_results_1 _res = l_Lean_Meta_appendTagSuffix(v_mvarId_149_, v_suffix_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_);
v_res_156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_156_, 0, _res.v0);
}
lean_dec(v_a_154_);
lean_dec_ref(v_a_153_);
lean_dec(v_a_152_);
lean_dec_ref(v_a_151_);
lean_dec(v_suffix_150_);
return v_res_156_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object* v_type_157_, lean_object* v_tag_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_){
_start:
{
lean_object* v___x_164_; uint8_t v___x_165_; 
v___x_164_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_164_, 0, v_type_157_);
v___x_165_ = 2;
return l_Lean_Meta_mkFreshExprMVar(v___x_164_, v___x_165_, v_tag_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar___boxed(lean_object* v_type_168_, lean_object* v_tag_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_){
_start:
{
lean_object* v_res_175_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v_type_168_, v_tag_169_, v_a_170_, v_a_171_, v_a_172_, v_a_173_);
v_res_175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_175_, 0, _res.v0);
}
lean_dec(v_a_173_);
lean_dec_ref(v_a_172_);
lean_dec(v_a_171_);
lean_dec_ref(v_a_170_);
return v_res_175_;
}
}
static lean_object* _init_l_Lean_Meta_mkTacticExMsg___closed__1(void){
_start:
{
lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_177_ = ((lean_object*)(l_Lean_Meta_mkTacticExMsg___closed__0));
v___x_178_ = l_Lean_stringToMessageData(v___x_177_);
return v___x_178_;
}
}
static lean_object* _init_l_Lean_Meta_mkTacticExMsg___closed__3(void){
_start:
{
lean_object* v___x_180_; lean_object* v___x_181_; 
v___x_180_ = ((lean_object*)(l_Lean_Meta_mkTacticExMsg___closed__2));
v___x_181_ = l_Lean_stringToMessageData(v___x_180_);
return v___x_181_;
}
}
static lean_object* _init_l_Lean_Meta_mkTacticExMsg___closed__5(void){
_start:
{
lean_object* v___x_183_; lean_object* v___x_184_; 
v___x_183_ = ((lean_object*)(l_Lean_Meta_mkTacticExMsg___closed__4));
v___x_184_ = l_Lean_stringToMessageData(v___x_183_);
return v___x_184_;
}
}
static lean_object* _init_l_Lean_Meta_mkTacticExMsg___closed__7(void){
_start:
{
lean_object* v___x_186_; lean_object* v___x_187_; 
v___x_186_ = ((lean_object*)(l_Lean_Meta_mkTacticExMsg___closed__6));
v___x_187_ = l_Lean_stringToMessageData(v___x_186_);
return v___x_187_;
}
}
static lean_object* _init_l_Lean_Meta_mkTacticExMsg___closed__9(void){
_start:
{
lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_189_ = ((lean_object*)(l_Lean_Meta_mkTacticExMsg___closed__8));
v___x_190_ = l_Lean_stringToMessageData(v___x_189_);
return v___x_190_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkTacticExMsg(lean_object* v_tacticName_195_, lean_object* v_mvarId_x3f_196_, lean_object* v_msg_x3f_197_){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___y_204_; 
v___x_198_ = lean_obj_once(&l_Lean_Meta_mkTacticExMsg___closed__1, &l_Lean_Meta_mkTacticExMsg___closed__1_once, _init_l_Lean_Meta_mkTacticExMsg___closed__1);
v___x_199_ = l_Lean_MessageData_ofName(v_tacticName_195_);
v___x_200_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_200_, 0, v___x_198_);
lean_ctor_set(v___x_200_, 1, v___x_199_);
v___x_201_ = lean_obj_once(&l_Lean_Meta_mkTacticExMsg___closed__3, &l_Lean_Meta_mkTacticExMsg___closed__3_once, _init_l_Lean_Meta_mkTacticExMsg___closed__3);
v___x_202_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_202_, 0, v___x_200_);
lean_ctor_set(v___x_202_, 1, v___x_201_);
if (lean_obj_tag(v_msg_x3f_197_) == 1)
{
lean_object* v_val_219_; lean_object* v___x_220_; lean_object* v___x_221_; 
v_val_219_ = lean_ctor_get(v_msg_x3f_197_, 0);
v___x_220_ = lean_obj_once(&l_Lean_Meta_mkTacticExMsg___closed__9, &l_Lean_Meta_mkTacticExMsg___closed__9_once, _init_l_Lean_Meta_mkTacticExMsg___closed__9);
lean_inc(v_val_219_);
v___x_221_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_221_, 0, v___x_220_);
lean_ctor_set(v___x_221_, 1, v_val_219_);
v___y_204_ = v___x_221_;
goto v___jp_203_;
}
else
{
lean_object* v___x_222_; 
v___x_222_ = ((lean_object*)(l_Lean_Meta_mkTacticExMsg___closed__11));
v___y_204_ = v___x_222_;
goto v___jp_203_;
}
v___jp_203_:
{
lean_object* v___x_205_; 
v___x_205_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_205_, 0, v___x_202_);
lean_ctor_set(v___x_205_, 1, v___y_204_);
if (lean_obj_tag(v_mvarId_x3f_196_) == 1)
{
lean_object* v_val_206_; lean_object* v___x_208_; uint8_t v_isShared_209_; uint8_t v_isSharedCheck_216_; 
v_val_206_ = lean_ctor_get(v_mvarId_x3f_196_, 0);
v_isSharedCheck_216_ = !lean_is_exclusive(v_mvarId_x3f_196_);
if (v_isSharedCheck_216_ == 0)
{
v___x_208_ = v_mvarId_x3f_196_;
v_isShared_209_ = v_isSharedCheck_216_;
goto v_resetjp_207_;
}
else
{
lean_inc(v_val_206_);
lean_dec(v_mvarId_x3f_196_);
v___x_208_ = lean_box(0);
v_isShared_209_ = v_isSharedCheck_216_;
goto v_resetjp_207_;
}
v_resetjp_207_:
{
lean_object* v___x_210_; lean_object* v___x_212_; 
v___x_210_ = lean_obj_once(&l_Lean_Meta_mkTacticExMsg___closed__5, &l_Lean_Meta_mkTacticExMsg___closed__5_once, _init_l_Lean_Meta_mkTacticExMsg___closed__5);
if (v_isShared_209_ == 0)
{
lean_ctor_set_tag(v___x_208_, 2);
v___x_212_ = v___x_208_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v_val_206_);
v___x_212_ = v_reuseFailAlloc_215_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
lean_object* v___x_213_; lean_object* v___x_214_; 
v___x_213_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_213_, 0, v___x_210_);
lean_ctor_set(v___x_213_, 1, v___x_212_);
v___x_214_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_214_, 0, v___x_205_);
lean_ctor_set(v___x_214_, 1, v___x_213_);
return v___x_214_;
}
}
}
else
{
lean_object* v___x_217_; lean_object* v___x_218_; 
lean_dec(v_mvarId_x3f_196_);
v___x_217_ = lean_obj_once(&l_Lean_Meta_mkTacticExMsg___closed__7, &l_Lean_Meta_mkTacticExMsg___closed__7_once, _init_l_Lean_Meta_mkTacticExMsg___closed__7);
v___x_218_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_218_, 0, v___x_205_);
lean_ctor_set(v___x_218_, 1, v___x_217_);
return v___x_218_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkTacticExMsg___boxed(lean_object* v_tacticName_223_, lean_object* v_mvarId_x3f_224_, lean_object* v_msg_x3f_225_){
_start:
{
lean_object* v_res_226_; 
v_res_226_ = l_Lean_Meta_mkTacticExMsg(v_tacticName_223_, v_mvarId_x3f_224_, v_msg_x3f_225_);
lean_dec(v_msg_x3f_225_);
return v_res_226_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0_spec__0(lean_object* v_msgData_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_){
_start:
{
lean_object* v___x_233_; lean_object* v_env_234_; uint8_t v___x_235_; lean_object* v_env_236_; lean_object* v___x_237_; lean_object* v_toCold_238_; lean_object* v_mctx_239_; lean_object* v_lctx_240_; lean_object* v_options_241_; lean_object* v___x_242_; lean_object* v___x_243_; uint8_t v_tag_244_; 
v___x_233_ = lean_st_ref_get(v___y_231_);
v_env_234_ = lean_ctor_get(v___x_233_, 0);
lean_inc_ref(v_env_234_);
lean_dec(v___x_233_);
v___x_235_ = 0;
v_env_236_ = l_Lean_Environment_setRecordingDeps(v_env_234_, v___x_235_);
v___x_237_ = lean_st_ref_get(v___y_229_);
v_toCold_238_ = lean_ctor_get(v___y_230_, 0);
v_mctx_239_ = lean_ctor_get(v___x_237_, 0);
lean_inc_ref(v_mctx_239_);
lean_dec(v___x_237_);
v_lctx_240_ = lean_ctor_get(v___y_228_, 2);
v_options_241_ = lean_ctor_get(v_toCold_238_, 2);
lean_inc_ref(v_options_241_);
lean_inc_ref(v_lctx_240_);
v___x_242_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_242_, 0, v_env_236_);
lean_ctor_set(v___x_242_, 1, v_mctx_239_);
lean_ctor_set(v___x_242_, 2, v_lctx_240_);
lean_ctor_set(v___x_242_, 3, v_options_241_);
v___x_243_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_243_, 0, v___x_242_);
lean_ctor_set(v___x_243_, 1, v_msgData_227_);
v_tag_244_ = 0;
struct lean_results_1 _res = {v___x_243_, v_tag_244_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0_spec__0___boxed(lean_object* v_msgData_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_){
_start:
{
lean_object* v_res_251_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0_spec__0(v_msgData_245_, v___y_246_, v___y_247_, v___y_248_, v___y_249_);
v_res_251_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_251_, 0, _res.v0);
}
lean_dec(v___y_249_);
lean_dec_ref(v___y_248_);
lean_dec(v___y_247_);
lean_dec_ref(v___y_246_);
return v_res_251_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0___redArg(lean_object* v_msg_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_){
_start:
{
lean_object* v_ref_258_; lean_object* v___y_259_; uint8_t v___y_260_; lean_object* v___x_261_; uint8_t v_tag_262_; 
v_ref_258_ = lean_ctor_get(v___y_255_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0_spec__0(v_msg_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v___y_259_ = _res.v0;
v___y_260_ = _res.v1;
}
lean_inc(v_ref_258_);
v___x_261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_261_, 0, v_ref_258_);
lean_ctor_set(v___x_261_, 1, v___y_259_);
v_tag_262_ = 1;
struct lean_results_1 _res = {v___x_261_, v_tag_262_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0___redArg___boxed(lean_object* v_msg_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_){
_start:
{
lean_object* v_res_269_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0___redArg(v_msg_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_);
v_res_269_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_269_, 0, _res.v0);
}
lean_dec(v___y_267_);
lean_dec_ref(v___y_266_);
lean_dec(v___y_265_);
lean_dec_ref(v___y_264_);
return v_res_269_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object* v_tacticName_270_, lean_object* v_mvarId_x3f_271_, lean_object* v_msg_x3f_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_){
_start:
{
lean_object* v___x_278_; 
v___x_278_ = l_Lean_Meta_mkTacticExMsg(v_tacticName_270_, v_mvarId_x3f_271_, v_msg_x3f_272_);
return l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0___redArg(v___x_278_, v_a_273_, v_a_274_, v_a_275_, v_a_276_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwTacticEx___redArg___boxed(lean_object* v_tacticName_281_, lean_object* v_mvarId_x3f_282_, lean_object* v_msg_x3f_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_){
_start:
{
lean_object* v_res_289_; 
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx___redArg(v_tacticName_281_, v_mvarId_x3f_282_, v_msg_x3f_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_);
v_res_289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_289_, 0, _res.v0);
}
lean_dec(v_a_287_);
lean_dec_ref(v_a_286_);
lean_dec(v_a_285_);
lean_dec_ref(v_a_284_);
lean_dec(v_msg_x3f_283_);
return v_res_289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_throwTacticEx(lean_object* v_00_u03b1_290_, lean_object* v_tacticName_291_, lean_object* v_mvarId_x3f_292_, lean_object* v_msg_x3f_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_){
_start:
{
return l_Lean_Meta_throwTacticEx___redArg(v_tacticName_291_, v_mvarId_x3f_292_, v_msg_x3f_293_, v_a_294_, v_a_295_, v_a_296_, v_a_297_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwTacticEx___boxed(lean_object* v_00_u03b1_301_, lean_object* v_tacticName_302_, lean_object* v_mvarId_x3f_303_, lean_object* v_msg_x3f_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_){
_start:
{
lean_object* v_res_310_; 
{
struct lean_results_1 _res = l_Lean_Meta_throwTacticEx(v_00_u03b1_301_, v_tacticName_302_, v_mvarId_x3f_303_, v_msg_x3f_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_);
v_res_310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_310_, 0, _res.v0);
}
lean_dec(v_a_308_);
lean_dec_ref(v_a_307_);
lean_dec(v_a_306_);
lean_dec_ref(v_a_305_);
lean_dec(v_msg_x3f_304_);
return v_res_310_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0(lean_object* v_00_u03b1_311_, lean_object* v_msg_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0___redArg(v_msg_312_, v___y_313_, v___y_314_, v___y_315_, v___y_316_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0___boxed(lean_object* v_00_u03b1_320_, lean_object* v_msg_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_, lean_object* v___y_325_, lean_object* v___y_326_){
_start:
{
lean_object* v_res_327_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0(v_00_u03b1_320_, v_msg_321_, v___y_322_, v___y_323_, v___y_324_, v___y_325_);
v_res_327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_327_, 0, _res.v0);
}
lean_dec(v___y_325_);
lean_dec_ref(v___y_324_);
lean_dec(v___y_323_);
lean_dec_ref(v___y_322_);
return v_res_327_;
}
}
static lean_object* _init_l_Lean_Meta_throwNestedTacticEx___redArg___closed__1(void){
_start:
{
lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_329_ = ((lean_object*)(l_Lean_Meta_throwNestedTacticEx___redArg___closed__0));
v___x_330_ = l_Lean_stringToMessageData(v___x_329_);
return v___x_330_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_throwNestedTacticEx___redArg(lean_object* v_tacticName_334_, lean_object* v_ex_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_){
_start:
{
lean_object* v_nestedMsg_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v_msg_347_; lean_object* v_kind_348_; uint8_t v___x_349_; 
v_nestedMsg_341_ = l_Lean_Exception_toMessageData(v_ex_335_);
v___x_342_ = lean_obj_once(&l_Lean_Meta_mkTacticExMsg___closed__1, &l_Lean_Meta_mkTacticExMsg___closed__1_once, _init_l_Lean_Meta_mkTacticExMsg___closed__1);
v___x_343_ = l_Lean_MessageData_ofName(v_tacticName_334_);
v___x_344_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_344_, 0, v___x_342_);
lean_ctor_set(v___x_344_, 1, v___x_343_);
v___x_345_ = lean_obj_once(&l_Lean_Meta_throwNestedTacticEx___redArg___closed__1, &l_Lean_Meta_throwNestedTacticEx___redArg___closed__1_once, _init_l_Lean_Meta_throwNestedTacticEx___redArg___closed__1);
v___x_346_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_346_, 0, v___x_344_);
lean_ctor_set(v___x_346_, 1, v___x_345_);
lean_inc_ref(v_nestedMsg_341_);
v_msg_347_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msg_347_, 0, v___x_346_);
lean_ctor_set(v_msg_347_, 1, v_nestedMsg_341_);
v_kind_348_ = l_Lean_MessageData_kind(v_nestedMsg_341_);
lean_dec_ref(v_nestedMsg_341_);
v___x_349_ = l_Lean_Name_isAnonymous(v_kind_348_);
if (v___x_349_ == 0)
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_350_ = ((lean_object*)(l_Lean_Meta_throwNestedTacticEx___redArg___closed__3));
v___x_351_ = l_Lean_Name_append(v___x_350_, v_kind_348_);
v___x_352_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_352_, 0, v___x_351_);
lean_ctor_set(v___x_352_, 1, v_msg_347_);
return l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0___redArg(v___x_352_, v_a_336_, v_a_337_, v_a_338_, v_a_339_);
}
else
{
lean_dec(v_kind_348_);
return l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0___redArg(v_msg_347_, v_a_336_, v_a_337_, v_a_338_, v_a_339_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwNestedTacticEx___redArg___boxed(lean_object* v_tacticName_357_, lean_object* v_ex_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_){
_start:
{
lean_object* v_res_364_; 
{
struct lean_results_1 _res = l_Lean_Meta_throwNestedTacticEx___redArg(v_tacticName_357_, v_ex_358_, v_a_359_, v_a_360_, v_a_361_, v_a_362_);
v_res_364_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_364_, 0, _res.v0);
}
lean_dec(v_a_362_);
lean_dec_ref(v_a_361_);
lean_dec(v_a_360_);
lean_dec_ref(v_a_359_);
lean_dec_ref(v_ex_358_);
return v_res_364_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_throwNestedTacticEx(lean_object* v_00_u03b1_365_, lean_object* v_tacticName_366_, lean_object* v_ex_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_){
_start:
{
return l_Lean_Meta_throwNestedTacticEx___redArg(v_tacticName_366_, v_ex_367_, v_a_368_, v_a_369_, v_a_370_, v_a_371_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_throwNestedTacticEx___boxed(lean_object* v_00_u03b1_375_, lean_object* v_tacticName_376_, lean_object* v_ex_377_, lean_object* v_a_378_, lean_object* v_a_379_, lean_object* v_a_380_, lean_object* v_a_381_, lean_object* v_a_382_){
_start:
{
lean_object* v_res_383_; 
{
struct lean_results_1 _res = l_Lean_Meta_throwNestedTacticEx(v_00_u03b1_375_, v_tacticName_376_, v_ex_377_, v_a_378_, v_a_379_, v_a_380_, v_a_381_);
v_res_383_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_383_, 0, _res.v0);
}
lean_dec(v_a_381_);
lean_dec_ref(v_a_380_);
lean_dec(v_a_379_);
lean_dec_ref(v_a_378_);
lean_dec_ref(v_ex_377_);
return v_res_383_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_keys_384_, lean_object* v_k_385_, uint8_t v_miss_386_, size_t v_i_387_){
_start:
{
size_t v___x_388_; uint8_t v___x_389_; 
v___x_388_ = lean_array_size(v_keys_384_);
v___x_389_ = lean_usize_dec_lt(v_i_387_, v___x_388_);
if (v___x_389_ == 0)
{
return v_miss_386_;
}
else
{
lean_object* v_key_390_; uint8_t v___x_391_; 
v_key_390_ = lean_array_uget_borrowed(v_keys_384_, v_i_387_);
v___x_391_ = l_Lean_instBEqMVarId_beq(v_k_385_, v_key_390_);
if (v___x_391_ == 0)
{
size_t v___x_392_; size_t v___x_393_; 
v___x_392_ = ((size_t)1ULL);
v___x_393_ = lean_usize_add(v_i_387_, v___x_392_);
v_i_387_ = v___x_393_;
goto _start;
}
else
{
return v___x_391_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_keys_395_, lean_object* v_k_396_, lean_object* v_miss_397_, lean_object* v_i_398_){
_start:
{
uint8_t v_miss_boxed_399_; size_t v_i_boxed_400_; uint8_t v_res_401_; lean_object* v_r_402_; 
v_miss_boxed_399_ = lean_unbox(v_miss_397_);
v_i_boxed_400_ = lean_unbox_usize(v_i_398_);
lean_dec(v_i_398_);
v_res_401_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_395_, v_k_396_, v_miss_boxed_399_, v_i_boxed_400_);
lean_dec(v_k_396_);
lean_dec_ref(v_keys_395_);
v_r_402_ = lean_box(v_res_401_);
return v_r_402_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1___redArg(lean_object* v_x_403_, size_t v_x_404_, lean_object* v_x_405_){
_start:
{
if (lean_ptr_tag(v_x_403_) == 0)
{
lean_object* v_es_406_; lean_object* v___x_407_; size_t v___x_408_; size_t v___x_409_; lean_object* v_j_410_; lean_object* v___x_411_; 
v_es_406_ = lean_ctor_get(v_x_403_, 0);
v___x_407_ = lean_box(2);
v___x_408_ = ((size_t)31ULL);
v___x_409_ = lean_usize_land(v_x_404_, v___x_408_);
v_j_410_ = lean_usize_to_nat(v___x_409_);
v___x_411_ = lean_array_get_borrowed(v___x_407_, v_es_406_, v_j_410_);
lean_dec(v_j_410_);
switch(lean_obj_tag(v___x_411_))
{
case 0:
{
lean_object* v_key_412_; uint8_t v___x_413_; 
v_key_412_ = lean_ctor_get(v___x_411_, 0);
v___x_413_ = l_Lean_instBEqMVarId_beq(v_x_405_, v_key_412_);
return v___x_413_;
}
case 1:
{
lean_object* v_node_414_; size_t v___x_415_; size_t v___x_416_; 
v_node_414_ = lean_ctor_get(v___x_411_, 0);
v___x_415_ = ((size_t)5ULL);
v___x_416_ = lean_usize_shift_right(v_x_404_, v___x_415_);
v_x_403_ = v_node_414_;
v_x_404_ = v___x_416_;
goto _start;
}
case 2:
{
uint8_t v___x_418_; 
v___x_418_ = 0;
return v___x_418_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_419_; uint8_t v___x_420_; size_t v_i_421_; uint8_t v___x_422_; 
v_ks_419_ = lean_ctor_get(v_x_403_, 0);
v___x_420_ = 0;
v_i_421_ = ((size_t)0ULL);
v___x_422_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1_spec__2___redArg(v_ks_419_, v_x_405_, v___x_420_, v_i_421_);
return v___x_422_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_423_, lean_object* v_x_424_, lean_object* v_x_425_){
_start:
{
size_t v_x_427__boxed_426_; uint8_t v_res_427_; lean_object* v_r_428_; 
v_x_427__boxed_426_ = lean_unbox_usize(v_x_424_);
lean_dec(v_x_424_);
v_res_427_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1___redArg(v_x_423_, v_x_427__boxed_426_, v_x_425_);
lean_dec(v_x_425_);
lean_dec_ref(v_x_423_);
v_r_428_ = lean_box(v_res_427_);
return v_r_428_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0___redArg(lean_object* v_x_429_, lean_object* v_x_430_){
_start:
{
uint64_t v___x_431_; size_t v___x_432_; uint8_t v___x_433_; 
v___x_431_ = l_Lean_instHashableMVarId_hash(v_x_430_);
v___x_432_ = lean_uint64_to_usize(v___x_431_);
v___x_433_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1___redArg(v_x_429_, v___x_432_, v_x_430_);
return v___x_433_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0___redArg___boxed(lean_object* v_x_434_, lean_object* v_x_435_){
_start:
{
uint8_t v_res_436_; lean_object* v_r_437_; 
v_res_436_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0___redArg(v_x_434_, v_x_435_);
lean_dec(v_x_435_);
lean_dec_ref(v_x_434_);
v_r_437_ = lean_box(v_res_436_);
return v_r_437_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0___redArg(lean_object* v_mvarId_438_, lean_object* v___y_439_){
_start:
{
lean_object* v___x_441_; lean_object* v_mctx_442_; lean_object* v_eAssignment_443_; uint8_t v___x_444_; uint8_t v_tag_445_; lean_object* v___x_446_; 
v___x_441_ = lean_st_ref_get(v___y_439_);
v_mctx_442_ = lean_ctor_get(v___x_441_, 0);
lean_inc_ref(v_mctx_442_);
lean_dec(v___x_441_);
v_eAssignment_443_ = lean_ctor_get(v_mctx_442_, 8);
lean_inc_ref(v_eAssignment_443_);
lean_dec_ref(v_mctx_442_);
v___x_444_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0___redArg(v_eAssignment_443_, v_mvarId_438_);
lean_dec_ref(v_eAssignment_443_);
v_tag_445_ = 0;
v___x_446_ = lean_box(v___x_444_);
struct lean_results_1 _res = {v___x_446_, v_tag_445_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0___redArg___boxed(lean_object* v_mvarId_447_, lean_object* v___y_448_, lean_object* v___y_449_){
_start:
{
lean_object* v_res_450_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0___redArg(v_mvarId_447_, v___y_448_);
v_res_450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_450_, 0, _res.v0);
}
lean_dec(v___y_448_);
lean_dec(v_mvarId_447_);
return v_res_450_;
}
}
static lean_object* _init_l_Lean_MVarId_checkNotAssigned___closed__1(void){
_start:
{
lean_object* v___x_452_; lean_object* v___x_453_; 
v___x_452_ = ((lean_object*)(l_Lean_MVarId_checkNotAssigned___closed__0));
v___x_453_ = l_Lean_stringToMessageData(v___x_452_);
return v___x_453_;
}
}
static lean_object* _init_l_Lean_MVarId_checkNotAssigned___closed__5(void){
_start:
{
lean_object* v___x_459_; lean_object* v___x_460_; 
v___x_459_ = ((lean_object*)(l_Lean_MVarId_checkNotAssigned___closed__4));
v___x_460_ = l_Lean_MessageData_note(v___x_459_);
return v___x_460_;
}
}
static lean_object* _init_l_Lean_MVarId_checkNotAssigned___closed__6(void){
_start:
{
lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; 
v___x_461_ = lean_obj_once(&l_Lean_MVarId_checkNotAssigned___closed__5, &l_Lean_MVarId_checkNotAssigned___closed__5_once, _init_l_Lean_MVarId_checkNotAssigned___closed__5);
v___x_462_ = lean_obj_once(&l_Lean_MVarId_checkNotAssigned___closed__1, &l_Lean_MVarId_checkNotAssigned___closed__1_once, _init_l_Lean_MVarId_checkNotAssigned___closed__1);
v___x_463_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_463_, 0, v___x_462_);
lean_ctor_set(v___x_463_, 1, v___x_461_);
return v___x_463_;
}
}
static lean_object* _init_l_Lean_MVarId_checkNotAssigned___closed__7(void){
_start:
{
lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_464_ = lean_obj_once(&l_Lean_MVarId_checkNotAssigned___closed__6, &l_Lean_MVarId_checkNotAssigned___closed__6_once, _init_l_Lean_MVarId_checkNotAssigned___closed__6);
v___x_465_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_465_, 0, v___x_464_);
return v___x_465_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object* v_mvarId_466_, lean_object* v_tacticName_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_){
_start:
{
lean_object* v___y_473_; uint8_t v___y_474_; uint8_t v___x_475_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0___redArg(v_mvarId_466_, v_a_469_);
v___y_473_ = _res.v0;
v___y_474_ = _res.v1;
}
v___x_475_ = lean_unbox(v___y_473_);
lean_dec(v___y_473_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; uint8_t v_tag_477_; 
lean_dec(v_tacticName_467_);
lean_dec(v_mvarId_466_);
v___x_476_ = lean_box(0);
v_tag_477_ = 0;
struct lean_results_1 _res = {v___x_476_, v_tag_477_};
return _res;
}
else
{
lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_478_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_478_, 0, v_mvarId_466_);
v___x_479_ = lean_obj_once(&l_Lean_MVarId_checkNotAssigned___closed__7, &l_Lean_MVarId_checkNotAssigned___closed__7_once, _init_l_Lean_MVarId_checkNotAssigned___closed__7);
return l_Lean_Meta_throwTacticEx___redArg(v_tacticName_467_, v___x_478_, v___x_479_, v_a_468_, v_a_469_, v_a_470_, v_a_471_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_checkNotAssigned___boxed(lean_object* v_mvarId_482_, lean_object* v_tacticName_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_){
_start:
{
lean_object* v_res_489_; 
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_482_, v_tacticName_483_, v_a_484_, v_a_485_, v_a_486_, v_a_487_);
v_res_489_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_489_, 0, _res.v0);
}
lean_dec(v_a_487_);
lean_dec_ref(v_a_486_);
lean_dec(v_a_485_);
lean_dec_ref(v_a_484_);
return v_res_489_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0(lean_object* v_mvarId_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0___redArg(v_mvarId_490_, v___y_492_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0___boxed(lean_object* v_mvarId_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_){
_start:
{
lean_object* v_res_504_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0(v_mvarId_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_);
v_res_504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_504_, 0, _res.v0);
}
lean_dec(v___y_502_);
lean_dec_ref(v___y_501_);
lean_dec(v___y_500_);
lean_dec_ref(v___y_499_);
lean_dec(v_mvarId_498_);
return v_res_504_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0(lean_object* v_00_u03b2_505_, lean_object* v_x_506_, lean_object* v_x_507_){
_start:
{
uint8_t v___x_508_; 
v___x_508_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0___redArg(v_x_506_, v_x_507_);
return v___x_508_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0___boxed(lean_object* v_00_u03b2_509_, lean_object* v_x_510_, lean_object* v_x_511_){
_start:
{
uint8_t v_res_512_; lean_object* v_r_513_; 
v_res_512_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0(v_00_u03b2_509_, v_x_510_, v_x_511_);
lean_dec(v_x_511_);
lean_dec_ref(v_x_510_);
v_r_513_ = lean_box(v_res_512_);
return v_r_513_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_514_, lean_object* v_x_515_, size_t v_x_516_, lean_object* v_x_517_){
_start:
{
uint8_t v___x_518_; 
v___x_518_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1___redArg(v_x_515_, v_x_516_, v_x_517_);
return v___x_518_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_519_, lean_object* v_x_520_, lean_object* v_x_521_, lean_object* v_x_522_){
_start:
{
size_t v_x_595__boxed_523_; uint8_t v_res_524_; lean_object* v_r_525_; 
v_x_595__boxed_523_ = lean_unbox_usize(v_x_521_);
lean_dec(v_x_521_);
v_res_524_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1(v_00_u03b2_519_, v_x_520_, v_x_595__boxed_523_, v_x_522_);
lean_dec(v_x_522_);
lean_dec_ref(v_x_520_);
v_r_525_ = lean_box(v_res_524_);
return v_r_525_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_526_, lean_object* v_keys_527_, lean_object* v_vals_528_, lean_object* v_heq_529_, lean_object* v_k_530_, uint8_t v_miss_531_, size_t v_i_532_){
_start:
{
uint8_t v___x_533_; 
v___x_533_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_527_, v_k_530_, v_miss_531_, v_i_532_);
return v___x_533_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_534_, lean_object* v_keys_535_, lean_object* v_vals_536_, lean_object* v_heq_537_, lean_object* v_k_538_, lean_object* v_miss_539_, lean_object* v_i_540_){
_start:
{
uint8_t v_miss_boxed_541_; size_t v_i_boxed_542_; uint8_t v_res_543_; lean_object* v_r_544_; 
v_miss_boxed_541_ = lean_unbox(v_miss_539_);
v_i_boxed_542_ = lean_unbox_usize(v_i_540_);
lean_dec(v_i_540_);
v_res_543_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_MVarId_checkNotAssigned_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_534_, v_keys_535_, v_vals_536_, v_heq_537_, v_k_538_, v_miss_boxed_541_, v_i_boxed_542_);
lean_dec(v_k_538_);
lean_dec_ref(v_vals_536_);
lean_dec_ref(v_keys_535_);
v_r_544_ = lean_box(v_res_543_);
return v_r_544_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getType(lean_object* v_mvarId_545_, lean_object* v_a_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_){
_start:
{
lean_object* v___y_551_; uint8_t v___y_552_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_545_, v_a_546_, v_a_547_, v_a_548_, v_a_549_);
v___y_551_ = _res.v0;
v___y_552_ = _res.v1;
}
if (v___y_552_ == 0)
{
lean_object* v_type_553_; uint8_t v_tag_554_; 
v_type_553_ = lean_ctor_get(v___y_551_, 2);
lean_inc_ref(v_type_553_);
lean_dec(v___y_551_);
v_tag_554_ = 0;
struct lean_results_1 _res = {v_type_553_, v_tag_554_};
return _res;
}
else
{
uint8_t v_tag_555_; 
v_tag_555_ = 1;
struct lean_results_1 _res = {v___y_551_, v_tag_555_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_getType___boxed(lean_object* v_mvarId_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_, lean_object* v_a_560_, lean_object* v_a_561_){
_start:
{
lean_object* v_res_562_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_556_, v_a_557_, v_a_558_, v_a_559_, v_a_560_);
v_res_562_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_562_, 0, _res.v0);
}
lean_dec(v_a_560_);
lean_dec_ref(v_a_559_);
lean_dec(v_a_558_);
lean_dec_ref(v_a_557_);
return v_res_562_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_getType_x27_spec__0___redArg(lean_object* v_e_563_, lean_object* v___y_564_){
_start:
{
uint8_t v___x_566_; 
v___x_566_ = l_Lean_Expr_hasMVar(v_e_563_);
if (v___x_566_ == 0)
{
uint8_t v_tag_567_; 
v_tag_567_ = 0;
struct lean_results_1 _res = {v_e_563_, v_tag_567_};
return _res;
}
else
{
lean_object* v___x_568_; lean_object* v_mctx_569_; lean_object* v___x_570_; lean_object* v_fst_571_; lean_object* v_snd_572_; lean_object* v___x_573_; lean_object* v_cache_574_; lean_object* v_zetaDeltaFVarIds_575_; lean_object* v_postponed_576_; lean_object* v_diag_577_; lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_586_; 
v___x_568_ = lean_st_ref_get(v___y_564_);
v_mctx_569_ = lean_ctor_get(v___x_568_, 0);
lean_inc_ref(v_mctx_569_);
lean_dec(v___x_568_);
v___x_570_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_563_, v_mctx_569_);
v_fst_571_ = lean_ctor_get(v___x_570_, 0);
lean_inc(v_fst_571_);
v_snd_572_ = lean_ctor_get(v___x_570_, 1);
lean_inc(v_snd_572_);
lean_dec_ref(v___x_570_);
v___x_573_ = lean_st_ref_take(v___y_564_);
v_cache_574_ = lean_ctor_get(v___x_573_, 1);
v_zetaDeltaFVarIds_575_ = lean_ctor_get(v___x_573_, 2);
v_postponed_576_ = lean_ctor_get(v___x_573_, 3);
v_diag_577_ = lean_ctor_get(v___x_573_, 4);
v_isSharedCheck_586_ = !lean_is_exclusive(v___x_573_);
if (v_isSharedCheck_586_ == 0)
{
lean_object* v_unused_587_; 
v_unused_587_ = lean_ctor_get(v___x_573_, 0);
lean_dec(v_unused_587_);
v___x_579_ = v___x_573_;
v_isShared_580_ = v_isSharedCheck_586_;
goto v_resetjp_578_;
}
else
{
lean_inc(v_diag_577_);
lean_inc(v_postponed_576_);
lean_inc(v_zetaDeltaFVarIds_575_);
lean_inc(v_cache_574_);
lean_dec(v___x_573_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_586_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
lean_object* v___x_582_; 
if (v_isShared_580_ == 0)
{
lean_ctor_set(v___x_579_, 0, v_snd_572_);
v___x_582_ = v___x_579_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_585_; 
v_reuseFailAlloc_585_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_585_, 0, v_snd_572_);
lean_ctor_set(v_reuseFailAlloc_585_, 1, v_cache_574_);
lean_ctor_set(v_reuseFailAlloc_585_, 2, v_zetaDeltaFVarIds_575_);
lean_ctor_set(v_reuseFailAlloc_585_, 3, v_postponed_576_);
lean_ctor_set(v_reuseFailAlloc_585_, 4, v_diag_577_);
v___x_582_ = v_reuseFailAlloc_585_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
lean_object* v___x_583_; uint8_t v_tag_584_; 
v___x_583_ = lean_st_ref_put(v___y_564_, v___x_582_);
v_tag_584_ = 0;
struct lean_results_1 _res = {v_fst_571_, v_tag_584_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_getType_x27_spec__0___redArg___boxed(lean_object* v_e_588_, lean_object* v___y_589_, lean_object* v___y_590_){
_start:
{
lean_object* v_res_591_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_getType_x27_spec__0___redArg(v_e_588_, v___y_589_);
v_res_591_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_591_, 0, _res.v0);
}
lean_dec(v___y_589_);
return v_res_591_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_MVarId_getType_x27_spec__0(lean_object* v_e_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_MVarId_getType_x27_spec__0___redArg(v_e_592_, v___y_594_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_MVarId_getType_x27_spec__0___boxed(lean_object* v_e_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_){
_start:
{
lean_object* v_res_606_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_getType_x27_spec__0(v_e_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_);
v_res_606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_606_, 0, _res.v0);
}
lean_dec(v___y_604_);
lean_dec_ref(v___y_603_);
lean_dec(v___y_602_);
lean_dec_ref(v___y_601_);
return v_res_606_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getType_x27(lean_object* v_mvarId_607_, lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_){
_start:
{
lean_object* v___y_613_; uint8_t v___y_614_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_607_, v_a_608_, v_a_609_, v_a_610_, v_a_611_);
v___y_613_ = _res.v0;
v___y_614_ = _res.v1;
}
if (v___y_614_ == 0)
{
lean_object* v___x_615_; 
v___x_615_ = lean_whnf(v___y_613_, v_a_608_, v_a_609_, v_a_610_, v_a_611_);
if (lean_ptr_tag(v___x_615_) == 0)
{
lean_object* v_a_616_; 
v_a_616_ = lean_ctor_get(v___x_615_, 0);
lean_inc(v_a_616_);
lean_dec_ref_known(v___x_615_, 1);
return l_Lean_instantiateMVars___at___00Lean_MVarId_getType_x27_spec__0___redArg(v_a_616_, v_a_609_);
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_615_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_615_);
lean_dec_ref(v___x_615_);
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_613_, v___y_614_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_getType_x27___boxed(lean_object* v_mvarId_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_){
_start:
{
lean_object* v_res_625_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType_x27(v_mvarId_619_, v_a_620_, v_a_621_, v_a_622_, v_a_623_);
v_res_625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_625_, 0, _res.v0);
}
lean_dec(v_a_623_);
lean_dec_ref(v_a_622_);
lean_dec(v_a_621_);
lean_dec_ref(v_a_620_);
return v_res_625_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_691_; uint8_t v___x_692_; lean_object* v___x_693_; 
v___x_691_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_));
v___x_692_ = 0;
v___x_693_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__25_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_691_, v___x_692_, v___x_693_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2____boxed(lean_object* v_a_696_){
_start:
{
lean_object* v_res_697_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2_();
v_res_697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_697_, 0, _res.v0);
}
return v_res_697_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_admit_spec__1___redArg(lean_object* v_mvarId_698_, lean_object* v_x_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_){
_start:
{
lean_object* v___y_705_; uint8_t v___y_706_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_698_, v_x_699_, v___y_700_, v___y_701_, v___y_702_, v___y_703_);
v___y_705_ = _res.v0;
v___y_706_ = _res.v1;
}
if (v___y_706_ == 0)
{
uint8_t v_tag_707_; 
v_tag_707_ = 0;
struct lean_results_1 _res = {v___y_705_, v_tag_707_};
return _res;
}
else
{
uint8_t v_tag_708_; 
v_tag_708_ = 1;
struct lean_results_1 _res = {v___y_705_, v_tag_708_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_admit_spec__1___redArg___boxed(lean_object* v_mvarId_709_, lean_object* v_x_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_){
_start:
{
lean_object* v_res_716_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_admit_spec__1___redArg(v_mvarId_709_, v_x_710_, v___y_711_, v___y_712_, v___y_713_, v___y_714_);
v_res_716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_716_, 0, _res.v0);
}
lean_dec(v___y_714_);
lean_dec_ref(v___y_713_);
lean_dec(v___y_712_);
lean_dec_ref(v___y_711_);
return v_res_716_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_MVarId_admit_spec__1(lean_object* v_00_u03b1_717_, lean_object* v_mvarId_718_, lean_object* v_x_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_MVarId_admit_spec__1___redArg(v_mvarId_718_, v_x_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_MVarId_admit_spec__1___boxed(lean_object* v_00_u03b1_727_, lean_object* v_mvarId_728_, lean_object* v_x_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_){
_start:
{
lean_object* v_res_735_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_MVarId_admit_spec__1(v_00_u03b1_727_, v_mvarId_728_, v_x_729_, v___y_730_, v___y_731_, v___y_732_, v___y_733_);
v_res_735_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_735_, 0, _res.v0);
}
lean_dec(v___y_733_);
lean_dec_ref(v___y_732_);
lean_dec(v___y_731_);
lean_dec_ref(v___y_730_);
return v_res_735_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(lean_object* v_x_736_, lean_object* v_x_737_, lean_object* v_x_738_, lean_object* v_x_739_){
_start:
{
lean_object* v_ks_740_; lean_object* v_vs_741_; lean_object* v___x_743_; uint8_t v_isShared_744_; uint8_t v_isSharedCheck_765_; 
v_ks_740_ = lean_ctor_get(v_x_736_, 0);
v_vs_741_ = lean_ctor_get(v_x_736_, 1);
v_isSharedCheck_765_ = !lean_is_exclusive(v_x_736_);
if (v_isSharedCheck_765_ == 0)
{
v___x_743_ = v_x_736_;
v_isShared_744_ = v_isSharedCheck_765_;
goto v_resetjp_742_;
}
else
{
lean_inc(v_vs_741_);
lean_inc(v_ks_740_);
lean_dec(v_x_736_);
v___x_743_ = lean_box(0);
v_isShared_744_ = v_isSharedCheck_765_;
goto v_resetjp_742_;
}
v_resetjp_742_:
{
lean_object* v___x_745_; uint8_t v___x_746_; 
v___x_745_ = lean_array_get_size(v_ks_740_);
v___x_746_ = lean_nat_dec_lt(v_x_737_, v___x_745_);
if (v___x_746_ == 0)
{
lean_object* v___x_747_; lean_object* v___x_748_; lean_object* v___x_750_; 
lean_dec(v_x_737_);
v___x_747_ = lean_array_push(v_ks_740_, v_x_738_);
v___x_748_ = lean_array_push(v_vs_741_, v_x_739_);
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 1, v___x_748_);
lean_ctor_set(v___x_743_, 0, v___x_747_);
v___x_750_ = v___x_743_;
goto v_reusejp_749_;
}
else
{
lean_object* v_reuseFailAlloc_751_; 
v_reuseFailAlloc_751_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_751_, 0, v___x_747_);
lean_ctor_set(v_reuseFailAlloc_751_, 1, v___x_748_);
v___x_750_ = v_reuseFailAlloc_751_;
goto v_reusejp_749_;
}
v_reusejp_749_:
{
return v___x_750_;
}
}
else
{
lean_object* v_k_x27_752_; uint8_t v___x_753_; 
v_k_x27_752_ = lean_array_fget_borrowed(v_ks_740_, v_x_737_);
v___x_753_ = l_Lean_instBEqMVarId_beq(v_x_738_, v_k_x27_752_);
if (v___x_753_ == 0)
{
lean_object* v___x_755_; 
if (v_isShared_744_ == 0)
{
v___x_755_ = v___x_743_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v_ks_740_);
lean_ctor_set(v_reuseFailAlloc_759_, 1, v_vs_741_);
v___x_755_ = v_reuseFailAlloc_759_;
goto v_reusejp_754_;
}
v_reusejp_754_:
{
lean_object* v___x_756_; lean_object* v___x_757_; 
v___x_756_ = lean_unsigned_to_nat(1u);
v___x_757_ = lean_nat_add(v_x_737_, v___x_756_);
lean_dec(v_x_737_);
v_x_736_ = v___x_755_;
v_x_737_ = v___x_757_;
goto _start;
}
}
else
{
lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_763_; 
v___x_760_ = lean_array_fset(v_ks_740_, v_x_737_, v_x_738_);
v___x_761_ = lean_array_fset(v_vs_741_, v_x_737_, v_x_739_);
lean_dec(v_x_737_);
if (v_isShared_744_ == 0)
{
lean_ctor_set(v___x_743_, 1, v___x_761_);
lean_ctor_set(v___x_743_, 0, v___x_760_);
v___x_763_ = v___x_743_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v___x_760_);
lean_ctor_set(v_reuseFailAlloc_764_, 1, v___x_761_);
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
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__3___redArg(lean_object* v_n_766_, lean_object* v_k_767_, lean_object* v_v_768_){
_start:
{
lean_object* v___x_769_; lean_object* v___x_770_; 
v___x_769_ = lean_unsigned_to_nat(0u);
v___x_770_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_n_766_, v___x_769_, v_k_767_, v_v_768_);
return v___x_770_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_771_; 
v___x_771_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_771_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___redArg(lean_object* v_x_772_, size_t v_x_773_, size_t v_x_774_, lean_object* v_x_775_, lean_object* v_x_776_){
_start:
{
if (lean_ptr_tag(v_x_772_) == 0)
{
lean_object* v_es_777_; size_t v___x_778_; size_t v___x_779_; lean_object* v_j_780_; lean_object* v___x_781_; uint8_t v___x_782_; 
v_es_777_ = lean_ctor_get(v_x_772_, 0);
v___x_778_ = ((size_t)31ULL);
v___x_779_ = lean_usize_land(v_x_773_, v___x_778_);
v_j_780_ = lean_usize_to_nat(v___x_779_);
v___x_781_ = lean_array_get_size(v_es_777_);
v___x_782_ = lean_nat_dec_lt(v_j_780_, v___x_781_);
if (v___x_782_ == 0)
{
lean_dec(v_j_780_);
lean_dec(v_x_776_);
lean_dec(v_x_775_);
return v_x_772_;
}
else
{
lean_object* v___x_784_; uint8_t v_isShared_785_; uint8_t v_isSharedCheck_822_; 
lean_inc_ref(v_es_777_);
v_isSharedCheck_822_ = !lean_is_exclusive(v_x_772_);
if (v_isSharedCheck_822_ == 0)
{
lean_object* v_unused_823_; 
v_unused_823_ = lean_ctor_get(v_x_772_, 0);
lean_dec(v_unused_823_);
v___x_784_ = v_x_772_;
v_isShared_785_ = v_isSharedCheck_822_;
goto v_resetjp_783_;
}
else
{
lean_dec(v_x_772_);
v___x_784_ = lean_box(0);
v_isShared_785_ = v_isSharedCheck_822_;
goto v_resetjp_783_;
}
v_resetjp_783_:
{
lean_object* v_xs_786_; lean_object* v_v_787_; lean_object* v___x_788_; lean_object* v_xs_x27_789_; lean_object* v___y_791_; 
v_xs_786_ = lean_ensure_exclusive_array(v_es_777_);
v_v_787_ = lean_array_fget_borrowed(v_xs_786_, v_j_780_);
v___x_788_ = lean_box(0);
v_xs_x27_789_ = lean_array_fset_exclusive_no_dec(v_xs_786_, v_j_780_, v___x_788_);
switch(lean_obj_tag(v_v_787_))
{
case 0:
{
lean_object* v_key_796_; lean_object* v_val_797_; lean_object* v___x_799_; uint8_t v_isShared_800_; uint8_t v_isSharedCheck_807_; 
v_key_796_ = lean_ctor_get(v_v_787_, 0);
v_val_797_ = lean_ctor_get(v_v_787_, 1);
v_isSharedCheck_807_ = !lean_is_exclusive(v_v_787_);
if (v_isSharedCheck_807_ == 0)
{
v___x_799_ = v_v_787_;
v_isShared_800_ = v_isSharedCheck_807_;
goto v_resetjp_798_;
}
else
{
lean_inc(v_val_797_);
lean_inc(v_key_796_);
lean_dec(v_v_787_);
v___x_799_ = lean_box(0);
v_isShared_800_ = v_isSharedCheck_807_;
goto v_resetjp_798_;
}
v_resetjp_798_:
{
uint8_t v___x_801_; 
v___x_801_ = l_Lean_instBEqMVarId_beq(v_x_775_, v_key_796_);
if (v___x_801_ == 0)
{
lean_object* v___x_802_; lean_object* v___x_803_; 
lean_del_object(v___x_799_);
v___x_802_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_796_, v_val_797_, v_x_775_, v_x_776_);
v___x_803_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_803_, 0, v___x_802_);
v___y_791_ = v___x_803_;
goto v___jp_790_;
}
else
{
lean_object* v___x_805_; 
lean_dec(v_val_797_);
lean_dec(v_key_796_);
if (v_isShared_800_ == 0)
{
lean_ctor_set(v___x_799_, 1, v_x_776_);
lean_ctor_set(v___x_799_, 0, v_x_775_);
v___x_805_ = v___x_799_;
goto v_reusejp_804_;
}
else
{
lean_object* v_reuseFailAlloc_806_; 
v_reuseFailAlloc_806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_806_, 0, v_x_775_);
lean_ctor_set(v_reuseFailAlloc_806_, 1, v_x_776_);
v___x_805_ = v_reuseFailAlloc_806_;
goto v_reusejp_804_;
}
v_reusejp_804_:
{
v___y_791_ = v___x_805_;
goto v___jp_790_;
}
}
}
}
case 1:
{
lean_object* v_node_808_; lean_object* v___x_810_; uint8_t v_isShared_811_; uint8_t v_isSharedCheck_820_; 
v_node_808_ = lean_ctor_get(v_v_787_, 0);
v_isSharedCheck_820_ = !lean_is_exclusive(v_v_787_);
if (v_isSharedCheck_820_ == 0)
{
v___x_810_ = v_v_787_;
v_isShared_811_ = v_isSharedCheck_820_;
goto v_resetjp_809_;
}
else
{
lean_inc(v_node_808_);
lean_dec(v_v_787_);
v___x_810_ = lean_box(0);
v_isShared_811_ = v_isSharedCheck_820_;
goto v_resetjp_809_;
}
v_resetjp_809_:
{
size_t v___x_812_; size_t v___x_813_; size_t v___x_814_; size_t v___x_815_; lean_object* v___x_816_; lean_object* v___x_818_; 
v___x_812_ = ((size_t)5ULL);
v___x_813_ = lean_usize_shift_right(v_x_773_, v___x_812_);
v___x_814_ = ((size_t)1ULL);
v___x_815_ = lean_usize_add(v_x_774_, v___x_814_);
v___x_816_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___redArg(v_node_808_, v___x_813_, v___x_815_, v_x_775_, v_x_776_);
if (v_isShared_811_ == 0)
{
lean_ctor_set(v___x_810_, 0, v___x_816_);
v___x_818_ = v___x_810_;
goto v_reusejp_817_;
}
else
{
lean_object* v_reuseFailAlloc_819_; 
v_reuseFailAlloc_819_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_819_, 0, v___x_816_);
v___x_818_ = v_reuseFailAlloc_819_;
goto v_reusejp_817_;
}
v_reusejp_817_:
{
v___y_791_ = v___x_818_;
goto v___jp_790_;
}
}
}
case 2:
{
lean_object* v___x_821_; 
v___x_821_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_821_, 0, v_x_775_);
lean_ctor_set(v___x_821_, 1, v_x_776_);
v___y_791_ = v___x_821_;
goto v___jp_790_;
}
default: LEAN_UNREACHABLE();
}
v___jp_790_:
{
lean_object* v___x_792_; lean_object* v___x_794_; 
v___x_792_ = lean_array_fset(v_xs_x27_789_, v_j_780_, v___y_791_);
lean_dec(v_j_780_);
if (v_isShared_785_ == 0)
{
lean_ctor_set(v___x_784_, 0, v___x_792_);
v___x_794_ = v___x_784_;
goto v_reusejp_793_;
}
else
{
lean_object* v_reuseFailAlloc_795_; 
v_reuseFailAlloc_795_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_795_, 0, v___x_792_);
v___x_794_ = v_reuseFailAlloc_795_;
goto v_reusejp_793_;
}
v_reusejp_793_:
{
return v___x_794_;
}
}
}
}
}
else
{
lean_object* v_ks_824_; lean_object* v_vs_825_; lean_object* v___x_827_; uint8_t v_isShared_828_; uint8_t v_isSharedCheck_843_; 
v_ks_824_ = lean_ctor_get(v_x_772_, 0);
v_vs_825_ = lean_ctor_get(v_x_772_, 1);
v_isSharedCheck_843_ = !lean_is_exclusive(v_x_772_);
if (v_isSharedCheck_843_ == 0)
{
v___x_827_ = v_x_772_;
v_isShared_828_ = v_isSharedCheck_843_;
goto v_resetjp_826_;
}
else
{
lean_inc(v_vs_825_);
lean_inc(v_ks_824_);
lean_dec(v_x_772_);
v___x_827_ = lean_box(0);
v_isShared_828_ = v_isSharedCheck_843_;
goto v_resetjp_826_;
}
v_resetjp_826_:
{
lean_object* v___x_830_; 
if (v_isShared_828_ == 0)
{
v___x_830_ = v___x_827_;
goto v_reusejp_829_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v_ks_824_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_vs_825_);
v___x_830_ = v_reuseFailAlloc_842_;
goto v_reusejp_829_;
}
v_reusejp_829_:
{
lean_object* v_newNode_831_; size_t v___x_832_; uint8_t v___x_833_; 
v_newNode_831_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__3___redArg(v___x_830_, v_x_775_, v_x_776_);
v___x_832_ = ((size_t)7ULL);
v___x_833_ = lean_usize_dec_le(v___x_832_, v_x_774_);
if (v___x_833_ == 0)
{
lean_object* v___x_834_; lean_object* v___x_835_; uint8_t v___x_836_; 
v___x_834_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_831_);
v___x_835_ = lean_unsigned_to_nat(4u);
v___x_836_ = lean_nat_dec_lt(v___x_834_, v___x_835_);
lean_dec(v___x_834_);
if (v___x_836_ == 0)
{
lean_object* v_ks_837_; lean_object* v_vs_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; 
v_ks_837_ = lean_ctor_get(v_newNode_831_, 0);
lean_inc_ref(v_ks_837_);
v_vs_838_ = lean_ctor_get(v_newNode_831_, 1);
lean_inc_ref(v_vs_838_);
lean_dec_ref(v_newNode_831_);
v___x_839_ = lean_unsigned_to_nat(0u);
v___x_840_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___redArg___closed__0);
v___x_841_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__4___redArg(v_x_774_, v_ks_837_, v_vs_838_, v___x_839_, v___x_840_);
lean_dec_ref(v_vs_838_);
lean_dec_ref(v_ks_837_);
return v___x_841_;
}
else
{
return v_newNode_831_;
}
}
else
{
return v_newNode_831_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__4___redArg(size_t v_depth_844_, lean_object* v_keys_845_, lean_object* v_vals_846_, lean_object* v_i_847_, lean_object* v_entries_848_){
_start:
{
lean_object* v___x_849_; uint8_t v___x_850_; 
v___x_849_ = lean_array_get_size(v_keys_845_);
v___x_850_ = lean_nat_dec_lt(v_i_847_, v___x_849_);
if (v___x_850_ == 0)
{
lean_dec(v_i_847_);
return v_entries_848_;
}
else
{
lean_object* v_k_851_; lean_object* v_v_852_; uint64_t v___x_853_; size_t v_h_854_; size_t v___x_855_; lean_object* v___x_856_; size_t v___x_857_; size_t v___x_858_; size_t v___x_859_; size_t v_h_860_; lean_object* v___x_861_; lean_object* v___x_862_; 
v_k_851_ = lean_array_fget_borrowed(v_keys_845_, v_i_847_);
v_v_852_ = lean_array_fget_borrowed(v_vals_846_, v_i_847_);
v___x_853_ = l_Lean_instHashableMVarId_hash(v_k_851_);
v_h_854_ = lean_uint64_to_usize(v___x_853_);
v___x_855_ = ((size_t)5ULL);
v___x_856_ = lean_unsigned_to_nat(1u);
v___x_857_ = ((size_t)1ULL);
v___x_858_ = lean_usize_sub(v_depth_844_, v___x_857_);
v___x_859_ = lean_usize_mul(v___x_855_, v___x_858_);
v_h_860_ = lean_usize_shift_right(v_h_854_, v___x_859_);
v___x_861_ = lean_nat_add(v_i_847_, v___x_856_);
lean_dec(v_i_847_);
lean_inc(v_v_852_);
lean_inc(v_k_851_);
v___x_862_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___redArg(v_entries_848_, v_h_860_, v_depth_844_, v_k_851_, v_v_852_);
v_i_847_ = v___x_861_;
v_entries_848_ = v___x_862_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object* v_depth_864_, lean_object* v_keys_865_, lean_object* v_vals_866_, lean_object* v_i_867_, lean_object* v_entries_868_){
_start:
{
size_t v_depth_boxed_869_; lean_object* v_res_870_; 
v_depth_boxed_869_ = lean_unbox_usize(v_depth_864_);
lean_dec(v_depth_864_);
v_res_870_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__4___redArg(v_depth_boxed_869_, v_keys_865_, v_vals_866_, v_i_867_, v_entries_868_);
lean_dec_ref(v_vals_866_);
lean_dec_ref(v_keys_865_);
return v_res_870_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_x_871_, lean_object* v_x_872_, lean_object* v_x_873_, lean_object* v_x_874_, lean_object* v_x_875_){
_start:
{
size_t v_x_872__boxed_876_; size_t v_x_873__boxed_877_; lean_object* v_res_878_; 
v_x_872__boxed_876_ = lean_unbox_usize(v_x_872_);
lean_dec(v_x_872_);
v_x_873__boxed_877_ = lean_unbox_usize(v_x_873_);
lean_dec(v_x_873_);
v_res_878_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___redArg(v_x_871_, v_x_872__boxed_876_, v_x_873__boxed_877_, v_x_874_, v_x_875_);
return v_res_878_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0___redArg(lean_object* v_x_879_, lean_object* v_x_880_, lean_object* v_x_881_){
_start:
{
uint64_t v___x_882_; size_t v___x_883_; size_t v___x_884_; lean_object* v___x_885_; 
v___x_882_ = l_Lean_instHashableMVarId_hash(v_x_880_);
v___x_883_ = lean_uint64_to_usize(v___x_882_);
v___x_884_ = ((size_t)1ULL);
v___x_885_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___redArg(v_x_879_, v___x_883_, v___x_884_, v_x_880_, v_x_881_);
return v___x_885_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0___redArg(lean_object* v_mvarId_886_, lean_object* v_val_887_, lean_object* v___y_888_){
_start:
{
lean_object* v___x_890_; lean_object* v_mctx_891_; lean_object* v_cache_892_; lean_object* v_zetaDeltaFVarIds_893_; lean_object* v_postponed_894_; lean_object* v_diag_895_; lean_object* v___x_897_; uint8_t v_isShared_898_; uint8_t v_isSharedCheck_924_; 
v___x_890_ = lean_st_ref_take(v___y_888_);
v_mctx_891_ = lean_ctor_get(v___x_890_, 0);
v_cache_892_ = lean_ctor_get(v___x_890_, 1);
v_zetaDeltaFVarIds_893_ = lean_ctor_get(v___x_890_, 2);
v_postponed_894_ = lean_ctor_get(v___x_890_, 3);
v_diag_895_ = lean_ctor_get(v___x_890_, 4);
v_isSharedCheck_924_ = !lean_is_exclusive(v___x_890_);
if (v_isSharedCheck_924_ == 0)
{
v___x_897_ = v___x_890_;
v_isShared_898_ = v_isSharedCheck_924_;
goto v_resetjp_896_;
}
else
{
lean_inc(v_diag_895_);
lean_inc(v_postponed_894_);
lean_inc(v_zetaDeltaFVarIds_893_);
lean_inc(v_cache_892_);
lean_inc(v_mctx_891_);
lean_dec(v___x_890_);
v___x_897_ = lean_box(0);
v_isShared_898_ = v_isSharedCheck_924_;
goto v_resetjp_896_;
}
v_resetjp_896_:
{
lean_object* v_depth_899_; lean_object* v_levelAssignDepth_900_; lean_object* v_lmvarCounter_901_; lean_object* v_mvarCounter_902_; lean_object* v_lDecls_903_; lean_object* v_decls_904_; lean_object* v_userNames_905_; lean_object* v_lAssignment_906_; lean_object* v_eAssignment_907_; lean_object* v_dAssignment_908_; lean_object* v_instanceTypedMVars_909_; lean_object* v___x_911_; uint8_t v_isShared_912_; uint8_t v_isSharedCheck_923_; 
v_depth_899_ = lean_ctor_get(v_mctx_891_, 0);
v_levelAssignDepth_900_ = lean_ctor_get(v_mctx_891_, 1);
v_lmvarCounter_901_ = lean_ctor_get(v_mctx_891_, 2);
v_mvarCounter_902_ = lean_ctor_get(v_mctx_891_, 3);
v_lDecls_903_ = lean_ctor_get(v_mctx_891_, 4);
v_decls_904_ = lean_ctor_get(v_mctx_891_, 5);
v_userNames_905_ = lean_ctor_get(v_mctx_891_, 6);
v_lAssignment_906_ = lean_ctor_get(v_mctx_891_, 7);
v_eAssignment_907_ = lean_ctor_get(v_mctx_891_, 8);
v_dAssignment_908_ = lean_ctor_get(v_mctx_891_, 9);
v_instanceTypedMVars_909_ = lean_ctor_get(v_mctx_891_, 10);
v_isSharedCheck_923_ = !lean_is_exclusive(v_mctx_891_);
if (v_isSharedCheck_923_ == 0)
{
v___x_911_ = v_mctx_891_;
v_isShared_912_ = v_isSharedCheck_923_;
goto v_resetjp_910_;
}
else
{
lean_inc(v_instanceTypedMVars_909_);
lean_inc(v_dAssignment_908_);
lean_inc(v_eAssignment_907_);
lean_inc(v_lAssignment_906_);
lean_inc(v_userNames_905_);
lean_inc(v_decls_904_);
lean_inc(v_lDecls_903_);
lean_inc(v_mvarCounter_902_);
lean_inc(v_lmvarCounter_901_);
lean_inc(v_levelAssignDepth_900_);
lean_inc(v_depth_899_);
lean_dec(v_mctx_891_);
v___x_911_ = lean_box(0);
v_isShared_912_ = v_isSharedCheck_923_;
goto v_resetjp_910_;
}
v_resetjp_910_:
{
lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_916_; 
v___x_913_ = lean_box(0);
v___x_914_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0___redArg(v_eAssignment_907_, v_mvarId_886_, v_val_887_);
if (v_isShared_912_ == 0)
{
lean_ctor_set(v___x_911_, 8, v___x_914_);
v___x_916_ = v___x_911_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_922_; 
v_reuseFailAlloc_922_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_922_, 0, v_depth_899_);
lean_ctor_set(v_reuseFailAlloc_922_, 1, v_levelAssignDepth_900_);
lean_ctor_set(v_reuseFailAlloc_922_, 2, v_lmvarCounter_901_);
lean_ctor_set(v_reuseFailAlloc_922_, 3, v_mvarCounter_902_);
lean_ctor_set(v_reuseFailAlloc_922_, 4, v_lDecls_903_);
lean_ctor_set(v_reuseFailAlloc_922_, 5, v_decls_904_);
lean_ctor_set(v_reuseFailAlloc_922_, 6, v_userNames_905_);
lean_ctor_set(v_reuseFailAlloc_922_, 7, v_lAssignment_906_);
lean_ctor_set(v_reuseFailAlloc_922_, 8, v___x_914_);
lean_ctor_set(v_reuseFailAlloc_922_, 9, v_dAssignment_908_);
lean_ctor_set(v_reuseFailAlloc_922_, 10, v_instanceTypedMVars_909_);
v___x_916_ = v_reuseFailAlloc_922_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
lean_object* v___x_918_; 
if (v_isShared_898_ == 0)
{
lean_ctor_set(v___x_897_, 0, v___x_916_);
v___x_918_ = v___x_897_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_921_; 
v_reuseFailAlloc_921_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_921_, 0, v___x_916_);
lean_ctor_set(v_reuseFailAlloc_921_, 1, v_cache_892_);
lean_ctor_set(v_reuseFailAlloc_921_, 2, v_zetaDeltaFVarIds_893_);
lean_ctor_set(v_reuseFailAlloc_921_, 3, v_postponed_894_);
lean_ctor_set(v_reuseFailAlloc_921_, 4, v_diag_895_);
v___x_918_ = v_reuseFailAlloc_921_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
lean_object* v___x_919_; uint8_t v_tag_920_; 
v___x_919_ = lean_st_ref_put(v___y_888_, v___x_918_);
v_tag_920_ = 0;
struct lean_results_1 _res = {v___x_913_, v_tag_920_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0___redArg___boxed(lean_object* v_mvarId_925_, lean_object* v_val_926_, lean_object* v___y_927_, lean_object* v___y_928_){
_start:
{
lean_object* v_res_929_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0___redArg(v_mvarId_925_, v_val_926_, v___y_927_);
v_res_929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_929_, 0, _res.v0);
}
lean_dec(v___y_927_);
return v_res_929_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_admit___lam__0(lean_object* v_mvarId_930_, lean_object* v___x_931_, uint8_t v_synthetic_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_){
_start:
{
lean_object* v___y_938_; uint8_t v___y_939_; 
lean_inc(v_mvarId_930_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_930_, v___x_931_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
v___y_938_ = _res.v0;
v___y_939_ = _res.v1;
}
if (v___y_939_ == 0)
{
lean_object* v___y_940_; uint8_t v___y_941_; 
lean_dec(v___y_938_);
lean_inc(v_mvarId_930_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_930_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
v___y_940_ = _res.v0;
v___y_941_ = _res.v1;
}
if (v___y_941_ == 0)
{
uint8_t v___x_942_; lean_object* v___y_943_; uint8_t v___y_944_; 
v___x_942_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLabeledSorry(v___y_940_, v_synthetic_932_, v___x_942_, v___y_933_, v___y_934_, v___y_935_, v___y_936_);
v___y_943_ = _res.v0;
v___y_944_ = _res.v1;
}
if (v___y_944_ == 0)
{
return l_Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0___redArg(v_mvarId_930_, v___y_943_, v___y_934_);
}
else
{
uint8_t v_tag_947_; 
lean_dec(v_mvarId_930_);
v_tag_947_ = 1;
struct lean_results_1 _res = {v___y_943_, v_tag_947_};
return _res;
}
}
else
{
uint8_t v_tag_948_; 
lean_dec(v_mvarId_930_);
v_tag_948_ = 1;
struct lean_results_1 _res = {v___y_940_, v_tag_948_};
return _res;
}
}
else
{
lean_dec(v_mvarId_930_);
struct lean_results_1 _res = {v___y_938_, v___y_939_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_admit___lam__0___boxed(lean_object* v_mvarId_949_, lean_object* v___x_950_, lean_object* v_synthetic_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_){
_start:
{
uint8_t v_synthetic_boxed_957_; lean_object* v_res_958_; 
v_synthetic_boxed_957_ = lean_unbox(v_synthetic_951_);
{
struct lean_results_1 _res = l_Lean_MVarId_admit___lam__0(v_mvarId_949_, v___x_950_, v_synthetic_boxed_957_, v___y_952_, v___y_953_, v___y_954_, v___y_955_);
v_res_958_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_958_, 0, _res.v0);
}
lean_dec(v___y_955_);
lean_dec_ref(v___y_954_);
lean_dec(v___y_953_);
lean_dec_ref(v___y_952_);
return v_res_958_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_admit(lean_object* v_mvarId_962_, uint8_t v_synthetic_963_, lean_object* v_a_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_){
_start:
{
lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___f_971_; 
v___x_969_ = ((lean_object*)(l_Lean_MVarId_admit___closed__1));
v___x_970_ = lean_box(v_synthetic_963_);
lean_inc(v_mvarId_962_);
v___f_971_ = lean_alloc_closure((void*)(l_Lean_MVarId_admit___lam__0___boxed), 8, 3);
lean_closure_set(v___f_971_, 0, v_mvarId_962_);
lean_closure_set(v___f_971_, 1, v___x_969_);
lean_closure_set(v___f_971_, 2, v___x_970_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_admit_spec__1___redArg(v_mvarId_962_, v___f_971_, v_a_964_, v_a_965_, v_a_966_, v_a_967_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_admit___boxed(lean_object* v_mvarId_974_, lean_object* v_synthetic_975_, lean_object* v_a_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_){
_start:
{
uint8_t v_synthetic_boxed_981_; lean_object* v_res_982_; 
v_synthetic_boxed_981_ = lean_unbox(v_synthetic_975_);
{
struct lean_results_1 _res = l_Lean_MVarId_admit(v_mvarId_974_, v_synthetic_boxed_981_, v_a_976_, v_a_977_, v_a_978_, v_a_979_);
v_res_982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_982_, 0, _res.v0);
}
lean_dec(v_a_979_);
lean_dec_ref(v_a_978_);
lean_dec(v_a_977_);
lean_dec_ref(v_a_976_);
return v_res_982_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0(lean_object* v_mvarId_983_, lean_object* v_val_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0___redArg(v_mvarId_983_, v_val_984_, v___y_986_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0___boxed(lean_object* v_mvarId_992_, lean_object* v_val_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_){
_start:
{
lean_object* v_res_999_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0(v_mvarId_992_, v_val_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_);
v_res_999_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_999_, 0, _res.v0);
}
lean_dec(v___y_997_);
lean_dec_ref(v___y_996_);
lean_dec(v___y_995_);
lean_dec_ref(v___y_994_);
return v_res_999_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0(lean_object* v_00_u03b2_1000_, lean_object* v_x_1001_, lean_object* v_x_1002_, lean_object* v_x_1003_){
_start:
{
lean_object* v___x_1004_; 
v___x_1004_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0___redArg(v_x_1001_, v_x_1002_, v_x_1003_);
return v___x_1004_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1005_, lean_object* v_x_1006_, size_t v_x_1007_, size_t v_x_1008_, lean_object* v_x_1009_, lean_object* v_x_1010_){
_start:
{
lean_object* v___x_1011_; 
v___x_1011_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___redArg(v_x_1006_, v_x_1007_, v_x_1008_, v_x_1009_, v_x_1010_);
return v___x_1011_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1012_, lean_object* v_x_1013_, lean_object* v_x_1014_, lean_object* v_x_1015_, lean_object* v_x_1016_, lean_object* v_x_1017_){
_start:
{
size_t v_x_1188__boxed_1018_; size_t v_x_1189__boxed_1019_; lean_object* v_res_1020_; 
v_x_1188__boxed_1018_ = lean_unbox_usize(v_x_1014_);
lean_dec(v_x_1014_);
v_x_1189__boxed_1019_ = lean_unbox_usize(v_x_1015_);
lean_dec(v_x_1015_);
v_res_1020_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2(v_00_u03b2_1012_, v_x_1013_, v_x_1188__boxed_1018_, v_x_1189__boxed_1019_, v_x_1016_, v_x_1017_);
return v_res_1020_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__3(lean_object* v_00_u03b2_1021_, lean_object* v_n_1022_, lean_object* v_k_1023_, lean_object* v_v_1024_){
_start:
{
lean_object* v___x_1025_; 
v___x_1025_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__3___redArg(v_n_1022_, v_k_1023_, v_v_1024_);
return v___x_1025_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_1026_, size_t v_depth_1027_, lean_object* v_keys_1028_, lean_object* v_vals_1029_, lean_object* v_heq_1030_, lean_object* v_i_1031_, lean_object* v_entries_1032_){
_start:
{
lean_object* v___x_1033_; 
v___x_1033_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__4___redArg(v_depth_1027_, v_keys_1028_, v_vals_1029_, v_i_1031_, v_entries_1032_);
return v___x_1033_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_00_u03b2_1034_, lean_object* v_depth_1035_, lean_object* v_keys_1036_, lean_object* v_vals_1037_, lean_object* v_heq_1038_, lean_object* v_i_1039_, lean_object* v_entries_1040_){
_start:
{
size_t v_depth_boxed_1041_; lean_object* v_res_1042_; 
v_depth_boxed_1041_ = lean_unbox_usize(v_depth_1035_);
lean_dec(v_depth_1035_);
v_res_1042_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__4(v_00_u03b2_1034_, v_depth_boxed_1041_, v_keys_1036_, v_vals_1037_, v_heq_1038_, v_i_1039_, v_entries_1040_);
lean_dec_ref(v_vals_1037_);
lean_dec_ref(v_keys_1036_);
return v_res_1042_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_1043_, lean_object* v_x_1044_, lean_object* v_x_1045_, lean_object* v_x_1046_, lean_object* v_x_1047_){
_start:
{
lean_object* v___x_1048_; 
v___x_1048_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_MVarId_admit_spec__0_spec__0_spec__2_spec__3_spec__4___redArg(v_x_1044_, v_x_1045_, v_x_1046_, v_x_1047_);
return v___x_1048_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_headBetaType(lean_object* v_mvarId_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_){
_start:
{
lean_object* v___y_1055_; uint8_t v___y_1056_; 
lean_inc(v_mvarId_1049_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_);
v___y_1055_ = _res.v0;
v___y_1056_ = _res.v1;
}
if (v___y_1056_ == 0)
{
lean_object* v___x_1057_; 
v___x_1057_ = l_Lean_Expr_headBeta(v___y_1055_);
lean_dec(v___y_1055_);
return l_Lean_MVarId_setType___redArg(v_mvarId_1049_, v___x_1057_, v_a_1051_);
}
else
{
uint8_t v_tag_1060_; 
lean_dec(v_mvarId_1049_);
v_tag_1060_ = 1;
struct lean_results_1 _res = {v___y_1055_, v_tag_1060_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_headBetaType___boxed(lean_object* v_mvarId_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_){
_start:
{
lean_object* v_res_1067_; 
{
struct lean_results_1 _res = l_Lean_MVarId_headBetaType(v_mvarId_1061_, v_a_1062_, v_a_1063_, v_a_1064_, v_a_1065_);
v_res_1067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1067_, 0, _res.v0);
}
lean_dec(v_a_1065_);
lean_dec_ref(v_a_1064_);
lean_dec(v_a_1063_);
lean_dec_ref(v_a_1062_);
return v_res_1067_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__0___redArg(lean_object* v_a_1068_, lean_object* v_x_1069_){
_start:
{
if (!lean_is_scalar(v_x_1069_))
{
lean_object* v_key_1071_; lean_object* v_tail_1072_; uint8_t v___x_1073_; 
v_key_1071_ = lean_ctor_get(v_x_1069_, 0);
v_tail_1072_ = lean_ctor_get(v_x_1069_, 2);
v___x_1073_ = l_Lean_instBEqFVarId_beq(v_key_1071_, v_a_1068_);
if (v___x_1073_ == 0)
{
v_x_1069_ = v_tail_1072_;
goto _start;
}
else
{
return v___x_1073_;
}
}
else
{
uint8_t v___x_1070_; 
v___x_1070_ = 0;
return v___x_1070_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__0___redArg___boxed(lean_object* v_a_1075_, lean_object* v_x_1076_){
_start:
{
uint8_t v_res_1077_; lean_object* v_r_1078_; 
v_res_1077_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__0___redArg(v_a_1075_, v_x_1076_);
lean_dec(v_x_1076_);
lean_dec(v_a_1075_);
v_r_1078_ = lean_box(v_res_1077_);
return v_r_1078_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__1___redArg(lean_object* v_a_1079_, lean_object* v_x_1080_){
_start:
{
if (!lean_is_scalar(v_x_1080_))
{
lean_object* v_key_1081_; lean_object* v_value_1082_; lean_object* v_tail_1083_; lean_object* v___x_1085_; uint8_t v_isShared_1086_; uint8_t v_isSharedCheck_1092_; 
v_key_1081_ = lean_ctor_get(v_x_1080_, 0);
v_value_1082_ = lean_ctor_get(v_x_1080_, 1);
v_tail_1083_ = lean_ctor_get(v_x_1080_, 2);
v_isSharedCheck_1092_ = !lean_is_exclusive(v_x_1080_);
if (v_isSharedCheck_1092_ == 0)
{
v___x_1085_ = v_x_1080_;
v_isShared_1086_ = v_isSharedCheck_1092_;
goto v_resetjp_1084_;
}
else
{
lean_inc(v_tail_1083_);
lean_inc(v_value_1082_);
lean_inc(v_key_1081_);
lean_dec(v_x_1080_);
v___x_1085_ = lean_box(0);
v_isShared_1086_ = v_isSharedCheck_1092_;
goto v_resetjp_1084_;
}
v_resetjp_1084_:
{
uint8_t v___x_1087_; 
v___x_1087_ = l_Lean_instBEqFVarId_beq(v_key_1081_, v_a_1079_);
if (v___x_1087_ == 0)
{
lean_object* v___x_1088_; lean_object* v___x_1090_; 
v___x_1088_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__1___redArg(v_a_1079_, v_tail_1083_);
if (v_isShared_1086_ == 0)
{
lean_ctor_set(v___x_1085_, 2, v___x_1088_);
v___x_1090_ = v___x_1085_;
goto v_reusejp_1089_;
}
else
{
lean_object* v_reuseFailAlloc_1091_; 
v_reuseFailAlloc_1091_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1091_, 0, v_key_1081_);
lean_ctor_set(v_reuseFailAlloc_1091_, 1, v_value_1082_);
lean_ctor_set(v_reuseFailAlloc_1091_, 2, v___x_1088_);
v___x_1090_ = v_reuseFailAlloc_1091_;
goto v_reusejp_1089_;
}
v_reusejp_1089_:
{
return v___x_1090_;
}
}
else
{
lean_del_object(v___x_1085_);
lean_dec(v_value_1082_);
lean_dec(v_key_1081_);
return v_tail_1083_;
}
}
}
else
{
return v_x_1080_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__1___redArg___boxed(lean_object* v_a_1093_, lean_object* v_x_1094_){
_start:
{
lean_object* v_res_1095_; 
v_res_1095_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__1___redArg(v_a_1093_, v_x_1094_);
lean_dec(v_a_1093_);
return v_res_1095_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0___redArg(lean_object* v_m_1096_, lean_object* v_a_1097_){
_start:
{
lean_object* v_size_1098_; lean_object* v_buckets_1099_; lean_object* v___x_1100_; uint64_t v___x_1101_; uint64_t v___x_1102_; uint64_t v___x_1103_; uint64_t v_fold_1104_; uint64_t v___x_1105_; uint64_t v___x_1106_; uint64_t v___x_1107_; size_t v___x_1108_; size_t v___x_1109_; size_t v___x_1110_; size_t v___x_1111_; size_t v___x_1112_; lean_object* v_bkt_1113_; uint8_t v___x_1114_; 
v_size_1098_ = lean_ctor_get(v_m_1096_, 0);
v_buckets_1099_ = lean_ctor_get(v_m_1096_, 1);
v___x_1100_ = lean_array_get_size(v_buckets_1099_);
v___x_1101_ = l_Lean_instHashableFVarId_hash(v_a_1097_);
v___x_1102_ = 32ULL;
v___x_1103_ = lean_uint64_shift_right(v___x_1101_, v___x_1102_);
v_fold_1104_ = lean_uint64_xor(v___x_1101_, v___x_1103_);
v___x_1105_ = 16ULL;
v___x_1106_ = lean_uint64_shift_right(v_fold_1104_, v___x_1105_);
v___x_1107_ = lean_uint64_xor(v_fold_1104_, v___x_1106_);
v___x_1108_ = lean_uint64_to_usize(v___x_1107_);
v___x_1109_ = lean_usize_of_nat(v___x_1100_);
v___x_1110_ = ((size_t)1ULL);
v___x_1111_ = lean_usize_sub(v___x_1109_, v___x_1110_);
v___x_1112_ = lean_usize_land(v___x_1108_, v___x_1111_);
v_bkt_1113_ = lean_array_uget_borrowed(v_buckets_1099_, v___x_1112_);
v___x_1114_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__0___redArg(v_a_1097_, v_bkt_1113_);
if (v___x_1114_ == 0)
{
return v_m_1096_;
}
else
{
lean_object* v___x_1116_; uint8_t v_isShared_1117_; uint8_t v_isSharedCheck_1127_; 
lean_inc(v_bkt_1113_);
lean_inc_ref(v_buckets_1099_);
lean_inc(v_size_1098_);
v_isSharedCheck_1127_ = !lean_is_exclusive(v_m_1096_);
if (v_isSharedCheck_1127_ == 0)
{
lean_object* v_unused_1128_; lean_object* v_unused_1129_; 
v_unused_1128_ = lean_ctor_get(v_m_1096_, 1);
lean_dec(v_unused_1128_);
v_unused_1129_ = lean_ctor_get(v_m_1096_, 0);
lean_dec(v_unused_1129_);
v___x_1116_ = v_m_1096_;
v_isShared_1117_ = v_isSharedCheck_1127_;
goto v_resetjp_1115_;
}
else
{
lean_dec(v_m_1096_);
v___x_1116_ = lean_box(0);
v_isShared_1117_ = v_isSharedCheck_1127_;
goto v_resetjp_1115_;
}
v_resetjp_1115_:
{
lean_object* v___x_1118_; lean_object* v_buckets_x27_1119_; lean_object* v___x_1120_; lean_object* v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1125_; 
v___x_1118_ = lean_box(0);
v_buckets_x27_1119_ = lean_array_uset(v_buckets_1099_, v___x_1112_, v___x_1118_);
v___x_1120_ = lean_unsigned_to_nat(1u);
v___x_1121_ = lean_nat_sub(v_size_1098_, v___x_1120_);
lean_dec(v_size_1098_);
v___x_1122_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__1___redArg(v_a_1097_, v_bkt_1113_);
v___x_1123_ = lean_array_uset(v_buckets_x27_1119_, v___x_1112_, v___x_1122_);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 1, v___x_1123_);
lean_ctor_set(v___x_1116_, 0, v___x_1121_);
v___x_1125_ = v___x_1116_;
goto v_reusejp_1124_;
}
else
{
lean_object* v_reuseFailAlloc_1126_; 
v_reuseFailAlloc_1126_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1126_, 0, v___x_1121_);
lean_ctor_set(v_reuseFailAlloc_1126_, 1, v___x_1123_);
v___x_1125_ = v_reuseFailAlloc_1126_;
goto v_reusejp_1124_;
}
v_reusejp_1124_:
{
return v___x_1125_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0___redArg___boxed(lean_object* v_m_1130_, lean_object* v_a_1131_){
_start:
{
lean_object* v_res_1132_; 
v_res_1132_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0___redArg(v_m_1130_, v_a_1131_);
lean_dec(v_a_1131_);
return v_res_1132_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getNondepPropHyps___lam__0(lean_object* v_e_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_){
_start:
{
lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; uint8_t v_tag_1145_; 
v___x_1140_ = lean_st_ref_take(v___y_1134_);
v___x_1141_ = lean_box(0);
v___x_1142_ = l_Lean_Expr_fvarId_x21(v_e_1133_);
v___x_1143_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0___redArg(v___x_1140_, v___x_1142_);
lean_dec(v___x_1142_);
v___x_1144_ = lean_st_ref_put(v___y_1134_, v___x_1143_);
v_tag_1145_ = 0;
struct lean_results_1 _res = {v___x_1141_, v_tag_1145_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_getNondepPropHyps___lam__0___boxed(lean_object* v_e_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_){
_start:
{
lean_object* v_res_1153_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getNondepPropHyps___lam__0(v_e_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_);
v_res_1153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1153_, 0, _res.v0);
}
lean_dec(v___y_1151_);
lean_dec_ref(v___y_1150_);
lean_dec(v___y_1149_);
lean_dec_ref(v___y_1148_);
lean_dec(v___y_1147_);
lean_dec_ref(v_e_1146_);
return v_res_1153_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getNondepPropHyps___lam__1(lean_object* v_____r_1154_, lean_object* v___y_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_){
_start:
{
lean_object* v___x_1161_; uint8_t v_tag_1162_; 
v___x_1161_ = lean_st_ref_get(v___y_1155_);
v_tag_1162_ = 0;
struct lean_results_1 _res = {v___x_1161_, v_tag_1162_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_getNondepPropHyps___lam__1___boxed(lean_object* v_____r_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_){
_start:
{
lean_object* v_res_1170_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getNondepPropHyps___lam__1(v_____r_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_);
v_res_1170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1170_, 0, _res.v0);
}
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
lean_dec(v___y_1166_);
lean_dec_ref(v___y_1165_);
lean_dec(v___y_1164_);
return v_res_1170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__4___redArg(lean_object* v_e_1171_, lean_object* v_a_1172_){
_start:
{
lean_object* v___x_1174_; lean_object* v_visited_1175_; size_t v___x_1176_; size_t v___x_1177_; size_t v___x_1178_; lean_object* v___x_1179_; size_t v___x_1180_; uint8_t v___x_1181_; 
v___x_1174_ = lean_st_ref_get(v_a_1172_);
v_visited_1175_ = lean_ctor_get(v___x_1174_, 0);
lean_inc_ref(v_visited_1175_);
lean_dec(v___x_1174_);
v___x_1176_ = lean_ptr_addr(v_e_1171_);
v___x_1177_ = ((size_t)8191ULL);
v___x_1178_ = lean_usize_mod(v___x_1176_, v___x_1177_);
v___x_1179_ = lean_array_uget(v_visited_1175_, v___x_1178_);
lean_dec_ref(v_visited_1175_);
v___x_1180_ = lean_ptr_addr(v___x_1179_);
lean_dec(v___x_1179_);
v___x_1181_ = lean_usize_dec_eq(v___x_1180_, v___x_1176_);
if (v___x_1181_ == 0)
{
lean_object* v___x_1182_; lean_object* v_visited_1183_; lean_object* v_checked_1184_; lean_object* v___x_1186_; uint8_t v_isShared_1187_; uint8_t v_isSharedCheck_1195_; 
v___x_1182_ = lean_st_ref_take(v_a_1172_);
v_visited_1183_ = lean_ctor_get(v___x_1182_, 0);
v_checked_1184_ = lean_ctor_get(v___x_1182_, 1);
v_isSharedCheck_1195_ = !lean_is_exclusive(v___x_1182_);
if (v_isSharedCheck_1195_ == 0)
{
v___x_1186_ = v___x_1182_;
v_isShared_1187_ = v_isSharedCheck_1195_;
goto v_resetjp_1185_;
}
else
{
lean_inc(v_checked_1184_);
lean_inc(v_visited_1183_);
lean_dec(v___x_1182_);
v___x_1186_ = lean_box(0);
v_isShared_1187_ = v_isSharedCheck_1195_;
goto v_resetjp_1185_;
}
v_resetjp_1185_:
{
lean_object* v___x_1188_; lean_object* v___x_1190_; 
v___x_1188_ = lean_array_uset(v_visited_1183_, v___x_1178_, v_e_1171_);
if (v_isShared_1187_ == 0)
{
lean_ctor_set(v___x_1186_, 0, v___x_1188_);
v___x_1190_ = v___x_1186_;
goto v_reusejp_1189_;
}
else
{
lean_object* v_reuseFailAlloc_1194_; 
v_reuseFailAlloc_1194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1194_, 0, v___x_1188_);
lean_ctor_set(v_reuseFailAlloc_1194_, 1, v_checked_1184_);
v___x_1190_ = v_reuseFailAlloc_1194_;
goto v_reusejp_1189_;
}
v_reusejp_1189_:
{
lean_object* v___x_1191_; uint8_t v_tag_1192_; lean_object* v___x_1193_; 
v___x_1191_ = lean_st_ref_put(v_a_1172_, v___x_1190_);
v_tag_1192_ = 0;
v___x_1193_ = lean_box(v___x_1181_);
struct lean_results_1 _res = {v___x_1193_, v_tag_1192_};
return _res;
}
}
}
else
{
uint8_t v_tag_1196_; lean_object* v___x_1197_; 
lean_dec_ref(v_e_1171_);
v_tag_1196_ = 0;
v___x_1197_ = lean_box(v___x_1181_);
struct lean_results_1 _res = {v___x_1197_, v_tag_1196_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__4___redArg___boxed(lean_object* v_e_1198_, lean_object* v_a_1199_, lean_object* v___y_1200_){
_start:
{
lean_object* v_res_1201_; 
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__4___redArg(v_e_1198_, v_a_1199_);
v_res_1201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1201_, 0, _res.v0);
}
lean_dec(v_a_1199_);
return v_res_1201_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10_spec__16___redArg(lean_object* v_a_1202_, lean_object* v_x_1203_){
_start:
{
if (!lean_is_scalar(v_x_1203_))
{
lean_object* v_key_1205_; lean_object* v_tail_1206_; uint8_t v___x_1207_; 
v_key_1205_ = lean_ctor_get(v_x_1203_, 0);
v_tail_1206_ = lean_ctor_get(v_x_1203_, 2);
v___x_1207_ = lean_expr_eqv(v_key_1205_, v_a_1202_);
if (v___x_1207_ == 0)
{
v_x_1203_ = v_tail_1206_;
goto _start;
}
else
{
return v___x_1207_;
}
}
else
{
uint8_t v___x_1204_; 
v___x_1204_ = 0;
return v___x_1204_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10_spec__16___redArg___boxed(lean_object* v_a_1209_, lean_object* v_x_1210_){
_start:
{
uint8_t v_res_1211_; lean_object* v_r_1212_; 
v_res_1211_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10_spec__16___redArg(v_a_1209_, v_x_1210_);
lean_dec(v_x_1210_);
lean_dec_ref(v_a_1209_);
v_r_1212_ = lean_box(v_res_1211_);
return v_r_1212_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18_spec__26_spec__30___redArg(lean_object* v_x_1213_, lean_object* v_x_1214_){
_start:
{
if (!lean_is_scalar(v_x_1214_))
{
lean_object* v_key_1215_; lean_object* v_value_1216_; lean_object* v_tail_1217_; lean_object* v___x_1219_; uint8_t v_isShared_1220_; uint8_t v_isSharedCheck_1240_; 
v_key_1215_ = lean_ctor_get(v_x_1214_, 0);
v_value_1216_ = lean_ctor_get(v_x_1214_, 1);
v_tail_1217_ = lean_ctor_get(v_x_1214_, 2);
v_isSharedCheck_1240_ = !lean_is_exclusive(v_x_1214_);
if (v_isSharedCheck_1240_ == 0)
{
v___x_1219_ = v_x_1214_;
v_isShared_1220_ = v_isSharedCheck_1240_;
goto v_resetjp_1218_;
}
else
{
lean_inc(v_tail_1217_);
lean_inc(v_value_1216_);
lean_inc(v_key_1215_);
lean_dec(v_x_1214_);
v___x_1219_ = lean_box(0);
v_isShared_1220_ = v_isSharedCheck_1240_;
goto v_resetjp_1218_;
}
v_resetjp_1218_:
{
lean_object* v___x_1221_; uint64_t v___x_1222_; uint64_t v___x_1223_; uint64_t v___x_1224_; uint64_t v_fold_1225_; uint64_t v___x_1226_; uint64_t v___x_1227_; uint64_t v___x_1228_; size_t v___x_1229_; size_t v___x_1230_; size_t v___x_1231_; size_t v___x_1232_; size_t v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1236_; 
v___x_1221_ = lean_array_get_size(v_x_1213_);
v___x_1222_ = l_Lean_Expr_hash(v_key_1215_);
v___x_1223_ = 32ULL;
v___x_1224_ = lean_uint64_shift_right(v___x_1222_, v___x_1223_);
v_fold_1225_ = lean_uint64_xor(v___x_1222_, v___x_1224_);
v___x_1226_ = 16ULL;
v___x_1227_ = lean_uint64_shift_right(v_fold_1225_, v___x_1226_);
v___x_1228_ = lean_uint64_xor(v_fold_1225_, v___x_1227_);
v___x_1229_ = lean_uint64_to_usize(v___x_1228_);
v___x_1230_ = lean_usize_of_nat(v___x_1221_);
v___x_1231_ = ((size_t)1ULL);
v___x_1232_ = lean_usize_sub(v___x_1230_, v___x_1231_);
v___x_1233_ = lean_usize_land(v___x_1229_, v___x_1232_);
v___x_1234_ = lean_array_uget_borrowed(v_x_1213_, v___x_1233_);
lean_inc(v___x_1234_);
if (v_isShared_1220_ == 0)
{
lean_ctor_set(v___x_1219_, 2, v___x_1234_);
v___x_1236_ = v___x_1219_;
goto v_reusejp_1235_;
}
else
{
lean_object* v_reuseFailAlloc_1239_; 
v_reuseFailAlloc_1239_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1239_, 0, v_key_1215_);
lean_ctor_set(v_reuseFailAlloc_1239_, 1, v_value_1216_);
lean_ctor_set(v_reuseFailAlloc_1239_, 2, v___x_1234_);
v___x_1236_ = v_reuseFailAlloc_1239_;
goto v_reusejp_1235_;
}
v_reusejp_1235_:
{
lean_object* v___x_1237_; 
v___x_1237_ = lean_array_uset(v_x_1213_, v___x_1233_, v___x_1236_);
v_x_1213_ = v___x_1237_;
v_x_1214_ = v_tail_1217_;
goto _start;
}
}
}
else
{
return v_x_1213_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18_spec__26___redArg(lean_object* v_i_1241_, lean_object* v_source_1242_, lean_object* v_target_1243_){
_start:
{
lean_object* v___x_1244_; uint8_t v___x_1245_; 
v___x_1244_ = lean_array_get_size(v_source_1242_);
v___x_1245_ = lean_nat_dec_lt(v_i_1241_, v___x_1244_);
if (v___x_1245_ == 0)
{
lean_dec_ref(v_source_1242_);
lean_dec(v_i_1241_);
return v_target_1243_;
}
else
{
lean_object* v_xs_1246_; lean_object* v_es_1247_; lean_object* v___x_1248_; lean_object* v_source_1249_; lean_object* v_target_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; 
v_xs_1246_ = lean_ensure_exclusive_array(v_source_1242_);
v_es_1247_ = lean_array_fget_borrowed(v_xs_1246_, v_i_1241_);
v___x_1248_ = lean_box(0);
v_source_1249_ = lean_array_fset_exclusive_no_dec(v_xs_1246_, v_i_1241_, v___x_1248_);
v_target_1250_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18_spec__26_spec__30___redArg(v_target_1243_, v_es_1247_);
v___x_1251_ = lean_unsigned_to_nat(1u);
v___x_1252_ = lean_nat_add(v_i_1241_, v___x_1251_);
lean_dec(v_i_1241_);
v_i_1241_ = v___x_1252_;
v_source_1242_ = v_source_1249_;
v_target_1243_ = v_target_1250_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18___redArg(lean_object* v_data_1254_){
_start:
{
lean_object* v___x_1255_; lean_object* v___x_1256_; lean_object* v_nbuckets_1257_; lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; 
v___x_1255_ = lean_array_get_size(v_data_1254_);
v___x_1256_ = lean_unsigned_to_nat(2u);
v_nbuckets_1257_ = lean_nat_mul(v___x_1255_, v___x_1256_);
v___x_1258_ = lean_unsigned_to_nat(0u);
v___x_1259_ = lean_box(0);
v___x_1260_ = lean_mk_array(v_nbuckets_1257_, v___x_1259_);
v___x_1261_ = lean_array_propagate_mark(v_data_1254_, v___x_1260_);
v___x_1262_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18_spec__26___redArg(v___x_1258_, v_data_1254_, v___x_1261_);
return v___x_1262_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11___redArg(lean_object* v_m_1263_, lean_object* v_a_1264_, lean_object* v_b_1265_){
_start:
{
lean_object* v_size_1266_; lean_object* v_buckets_1267_; lean_object* v___x_1268_; uint64_t v___x_1269_; uint64_t v___x_1270_; uint64_t v___x_1271_; uint64_t v_fold_1272_; uint64_t v___x_1273_; uint64_t v___x_1274_; uint64_t v___x_1275_; size_t v___x_1276_; size_t v___x_1277_; size_t v___x_1278_; size_t v___x_1279_; size_t v___x_1280_; lean_object* v_bkt_1281_; uint8_t v___x_1282_; 
v_size_1266_ = lean_ctor_get(v_m_1263_, 0);
v_buckets_1267_ = lean_ctor_get(v_m_1263_, 1);
v___x_1268_ = lean_array_get_size(v_buckets_1267_);
v___x_1269_ = l_Lean_Expr_hash(v_a_1264_);
v___x_1270_ = 32ULL;
v___x_1271_ = lean_uint64_shift_right(v___x_1269_, v___x_1270_);
v_fold_1272_ = lean_uint64_xor(v___x_1269_, v___x_1271_);
v___x_1273_ = 16ULL;
v___x_1274_ = lean_uint64_shift_right(v_fold_1272_, v___x_1273_);
v___x_1275_ = lean_uint64_xor(v_fold_1272_, v___x_1274_);
v___x_1276_ = lean_uint64_to_usize(v___x_1275_);
v___x_1277_ = lean_usize_of_nat(v___x_1268_);
v___x_1278_ = ((size_t)1ULL);
v___x_1279_ = lean_usize_sub(v___x_1277_, v___x_1278_);
v___x_1280_ = lean_usize_land(v___x_1276_, v___x_1279_);
v_bkt_1281_ = lean_array_uget_borrowed(v_buckets_1267_, v___x_1280_);
v___x_1282_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10_spec__16___redArg(v_a_1264_, v_bkt_1281_);
if (v___x_1282_ == 0)
{
lean_object* v___x_1284_; uint8_t v_isShared_1285_; uint8_t v_isSharedCheck_1303_; 
lean_inc_ref(v_buckets_1267_);
lean_inc(v_size_1266_);
v_isSharedCheck_1303_ = !lean_is_exclusive(v_m_1263_);
if (v_isSharedCheck_1303_ == 0)
{
lean_object* v_unused_1304_; lean_object* v_unused_1305_; 
v_unused_1304_ = lean_ctor_get(v_m_1263_, 1);
lean_dec(v_unused_1304_);
v_unused_1305_ = lean_ctor_get(v_m_1263_, 0);
lean_dec(v_unused_1305_);
v___x_1284_ = v_m_1263_;
v_isShared_1285_ = v_isSharedCheck_1303_;
goto v_resetjp_1283_;
}
else
{
lean_dec(v_m_1263_);
v___x_1284_ = lean_box(0);
v_isShared_1285_ = v_isSharedCheck_1303_;
goto v_resetjp_1283_;
}
v_resetjp_1283_:
{
lean_object* v___x_1286_; lean_object* v_size_x27_1287_; lean_object* v___x_1288_; lean_object* v_buckets_x27_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; lean_object* v___x_1294_; uint8_t v___x_1295_; 
v___x_1286_ = lean_unsigned_to_nat(1u);
v_size_x27_1287_ = lean_nat_add(v_size_1266_, v___x_1286_);
lean_dec(v_size_1266_);
lean_inc(v_bkt_1281_);
v___x_1288_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1288_, 0, v_a_1264_);
lean_ctor_set(v___x_1288_, 1, v_b_1265_);
lean_ctor_set(v___x_1288_, 2, v_bkt_1281_);
v_buckets_x27_1289_ = lean_array_uset(v_buckets_1267_, v___x_1280_, v___x_1288_);
v___x_1290_ = lean_unsigned_to_nat(4u);
v___x_1291_ = lean_nat_mul(v_size_x27_1287_, v___x_1290_);
v___x_1292_ = lean_unsigned_to_nat(3u);
v___x_1293_ = lean_nat_div(v___x_1291_, v___x_1292_);
lean_dec(v___x_1291_);
v___x_1294_ = lean_array_get_size(v_buckets_x27_1289_);
v___x_1295_ = lean_nat_dec_le(v___x_1293_, v___x_1294_);
lean_dec(v___x_1293_);
if (v___x_1295_ == 0)
{
lean_object* v_val_1296_; lean_object* v___x_1298_; 
v_val_1296_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18___redArg(v_buckets_x27_1289_);
if (v_isShared_1285_ == 0)
{
lean_ctor_set(v___x_1284_, 1, v_val_1296_);
lean_ctor_set(v___x_1284_, 0, v_size_x27_1287_);
v___x_1298_ = v___x_1284_;
goto v_reusejp_1297_;
}
else
{
lean_object* v_reuseFailAlloc_1299_; 
v_reuseFailAlloc_1299_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1299_, 0, v_size_x27_1287_);
lean_ctor_set(v_reuseFailAlloc_1299_, 1, v_val_1296_);
v___x_1298_ = v_reuseFailAlloc_1299_;
goto v_reusejp_1297_;
}
v_reusejp_1297_:
{
return v___x_1298_;
}
}
else
{
lean_object* v___x_1301_; 
if (v_isShared_1285_ == 0)
{
lean_ctor_set(v___x_1284_, 1, v_buckets_x27_1289_);
lean_ctor_set(v___x_1284_, 0, v_size_x27_1287_);
v___x_1301_ = v___x_1284_;
goto v_reusejp_1300_;
}
else
{
lean_object* v_reuseFailAlloc_1302_; 
v_reuseFailAlloc_1302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1302_, 0, v_size_x27_1287_);
lean_ctor_set(v_reuseFailAlloc_1302_, 1, v_buckets_x27_1289_);
v___x_1301_ = v_reuseFailAlloc_1302_;
goto v_reusejp_1300_;
}
v_reusejp_1300_:
{
return v___x_1301_;
}
}
}
}
else
{
lean_dec(v_b_1265_);
lean_dec_ref(v_a_1264_);
return v_m_1263_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10___redArg(lean_object* v_m_1306_, lean_object* v_a_1307_){
_start:
{
lean_object* v_buckets_1308_; lean_object* v___x_1309_; uint64_t v___x_1310_; uint64_t v___x_1311_; uint64_t v___x_1312_; uint64_t v_fold_1313_; uint64_t v___x_1314_; uint64_t v___x_1315_; uint64_t v___x_1316_; size_t v___x_1317_; size_t v___x_1318_; size_t v___x_1319_; size_t v___x_1320_; size_t v___x_1321_; lean_object* v___x_1322_; uint8_t v___x_1323_; 
v_buckets_1308_ = lean_ctor_get(v_m_1306_, 1);
v___x_1309_ = lean_array_get_size(v_buckets_1308_);
v___x_1310_ = l_Lean_Expr_hash(v_a_1307_);
v___x_1311_ = 32ULL;
v___x_1312_ = lean_uint64_shift_right(v___x_1310_, v___x_1311_);
v_fold_1313_ = lean_uint64_xor(v___x_1310_, v___x_1312_);
v___x_1314_ = 16ULL;
v___x_1315_ = lean_uint64_shift_right(v_fold_1313_, v___x_1314_);
v___x_1316_ = lean_uint64_xor(v_fold_1313_, v___x_1315_);
v___x_1317_ = lean_uint64_to_usize(v___x_1316_);
v___x_1318_ = lean_usize_of_nat(v___x_1309_);
v___x_1319_ = ((size_t)1ULL);
v___x_1320_ = lean_usize_sub(v___x_1318_, v___x_1319_);
v___x_1321_ = lean_usize_land(v___x_1317_, v___x_1320_);
v___x_1322_ = lean_array_uget_borrowed(v_buckets_1308_, v___x_1321_);
v___x_1323_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10_spec__16___redArg(v_a_1307_, v___x_1322_);
return v___x_1323_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10___redArg___boxed(lean_object* v_m_1324_, lean_object* v_a_1325_){
_start:
{
uint8_t v_res_1326_; lean_object* v_r_1327_; 
v_res_1326_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10___redArg(v_m_1324_, v_a_1325_);
lean_dec_ref(v_a_1325_);
lean_dec_ref(v_m_1324_);
v_r_1327_ = lean_box(v_res_1326_);
return v_r_1327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5___redArg(lean_object* v_e_1328_, lean_object* v_a_1329_){
_start:
{
lean_object* v___x_1331_; lean_object* v_checked_1332_; uint8_t v___x_1333_; 
v___x_1331_ = lean_st_ref_get(v_a_1329_);
v_checked_1332_ = lean_ctor_get(v___x_1331_, 1);
lean_inc_ref(v_checked_1332_);
lean_dec(v___x_1331_);
v___x_1333_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10___redArg(v_checked_1332_, v_e_1328_);
lean_dec_ref(v_checked_1332_);
if (v___x_1333_ == 0)
{
lean_object* v___x_1334_; lean_object* v_visited_1335_; lean_object* v_checked_1336_; lean_object* v___x_1338_; uint8_t v_isShared_1339_; uint8_t v_isSharedCheck_1348_; 
v___x_1334_ = lean_st_ref_take(v_a_1329_);
v_visited_1335_ = lean_ctor_get(v___x_1334_, 0);
v_checked_1336_ = lean_ctor_get(v___x_1334_, 1);
v_isSharedCheck_1348_ = !lean_is_exclusive(v___x_1334_);
if (v_isSharedCheck_1348_ == 0)
{
v___x_1338_ = v___x_1334_;
v_isShared_1339_ = v_isSharedCheck_1348_;
goto v_resetjp_1337_;
}
else
{
lean_inc(v_checked_1336_);
lean_inc(v_visited_1335_);
lean_dec(v___x_1334_);
v___x_1338_ = lean_box(0);
v_isShared_1339_ = v_isSharedCheck_1348_;
goto v_resetjp_1337_;
}
v_resetjp_1337_:
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1343_; 
v___x_1340_ = lean_box(0);
v___x_1341_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11___redArg(v_checked_1336_, v_e_1328_, v___x_1340_);
if (v_isShared_1339_ == 0)
{
lean_ctor_set(v___x_1338_, 1, v___x_1341_);
v___x_1343_ = v___x_1338_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v_visited_1335_);
lean_ctor_set(v_reuseFailAlloc_1347_, 1, v___x_1341_);
v___x_1343_ = v_reuseFailAlloc_1347_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
lean_object* v___x_1344_; uint8_t v_tag_1345_; lean_object* v___x_1346_; 
v___x_1344_ = lean_st_ref_put(v_a_1329_, v___x_1343_);
v_tag_1345_ = 0;
v___x_1346_ = lean_box(v___x_1333_);
struct lean_results_1 _res = {v___x_1346_, v_tag_1345_};
return _res;
}
}
}
else
{
uint8_t v_tag_1349_; lean_object* v___x_1350_; 
lean_dec_ref(v_e_1328_);
v_tag_1349_ = 0;
v___x_1350_ = lean_box(v___x_1333_);
struct lean_results_1 _res = {v___x_1350_, v_tag_1349_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_e_1351_, lean_object* v_a_1352_, lean_object* v___y_1353_){
_start:
{
lean_object* v_res_1354_; 
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5___redArg(v_e_1351_, v_a_1352_);
v_res_1354_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1354_, 0, _res.v0);
}
lean_dec(v_a_1352_);
return v_res_1354_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3(lean_object* v_p_1355_, lean_object* v_f_1356_, uint8_t v_stopWhenVisited_1357_, lean_object* v_e_1358_, lean_object* v_a_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_){
_start:
{
lean_object* v___y_1367_; lean_object* v___y_1368_; lean_object* v___y_1369_; lean_object* v___y_1370_; lean_object* v___y_1371_; lean_object* v_d_1372_; lean_object* v_b_1373_; lean_object* v___y_1374_; lean_object* v___y_1380_; lean_object* v___y_1381_; lean_object* v___y_1382_; lean_object* v___y_1383_; lean_object* v___y_1384_; lean_object* v___y_1385_; lean_object* v___y_1413_; uint8_t v___y_1414_; 
lean_inc_ref(v_e_1358_);
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__4___redArg(v_e_1358_, v_a_1359_);
v___y_1413_ = _res.v0;
v___y_1414_ = _res.v1;
}
if (v___y_1414_ == 0)
{
uint8_t v___x_1415_; 
v___x_1415_ = lean_unbox(v___y_1413_);
lean_dec(v___y_1413_);
if (v___x_1415_ == 0)
{
lean_object* v___x_1416_; uint8_t v___x_1417_; 
lean_inc_ref(v_p_1355_);
lean_inc_ref(v_e_1358_);
v___x_1416_ = lean_apply_1(v_p_1355_, v_e_1358_);
v___x_1417_ = lean_unbox(v___x_1416_);
if (v___x_1417_ == 0)
{
v___y_1380_ = v_a_1359_;
v___y_1381_ = v___y_1360_;
v___y_1382_ = v___y_1361_;
v___y_1383_ = v___y_1362_;
v___y_1384_ = v___y_1363_;
v___y_1385_ = v___y_1364_;
goto v___jp_1379_;
}
else
{
lean_object* v___y_1418_; uint8_t v___y_1419_; 
lean_inc_ref(v_e_1358_);
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5___redArg(v_e_1358_, v_a_1359_);
v___y_1418_ = _res.v0;
v___y_1419_ = _res.v1;
}
if (v___y_1419_ == 0)
{
uint8_t v___x_1420_; 
v___x_1420_ = lean_unbox(v___y_1418_);
lean_dec(v___y_1418_);
if (v___x_1420_ == 0)
{
lean_object* v___x_1421_; 
lean_inc_ref(v_f_1356_);
lean_inc(v___y_1364_);
lean_inc_ref(v___y_1363_);
lean_inc(v___y_1362_);
lean_inc_ref(v___y_1361_);
lean_inc(v___y_1360_);
lean_inc_ref(v_e_1358_);
v___x_1421_ = lean_apply_7(v_f_1356_, v_e_1358_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_, lean_box(0));
if (lean_ptr_tag(v___x_1421_) == 0)
{
lean_dec_ref_known(v___x_1421_, 1);
if (v_stopWhenVisited_1357_ == 0)
{
v___y_1380_ = v_a_1359_;
v___y_1381_ = v___y_1360_;
v___y_1382_ = v___y_1361_;
v___y_1383_ = v___y_1362_;
v___y_1384_ = v___y_1363_;
v___y_1385_ = v___y_1364_;
goto v___jp_1379_;
}
else
{
lean_object* v___x_1422_; uint8_t v_tag_1423_; 
lean_dec_ref(v_e_1358_);
lean_dec_ref(v_f_1356_);
lean_dec_ref(v_p_1355_);
v___x_1422_ = lean_box(0);
v_tag_1423_ = 0;
struct lean_results_1 _res = {v___x_1422_, v_tag_1423_};
return _res;
}
}
else
{
lean_dec_ref(v_e_1358_);
lean_dec_ref(v_f_1356_);
lean_dec_ref(v_p_1355_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1421_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1421_);
lean_dec_ref(v___x_1421_);
return _res;
}
}
else
{
v___y_1380_ = v_a_1359_;
v___y_1381_ = v___y_1360_;
v___y_1382_ = v___y_1361_;
v___y_1383_ = v___y_1362_;
v___y_1384_ = v___y_1363_;
v___y_1385_ = v___y_1364_;
goto v___jp_1379_;
}
}
else
{
uint8_t v_tag_1424_; 
lean_dec_ref(v_e_1358_);
lean_dec_ref(v_f_1356_);
lean_dec_ref(v_p_1355_);
v_tag_1424_ = 1;
struct lean_results_1 _res = {v___y_1418_, v_tag_1424_};
return _res;
}
}
}
else
{
lean_object* v___x_1425_; uint8_t v_tag_1426_; 
lean_dec_ref(v_e_1358_);
lean_dec_ref(v_f_1356_);
lean_dec_ref(v_p_1355_);
v___x_1425_ = lean_box(0);
v_tag_1426_ = 0;
struct lean_results_1 _res = {v___x_1425_, v_tag_1426_};
return _res;
}
}
else
{
uint8_t v_tag_1427_; 
lean_dec_ref(v_e_1358_);
lean_dec_ref(v_f_1356_);
lean_dec_ref(v_p_1355_);
v_tag_1427_ = 1;
struct lean_results_1 _res = {v___y_1413_, v_tag_1427_};
return _res;
}
v___jp_1366_:
{
lean_object* v___y_1375_; uint8_t v___y_1376_; 
lean_inc_ref(v_f_1356_);
lean_inc_ref(v_p_1355_);
{
struct lean_results_1 _res = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3(v_p_1355_, v_f_1356_, v_stopWhenVisited_1357_, v_d_1372_, v___y_1374_, v___y_1369_, v___y_1368_, v___y_1371_, v___y_1370_, v___y_1367_);
v___y_1375_ = _res.v0;
v___y_1376_ = _res.v1;
}
if (v___y_1376_ == 0)
{
lean_dec(v___y_1375_);
v_e_1358_ = v_b_1373_;
v_a_1359_ = v___y_1374_;
v___y_1360_ = v___y_1369_;
v___y_1361_ = v___y_1368_;
v___y_1362_ = v___y_1371_;
v___y_1363_ = v___y_1370_;
v___y_1364_ = v___y_1367_;
goto _start;
}
else
{
lean_dec_ref(v_b_1373_);
lean_dec_ref(v_f_1356_);
lean_dec_ref(v_p_1355_);
struct lean_results_1 _res = {v___y_1375_, v___y_1376_};
return _res;
}
}
v___jp_1379_:
{
switch(lean_ptr_tag(v_e_1358_))
{
case 7:
{
lean_object* v_binderType_1386_; lean_object* v_body_1387_; 
v_binderType_1386_ = lean_ctor_get(v_e_1358_, 1);
lean_inc_ref(v_binderType_1386_);
v_body_1387_ = lean_ctor_get(v_e_1358_, 2);
lean_inc_ref(v_body_1387_);
lean_dec_ref_known(v_e_1358_, 3);
v___y_1367_ = v___y_1385_;
v___y_1368_ = v___y_1382_;
v___y_1369_ = v___y_1381_;
v___y_1370_ = v___y_1384_;
v___y_1371_ = v___y_1383_;
v_d_1372_ = v_binderType_1386_;
v_b_1373_ = v_body_1387_;
v___y_1374_ = v___y_1380_;
goto v___jp_1366_;
}
case 6:
{
lean_object* v_binderType_1388_; lean_object* v_body_1389_; 
v_binderType_1388_ = lean_ctor_get(v_e_1358_, 1);
lean_inc_ref(v_binderType_1388_);
v_body_1389_ = lean_ctor_get(v_e_1358_, 2);
lean_inc_ref(v_body_1389_);
lean_dec_ref_known(v_e_1358_, 3);
v___y_1367_ = v___y_1385_;
v___y_1368_ = v___y_1382_;
v___y_1369_ = v___y_1381_;
v___y_1370_ = v___y_1384_;
v___y_1371_ = v___y_1383_;
v_d_1372_ = v_binderType_1388_;
v_b_1373_ = v_body_1389_;
v___y_1374_ = v___y_1380_;
goto v___jp_1366_;
}
case 8:
{
lean_object* v_type_1390_; lean_object* v_value_1391_; lean_object* v_body_1392_; lean_object* v___y_1393_; uint8_t v___y_1394_; 
v_type_1390_ = lean_ctor_get(v_e_1358_, 1);
lean_inc_ref(v_type_1390_);
v_value_1391_ = lean_ctor_get(v_e_1358_, 2);
lean_inc_ref(v_value_1391_);
v_body_1392_ = lean_ctor_get(v_e_1358_, 3);
lean_inc_ref(v_body_1392_);
lean_dec_ref_known(v_e_1358_, 4);
lean_inc_ref(v_f_1356_);
lean_inc_ref(v_p_1355_);
{
struct lean_results_1 _res = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3(v_p_1355_, v_f_1356_, v_stopWhenVisited_1357_, v_type_1390_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_);
v___y_1393_ = _res.v0;
v___y_1394_ = _res.v1;
}
if (v___y_1394_ == 0)
{
lean_object* v___y_1395_; uint8_t v___y_1396_; 
lean_dec(v___y_1393_);
lean_inc_ref(v_f_1356_);
lean_inc_ref(v_p_1355_);
{
struct lean_results_1 _res = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3(v_p_1355_, v_f_1356_, v_stopWhenVisited_1357_, v_value_1391_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_);
v___y_1395_ = _res.v0;
v___y_1396_ = _res.v1;
}
if (v___y_1396_ == 0)
{
lean_dec(v___y_1395_);
v_e_1358_ = v_body_1392_;
v_a_1359_ = v___y_1380_;
v___y_1360_ = v___y_1381_;
v___y_1361_ = v___y_1382_;
v___y_1362_ = v___y_1383_;
v___y_1363_ = v___y_1384_;
v___y_1364_ = v___y_1385_;
goto _start;
}
else
{
lean_dec_ref(v_body_1392_);
lean_dec_ref(v_f_1356_);
lean_dec_ref(v_p_1355_);
struct lean_results_1 _res = {v___y_1395_, v___y_1396_};
return _res;
}
}
else
{
lean_dec_ref(v_body_1392_);
lean_dec_ref(v_value_1391_);
lean_dec_ref(v_f_1356_);
lean_dec_ref(v_p_1355_);
struct lean_results_1 _res = {v___y_1393_, v___y_1394_};
return _res;
}
}
case 5:
{
lean_object* v_fn_1399_; lean_object* v_arg_1400_; lean_object* v___y_1401_; uint8_t v___y_1402_; 
v_fn_1399_ = lean_ctor_get(v_e_1358_, 0);
lean_inc_ref(v_fn_1399_);
v_arg_1400_ = lean_ctor_get(v_e_1358_, 1);
lean_inc_ref(v_arg_1400_);
lean_dec_ref_known(v_e_1358_, 2);
lean_inc_ref(v_f_1356_);
lean_inc_ref(v_p_1355_);
{
struct lean_results_1 _res = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3(v_p_1355_, v_f_1356_, v_stopWhenVisited_1357_, v_fn_1399_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_);
v___y_1401_ = _res.v0;
v___y_1402_ = _res.v1;
}
if (v___y_1402_ == 0)
{
lean_dec(v___y_1401_);
v_e_1358_ = v_arg_1400_;
v_a_1359_ = v___y_1380_;
v___y_1360_ = v___y_1381_;
v___y_1361_ = v___y_1382_;
v___y_1362_ = v___y_1383_;
v___y_1363_ = v___y_1384_;
v___y_1364_ = v___y_1385_;
goto _start;
}
else
{
lean_dec_ref(v_arg_1400_);
lean_dec_ref(v_f_1356_);
lean_dec_ref(v_p_1355_);
struct lean_results_1 _res = {v___y_1401_, v___y_1402_};
return _res;
}
}
case 10:
{
lean_object* v_expr_1405_; 
v_expr_1405_ = lean_ctor_get(v_e_1358_, 1);
lean_inc_ref(v_expr_1405_);
lean_dec_ref_known(v_e_1358_, 2);
v_e_1358_ = v_expr_1405_;
v_a_1359_ = v___y_1380_;
v___y_1360_ = v___y_1381_;
v___y_1361_ = v___y_1382_;
v___y_1362_ = v___y_1383_;
v___y_1363_ = v___y_1384_;
v___y_1364_ = v___y_1385_;
goto _start;
}
case 11:
{
lean_object* v_struct_1408_; 
v_struct_1408_ = lean_ctor_get(v_e_1358_, 2);
lean_inc_ref(v_struct_1408_);
lean_dec_ref_known(v_e_1358_, 3);
v_e_1358_ = v_struct_1408_;
v_a_1359_ = v___y_1380_;
v___y_1360_ = v___y_1381_;
v___y_1361_ = v___y_1382_;
v___y_1362_ = v___y_1383_;
v___y_1363_ = v___y_1384_;
v___y_1364_ = v___y_1385_;
goto _start;
}
default: 
{
lean_object* v___x_1411_; uint8_t v_tag_1412_; 
lean_dec_ref(v_e_1358_);
lean_dec_ref(v_f_1356_);
lean_dec_ref(v_p_1355_);
v___x_1411_ = lean_box(0);
v_tag_1412_ = 0;
struct lean_results_1 _res = {v___x_1411_, v_tag_1412_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3___boxed(lean_object* v_p_1428_, lean_object* v_f_1429_, lean_object* v_stopWhenVisited_1430_, lean_object* v_e_1431_, lean_object* v_a_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_){
_start:
{
uint8_t v_stopWhenVisited_boxed_1439_; lean_object* v_res_1440_; 
v_stopWhenVisited_boxed_1439_ = lean_unbox(v_stopWhenVisited_1430_);
{
struct lean_results_1 _res = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3(v_p_1428_, v_f_1429_, v_stopWhenVisited_boxed_1439_, v_e_1431_, v_a_1432_, v___y_1433_, v___y_1434_, v___y_1435_, v___y_1436_, v___y_1437_);
v_res_1440_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1440_, 0, _res.v0);
}
lean_dec(v___y_1437_);
lean_dec_ref(v___y_1436_);
lean_dec(v___y_1435_);
lean_dec_ref(v___y_1434_);
lean_dec(v___y_1433_);
lean_dec(v_a_1432_);
return v_res_1440_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1(lean_object* v_p_1441_, lean_object* v_f_1442_, lean_object* v_e_1443_, uint8_t v_stopWhenVisited_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___y_1453_; uint8_t v___y_1454_; 
v___x_1451_ = l_Lean_ForEachExprWhere_initCache;
v___x_1452_ = lean_st_mk_ref(v___x_1451_);
{
struct lean_results_1 _res = l___private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3(v_p_1441_, v_f_1442_, v_stopWhenVisited_1444_, v_e_1443_, v___x_1452_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
v___y_1453_ = _res.v0;
v___y_1454_ = _res.v1;
}
if (v___y_1454_ == 0)
{
lean_object* v___x_1455_; uint8_t v_tag_1456_; 
v___x_1455_ = lean_st_ref_get(v___x_1452_);
lean_dec(v___x_1452_);
lean_dec(v___x_1455_);
v_tag_1456_ = 0;
struct lean_results_1 _res = {v___y_1453_, v_tag_1456_};
return _res;
}
else
{
lean_dec(v___x_1452_);
struct lean_results_1 _res = {v___y_1453_, v___y_1454_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1___boxed(lean_object* v_p_1457_, lean_object* v_f_1458_, lean_object* v_e_1459_, lean_object* v_stopWhenVisited_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_){
_start:
{
uint8_t v_stopWhenVisited_boxed_1467_; lean_object* v_res_1468_; 
v_stopWhenVisited_boxed_1467_ = lean_unbox(v_stopWhenVisited_1460_);
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1(v_p_1457_, v_f_1458_, v_e_1459_, v_stopWhenVisited_boxed_1467_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_);
v_res_1468_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1468_, 0, _res.v0);
}
lean_dec(v___y_1465_);
lean_dec_ref(v___y_1464_);
lean_dec(v___y_1463_);
lean_dec_ref(v___y_1462_);
lean_dec(v___y_1461_);
return v_res_1468_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2(lean_object* v___f_1470_, lean_object* v___f_1471_, uint8_t v___x_1472_, lean_object* v_e_1473_, lean_object* v_candidates_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_){
_start:
{
lean_object* v___y_1480_; uint8_t v___y_1481_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_getType_x27_spec__0___redArg(v_e_1473_, v___y_1476_);
v___y_1480_ = _res.v0;
v___y_1481_ = _res.v1;
}
if (v___y_1481_ == 0)
{
uint8_t v___x_1482_; lean_object* v___x_1483_; lean_object* v___y_1485_; 
v___x_1482_ = l_Lean_Expr_hasFVar(v___y_1480_);
v___x_1483_ = lean_st_mk_ref(v_candidates_1474_);
if (v___x_1482_ == 0)
{
lean_object* v___x_1489_; lean_object* v___x_1490_; 
lean_dec(v___y_1480_);
lean_dec_ref(v___f_1471_);
v___x_1489_ = lean_box(0);
lean_inc(v___y_1478_);
lean_inc_ref(v___y_1477_);
lean_inc(v___y_1476_);
lean_inc_ref(v___y_1475_);
lean_inc(v___x_1483_);
v___x_1490_ = lean_apply_7(v___f_1470_, v___x_1489_, v___x_1483_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_, lean_box(0));
v___y_1485_ = v___x_1490_;
goto v___jp_1484_;
}
else
{
lean_object* v___x_1491_; lean_object* v___y_1492_; uint8_t v___y_1493_; 
v___x_1491_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2___closed__0));
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1(v___x_1491_, v___f_1471_, v___y_1480_, v___x_1472_, v___x_1483_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_);
v___y_1492_ = _res.v0;
v___y_1493_ = _res.v1;
}
if (v___y_1493_ == 0)
{
lean_object* v___x_1494_; 
lean_inc(v___y_1478_);
lean_inc_ref(v___y_1477_);
lean_inc(v___y_1476_);
lean_inc_ref(v___y_1475_);
lean_inc(v___x_1483_);
v___x_1494_ = lean_apply_7(v___f_1470_, v___y_1492_, v___x_1483_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_, lean_box(0));
v___y_1485_ = v___x_1494_;
goto v___jp_1484_;
}
else
{
uint8_t v_tag_1495_; 
lean_dec(v___x_1483_);
lean_dec_ref(v___f_1470_);
v_tag_1495_ = 1;
struct lean_results_1 _res = {v___y_1492_, v_tag_1495_};
return _res;
}
}
v___jp_1484_:
{
if (lean_ptr_tag(v___y_1485_) == 0)
{
lean_object* v_a_1486_; lean_object* v___x_1487_; uint8_t v_tag_1488_; 
v_a_1486_ = lean_ctor_get(v___y_1485_, 0);
lean_inc(v_a_1486_);
lean_dec_ref_known(v___y_1485_, 1);
v___x_1487_ = lean_st_ref_get(v___x_1483_);
lean_dec(v___x_1483_);
lean_dec(v___x_1487_);
v_tag_1488_ = 0;
struct lean_results_1 _res = {v_a_1486_, v_tag_1488_};
return _res;
}
else
{
lean_dec(v___x_1483_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1485_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1485_);
lean_dec_ref(v___y_1485_);
return _res;
}
}
}
else
{
uint8_t v_tag_1496_; 
lean_dec_ref(v_candidates_1474_);
lean_dec_ref(v___f_1471_);
lean_dec_ref(v___f_1470_);
v_tag_1496_ = 1;
struct lean_results_1 _res = {v___y_1480_, v_tag_1496_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2___boxed(lean_object* v___f_1497_, lean_object* v___f_1498_, lean_object* v___x_1499_, lean_object* v_e_1500_, lean_object* v_candidates_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_){
_start:
{
uint8_t v___x_13912__boxed_1507_; lean_object* v_res_1508_; 
v___x_13912__boxed_1507_ = lean_unbox(v___x_1499_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2(v___f_1497_, v___f_1498_, v___x_13912__boxed_1507_, v_e_1500_, v_candidates_1501_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_);
v_res_1508_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1508_, 0, _res.v0);
}
lean_dec(v___y_1505_);
lean_dec_ref(v___y_1504_);
lean_dec(v___y_1503_);
lean_dec_ref(v___y_1502_);
return v_res_1508_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__0(lean_object* v_____r_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_){
_start:
{
lean_object* v___x_1516_; uint8_t v_tag_1517_; 
v___x_1516_ = lean_st_ref_get(v___y_1510_);
v_tag_1517_ = 0;
struct lean_results_1 _res = {v___x_1516_, v_tag_1517_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__0___boxed(lean_object* v_____r_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_){
_start:
{
lean_object* v_res_1525_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__0(v_____r_1518_, v___y_1519_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_);
v_res_1525_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1525_, 0, _res.v0);
}
lean_dec(v___y_1523_);
lean_dec_ref(v___y_1522_);
lean_dec(v___y_1521_);
lean_dec_ref(v___y_1520_);
lean_dec(v___y_1519_);
return v_res_1525_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__1(lean_object* v_e_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_){
_start:
{
lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; uint8_t v_tag_1538_; 
v___x_1533_ = lean_st_ref_take(v___y_1527_);
v___x_1534_ = lean_box(0);
v___x_1535_ = l_Lean_Expr_fvarId_x21(v_e_1526_);
v___x_1536_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0___redArg(v___x_1533_, v___x_1535_);
lean_dec(v___x_1535_);
v___x_1537_ = lean_st_ref_put(v___y_1527_, v___x_1536_);
v_tag_1538_ = 0;
struct lean_results_1 _res = {v___x_1534_, v_tag_1538_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__1___boxed(lean_object* v_e_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_){
_start:
{
lean_object* v_res_1546_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__1(v_e_1539_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_, v___y_1544_);
v_res_1546_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1546_, 0, _res.v0);
}
lean_dec(v___y_1544_);
lean_dec_ref(v___y_1543_);
lean_dec(v___y_1542_);
lean_dec_ref(v___y_1541_);
lean_dec(v___y_1540_);
lean_dec_ref(v_e_1539_);
return v_res_1546_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5_spec__8_spec__14___redArg(lean_object* v_x_1547_, lean_object* v_x_1548_){
_start:
{
if (!lean_is_scalar(v_x_1548_))
{
lean_object* v_key_1549_; lean_object* v_value_1550_; lean_object* v_tail_1551_; lean_object* v___x_1553_; uint8_t v_isShared_1554_; uint8_t v_isSharedCheck_1574_; 
v_key_1549_ = lean_ctor_get(v_x_1548_, 0);
v_value_1550_ = lean_ctor_get(v_x_1548_, 1);
v_tail_1551_ = lean_ctor_get(v_x_1548_, 2);
v_isSharedCheck_1574_ = !lean_is_exclusive(v_x_1548_);
if (v_isSharedCheck_1574_ == 0)
{
v___x_1553_ = v_x_1548_;
v_isShared_1554_ = v_isSharedCheck_1574_;
goto v_resetjp_1552_;
}
else
{
lean_inc(v_tail_1551_);
lean_inc(v_value_1550_);
lean_inc(v_key_1549_);
lean_dec(v_x_1548_);
v___x_1553_ = lean_box(0);
v_isShared_1554_ = v_isSharedCheck_1574_;
goto v_resetjp_1552_;
}
v_resetjp_1552_:
{
lean_object* v___x_1555_; uint64_t v___x_1556_; uint64_t v___x_1557_; uint64_t v___x_1558_; uint64_t v_fold_1559_; uint64_t v___x_1560_; uint64_t v___x_1561_; uint64_t v___x_1562_; size_t v___x_1563_; size_t v___x_1564_; size_t v___x_1565_; size_t v___x_1566_; size_t v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1570_; 
v___x_1555_ = lean_array_get_size(v_x_1547_);
v___x_1556_ = l_Lean_instHashableFVarId_hash(v_key_1549_);
v___x_1557_ = 32ULL;
v___x_1558_ = lean_uint64_shift_right(v___x_1556_, v___x_1557_);
v_fold_1559_ = lean_uint64_xor(v___x_1556_, v___x_1558_);
v___x_1560_ = 16ULL;
v___x_1561_ = lean_uint64_shift_right(v_fold_1559_, v___x_1560_);
v___x_1562_ = lean_uint64_xor(v_fold_1559_, v___x_1561_);
v___x_1563_ = lean_uint64_to_usize(v___x_1562_);
v___x_1564_ = lean_usize_of_nat(v___x_1555_);
v___x_1565_ = ((size_t)1ULL);
v___x_1566_ = lean_usize_sub(v___x_1564_, v___x_1565_);
v___x_1567_ = lean_usize_land(v___x_1563_, v___x_1566_);
v___x_1568_ = lean_array_uget_borrowed(v_x_1547_, v___x_1567_);
lean_inc(v___x_1568_);
if (v_isShared_1554_ == 0)
{
lean_ctor_set(v___x_1553_, 2, v___x_1568_);
v___x_1570_ = v___x_1553_;
goto v_reusejp_1569_;
}
else
{
lean_object* v_reuseFailAlloc_1573_; 
v_reuseFailAlloc_1573_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1573_, 0, v_key_1549_);
lean_ctor_set(v_reuseFailAlloc_1573_, 1, v_value_1550_);
lean_ctor_set(v_reuseFailAlloc_1573_, 2, v___x_1568_);
v___x_1570_ = v_reuseFailAlloc_1573_;
goto v_reusejp_1569_;
}
v_reusejp_1569_:
{
lean_object* v___x_1571_; 
v___x_1571_ = lean_array_uset(v_x_1547_, v___x_1567_, v___x_1570_);
v_x_1547_ = v___x_1571_;
v_x_1548_ = v_tail_1551_;
goto _start;
}
}
}
else
{
return v_x_1547_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5_spec__8___redArg(lean_object* v_i_1575_, lean_object* v_source_1576_, lean_object* v_target_1577_){
_start:
{
lean_object* v___x_1578_; uint8_t v___x_1579_; 
v___x_1578_ = lean_array_get_size(v_source_1576_);
v___x_1579_ = lean_nat_dec_lt(v_i_1575_, v___x_1578_);
if (v___x_1579_ == 0)
{
lean_dec_ref(v_source_1576_);
lean_dec(v_i_1575_);
return v_target_1577_;
}
else
{
lean_object* v_xs_1580_; lean_object* v_es_1581_; lean_object* v___x_1582_; lean_object* v_source_1583_; lean_object* v_target_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; 
v_xs_1580_ = lean_ensure_exclusive_array(v_source_1576_);
v_es_1581_ = lean_array_fget_borrowed(v_xs_1580_, v_i_1575_);
v___x_1582_ = lean_box(0);
v_source_1583_ = lean_array_fset_exclusive_no_dec(v_xs_1580_, v_i_1575_, v___x_1582_);
v_target_1584_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5_spec__8_spec__14___redArg(v_target_1577_, v_es_1581_);
v___x_1585_ = lean_unsigned_to_nat(1u);
v___x_1586_ = lean_nat_add(v_i_1575_, v___x_1585_);
lean_dec(v_i_1575_);
v_i_1575_ = v___x_1586_;
v_source_1576_ = v_source_1583_;
v_target_1577_ = v_target_1584_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5___redArg(lean_object* v_data_1588_){
_start:
{
lean_object* v___x_1589_; lean_object* v___x_1590_; lean_object* v_nbuckets_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; lean_object* v___x_1595_; lean_object* v___x_1596_; 
v___x_1589_ = lean_array_get_size(v_data_1588_);
v___x_1590_ = lean_unsigned_to_nat(2u);
v_nbuckets_1591_ = lean_nat_mul(v___x_1589_, v___x_1590_);
v___x_1592_ = lean_unsigned_to_nat(0u);
v___x_1593_ = lean_box(0);
v___x_1594_ = lean_mk_array(v_nbuckets_1591_, v___x_1593_);
v___x_1595_ = lean_array_propagate_mark(v_data_1588_, v___x_1594_);
v___x_1596_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5_spec__8___redArg(v___x_1592_, v_data_1588_, v___x_1595_);
return v___x_1596_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2___redArg(lean_object* v_m_1597_, lean_object* v_a_1598_, lean_object* v_b_1599_){
_start:
{
lean_object* v_size_1600_; lean_object* v_buckets_1601_; lean_object* v___x_1602_; uint64_t v___x_1603_; uint64_t v___x_1604_; uint64_t v___x_1605_; uint64_t v_fold_1606_; uint64_t v___x_1607_; uint64_t v___x_1608_; uint64_t v___x_1609_; size_t v___x_1610_; size_t v___x_1611_; size_t v___x_1612_; size_t v___x_1613_; size_t v___x_1614_; lean_object* v_bkt_1615_; uint8_t v___x_1616_; 
v_size_1600_ = lean_ctor_get(v_m_1597_, 0);
v_buckets_1601_ = lean_ctor_get(v_m_1597_, 1);
v___x_1602_ = lean_array_get_size(v_buckets_1601_);
v___x_1603_ = l_Lean_instHashableFVarId_hash(v_a_1598_);
v___x_1604_ = 32ULL;
v___x_1605_ = lean_uint64_shift_right(v___x_1603_, v___x_1604_);
v_fold_1606_ = lean_uint64_xor(v___x_1603_, v___x_1605_);
v___x_1607_ = 16ULL;
v___x_1608_ = lean_uint64_shift_right(v_fold_1606_, v___x_1607_);
v___x_1609_ = lean_uint64_xor(v_fold_1606_, v___x_1608_);
v___x_1610_ = lean_uint64_to_usize(v___x_1609_);
v___x_1611_ = lean_usize_of_nat(v___x_1602_);
v___x_1612_ = ((size_t)1ULL);
v___x_1613_ = lean_usize_sub(v___x_1611_, v___x_1612_);
v___x_1614_ = lean_usize_land(v___x_1610_, v___x_1613_);
v_bkt_1615_ = lean_array_uget_borrowed(v_buckets_1601_, v___x_1614_);
v___x_1616_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__0___redArg(v_a_1598_, v_bkt_1615_);
if (v___x_1616_ == 0)
{
lean_object* v___x_1618_; uint8_t v_isShared_1619_; uint8_t v_isSharedCheck_1637_; 
lean_inc_ref(v_buckets_1601_);
lean_inc(v_size_1600_);
v_isSharedCheck_1637_ = !lean_is_exclusive(v_m_1597_);
if (v_isSharedCheck_1637_ == 0)
{
lean_object* v_unused_1638_; lean_object* v_unused_1639_; 
v_unused_1638_ = lean_ctor_get(v_m_1597_, 1);
lean_dec(v_unused_1638_);
v_unused_1639_ = lean_ctor_get(v_m_1597_, 0);
lean_dec(v_unused_1639_);
v___x_1618_ = v_m_1597_;
v_isShared_1619_ = v_isSharedCheck_1637_;
goto v_resetjp_1617_;
}
else
{
lean_dec(v_m_1597_);
v___x_1618_ = lean_box(0);
v_isShared_1619_ = v_isSharedCheck_1637_;
goto v_resetjp_1617_;
}
v_resetjp_1617_:
{
lean_object* v___x_1620_; lean_object* v_size_x27_1621_; lean_object* v___x_1622_; lean_object* v_buckets_x27_1623_; lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; uint8_t v___x_1629_; 
v___x_1620_ = lean_unsigned_to_nat(1u);
v_size_x27_1621_ = lean_nat_add(v_size_1600_, v___x_1620_);
lean_dec(v_size_1600_);
lean_inc(v_bkt_1615_);
v___x_1622_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1622_, 0, v_a_1598_);
lean_ctor_set(v___x_1622_, 1, v_b_1599_);
lean_ctor_set(v___x_1622_, 2, v_bkt_1615_);
v_buckets_x27_1623_ = lean_array_uset(v_buckets_1601_, v___x_1614_, v___x_1622_);
v___x_1624_ = lean_unsigned_to_nat(4u);
v___x_1625_ = lean_nat_mul(v_size_x27_1621_, v___x_1624_);
v___x_1626_ = lean_unsigned_to_nat(3u);
v___x_1627_ = lean_nat_div(v___x_1625_, v___x_1626_);
lean_dec(v___x_1625_);
v___x_1628_ = lean_array_get_size(v_buckets_x27_1623_);
v___x_1629_ = lean_nat_dec_le(v___x_1627_, v___x_1628_);
lean_dec(v___x_1627_);
if (v___x_1629_ == 0)
{
lean_object* v_val_1630_; lean_object* v___x_1632_; 
v_val_1630_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5___redArg(v_buckets_x27_1623_);
if (v_isShared_1619_ == 0)
{
lean_ctor_set(v___x_1618_, 1, v_val_1630_);
lean_ctor_set(v___x_1618_, 0, v_size_x27_1621_);
v___x_1632_ = v___x_1618_;
goto v_reusejp_1631_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v_size_x27_1621_);
lean_ctor_set(v_reuseFailAlloc_1633_, 1, v_val_1630_);
v___x_1632_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1631_;
}
v_reusejp_1631_:
{
return v___x_1632_;
}
}
else
{
lean_object* v___x_1635_; 
if (v_isShared_1619_ == 0)
{
lean_ctor_set(v___x_1618_, 1, v_buckets_x27_1623_);
lean_ctor_set(v___x_1618_, 0, v_size_x27_1621_);
v___x_1635_ = v___x_1618_;
goto v_reusejp_1634_;
}
else
{
lean_object* v_reuseFailAlloc_1636_; 
v_reuseFailAlloc_1636_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1636_, 0, v_size_x27_1621_);
lean_ctor_set(v_reuseFailAlloc_1636_, 1, v_buckets_x27_1623_);
v___x_1635_ = v_reuseFailAlloc_1636_;
goto v_reusejp_1634_;
}
v_reusejp_1634_:
{
return v___x_1635_;
}
}
}
}
else
{
lean_dec(v_b_1599_);
lean_dec(v_a_1598_);
return v_m_1597_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14(lean_object* v_as_1642_, size_t v_sz_1643_, size_t v_i_1644_, lean_object* v_b_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_){
_start:
{
uint8_t v___x_1651_; 
v___x_1651_ = lean_usize_dec_lt(v_i_1644_, v_sz_1643_);
if (v___x_1651_ == 0)
{
uint8_t v_tag_1652_; 
v_tag_1652_ = 0;
struct lean_results_1 _res = {v_b_1645_, v_tag_1652_};
return _res;
}
else
{
lean_object* v_snd_1653_; lean_object* v___x_1655_; uint8_t v_isShared_1656_; uint8_t v_isSharedCheck_1695_; 
v_snd_1653_ = lean_ctor_get(v_b_1645_, 1);
v_isSharedCheck_1695_ = !lean_is_exclusive(v_b_1645_);
if (v_isSharedCheck_1695_ == 0)
{
lean_object* v_unused_1696_; 
v_unused_1696_ = lean_ctor_get(v_b_1645_, 0);
lean_dec(v_unused_1696_);
v___x_1655_ = v_b_1645_;
v_isShared_1656_ = v_isSharedCheck_1695_;
goto v_resetjp_1654_;
}
else
{
lean_inc(v_snd_1653_);
lean_dec(v_b_1645_);
v___x_1655_ = lean_box(0);
v_isShared_1656_ = v_isSharedCheck_1695_;
goto v_resetjp_1654_;
}
v_resetjp_1654_:
{
lean_object* v___x_1657_; lean_object* v_a_1659_; lean_object* v_a_1667_; 
v___x_1657_ = lean_box(0);
v_a_1667_ = lean_array_uget_borrowed(v_as_1642_, v_i_1644_);
if (!lean_is_scalar(v_a_1667_))
{
lean_object* v_val_1668_; uint8_t v___x_1669_; 
v_val_1668_ = lean_ctor_get(v_a_1667_, 0);
v___x_1669_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1668_);
if (v___x_1669_ == 0)
{
lean_object* v___f_1670_; lean_object* v___f_1671_; lean_object* v___x_1672_; lean_object* v_candidates_1674_; lean_object* v___y_1675_; lean_object* v___y_1676_; lean_object* v___y_1677_; lean_object* v___y_1678_; lean_object* v___y_1687_; uint8_t v___y_1688_; 
v___f_1670_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___closed__0));
v___f_1671_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___closed__1));
v___x_1672_ = l_Lean_LocalDecl_type(v_val_1668_);
lean_inc_ref(v___x_1672_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2(v___f_1670_, v___f_1671_, v___x_1669_, v___x_1672_, v_snd_1653_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_);
v___y_1687_ = _res.v0;
v___y_1688_ = _res.v1;
}
if (v___y_1688_ == 0)
{
lean_object* v___x_1689_; 
v___x_1689_ = l_Lean_LocalDecl_value_x3f(v_val_1668_, v___x_1669_);
if (!lean_is_scalar(v___x_1689_))
{
lean_object* v_val_1690_; lean_object* v___y_1691_; uint8_t v___y_1692_; 
v_val_1690_ = lean_ctor_get(v___x_1689_, 0);
lean_inc(v_val_1690_);
lean_dec_ref_known(v___x_1689_, 1);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2(v___f_1670_, v___f_1671_, v___x_1669_, v_val_1690_, v___y_1687_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_);
v___y_1691_ = _res.v0;
v___y_1692_ = _res.v1;
}
if (v___y_1692_ == 0)
{
v_candidates_1674_ = v___y_1691_;
v___y_1675_ = v___y_1646_;
v___y_1676_ = v___y_1647_;
v___y_1677_ = v___y_1648_;
v___y_1678_ = v___y_1649_;
goto v___jp_1673_;
}
else
{
uint8_t v_tag_1693_; 
lean_dec_ref(v___x_1672_);
lean_del_object(v___x_1655_);
v_tag_1693_ = 1;
struct lean_results_1 _res = {v___y_1691_, v_tag_1693_};
return _res;
}
}
else
{
v_candidates_1674_ = v___y_1687_;
v___y_1675_ = v___y_1646_;
v___y_1676_ = v___y_1647_;
v___y_1677_ = v___y_1648_;
v___y_1678_ = v___y_1649_;
goto v___jp_1673_;
}
}
else
{
uint8_t v_tag_1694_; 
lean_dec_ref(v___x_1672_);
lean_del_object(v___x_1655_);
v_tag_1694_ = 1;
struct lean_results_1 _res = {v___y_1687_, v_tag_1694_};
return _res;
}
v___jp_1673_:
{
lean_object* v___y_1679_; uint8_t v___y_1680_; 
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_1672_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_);
v___y_1679_ = _res.v0;
v___y_1680_ = _res.v1;
}
if (v___y_1680_ == 0)
{
uint8_t v___x_1681_; 
v___x_1681_ = lean_unbox(v___y_1679_);
lean_dec(v___y_1679_);
if (v___x_1681_ == 0)
{
v_a_1659_ = v_candidates_1674_;
goto v___jp_1658_;
}
else
{
uint8_t v___x_1682_; 
v___x_1682_ = l_Lean_LocalDecl_hasValue(v_val_1668_, v___x_1669_);
if (v___x_1682_ == 0)
{
lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; 
v___x_1683_ = l_Lean_LocalDecl_fvarId(v_val_1668_);
v___x_1684_ = lean_box(0);
v___x_1685_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2___redArg(v_candidates_1674_, v___x_1683_, v___x_1684_);
v_a_1659_ = v___x_1685_;
goto v___jp_1658_;
}
else
{
v_a_1659_ = v_candidates_1674_;
goto v___jp_1658_;
}
}
}
else
{
uint8_t v_tag_1686_; 
lean_dec_ref(v_candidates_1674_);
lean_del_object(v___x_1655_);
v_tag_1686_ = 1;
struct lean_results_1 _res = {v___y_1679_, v_tag_1686_};
return _res;
}
}
}
else
{
v_a_1659_ = v_snd_1653_;
goto v___jp_1658_;
}
}
else
{
v_a_1659_ = v_snd_1653_;
goto v___jp_1658_;
}
v___jp_1658_:
{
lean_object* v___x_1661_; 
if (v_isShared_1656_ == 0)
{
lean_ctor_set(v___x_1655_, 1, v_a_1659_);
lean_ctor_set(v___x_1655_, 0, v___x_1657_);
v___x_1661_ = v___x_1655_;
goto v_reusejp_1660_;
}
else
{
lean_object* v_reuseFailAlloc_1666_; 
v_reuseFailAlloc_1666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1666_, 0, v___x_1657_);
lean_ctor_set(v_reuseFailAlloc_1666_, 1, v_a_1659_);
v___x_1661_ = v_reuseFailAlloc_1666_;
goto v_reusejp_1660_;
}
v_reusejp_1660_:
{
size_t v___x_1662_; size_t v___x_1663_; 
v___x_1662_ = ((size_t)1ULL);
v___x_1663_ = lean_usize_add(v_i_1644_, v___x_1662_);
v_i_1644_ = v___x_1663_;
v_b_1645_ = v___x_1661_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___boxed(lean_object* v_as_1697_, lean_object* v_sz_1698_, lean_object* v_i_1699_, lean_object* v_b_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_){
_start:
{
size_t v_sz_boxed_1706_; size_t v_i_boxed_1707_; lean_object* v_res_1708_; 
v_sz_boxed_1706_ = lean_unbox_usize(v_sz_1698_);
lean_dec(v_sz_1698_);
v_i_boxed_1707_ = lean_unbox_usize(v_i_1699_);
lean_dec(v_i_1699_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14(v_as_1697_, v_sz_boxed_1706_, v_i_boxed_1707_, v_b_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_);
v_res_1708_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1708_, 0, _res.v0);
}
lean_dec(v___y_1704_);
lean_dec_ref(v___y_1703_);
lean_dec(v___y_1702_);
lean_dec_ref(v___y_1701_);
lean_dec_ref(v_as_1697_);
return v_res_1708_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8(lean_object* v_as_1709_, size_t v_sz_1710_, size_t v_i_1711_, lean_object* v_b_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_){
_start:
{
uint8_t v___x_1718_; 
v___x_1718_ = lean_usize_dec_lt(v_i_1711_, v_sz_1710_);
if (v___x_1718_ == 0)
{
uint8_t v_tag_1719_; 
v_tag_1719_ = 0;
struct lean_results_1 _res = {v_b_1712_, v_tag_1719_};
return _res;
}
else
{
lean_object* v_snd_1720_; lean_object* v___x_1722_; uint8_t v_isShared_1723_; uint8_t v_isSharedCheck_1762_; 
v_snd_1720_ = lean_ctor_get(v_b_1712_, 1);
v_isSharedCheck_1762_ = !lean_is_exclusive(v_b_1712_);
if (v_isSharedCheck_1762_ == 0)
{
lean_object* v_unused_1763_; 
v_unused_1763_ = lean_ctor_get(v_b_1712_, 0);
lean_dec(v_unused_1763_);
v___x_1722_ = v_b_1712_;
v_isShared_1723_ = v_isSharedCheck_1762_;
goto v_resetjp_1721_;
}
else
{
lean_inc(v_snd_1720_);
lean_dec(v_b_1712_);
v___x_1722_ = lean_box(0);
v_isShared_1723_ = v_isSharedCheck_1762_;
goto v_resetjp_1721_;
}
v_resetjp_1721_:
{
lean_object* v___x_1724_; lean_object* v_a_1726_; lean_object* v_a_1734_; 
v___x_1724_ = lean_box(0);
v_a_1734_ = lean_array_uget_borrowed(v_as_1709_, v_i_1711_);
if (!lean_is_scalar(v_a_1734_))
{
lean_object* v_val_1735_; uint8_t v___x_1736_; 
v_val_1735_ = lean_ctor_get(v_a_1734_, 0);
v___x_1736_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1735_);
if (v___x_1736_ == 0)
{
lean_object* v___f_1737_; lean_object* v___f_1738_; lean_object* v___x_1739_; lean_object* v_candidates_1741_; lean_object* v___y_1742_; lean_object* v___y_1743_; lean_object* v___y_1744_; lean_object* v___y_1745_; lean_object* v___y_1754_; uint8_t v___y_1755_; 
v___f_1737_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___closed__0));
v___f_1738_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___closed__1));
v___x_1739_ = l_Lean_LocalDecl_type(v_val_1735_);
lean_inc_ref(v___x_1739_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2(v___f_1737_, v___f_1738_, v___x_1736_, v___x_1739_, v_snd_1720_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_);
v___y_1754_ = _res.v0;
v___y_1755_ = _res.v1;
}
if (v___y_1755_ == 0)
{
lean_object* v___x_1756_; 
v___x_1756_ = l_Lean_LocalDecl_value_x3f(v_val_1735_, v___x_1736_);
if (!lean_is_scalar(v___x_1756_))
{
lean_object* v_val_1757_; lean_object* v___y_1758_; uint8_t v___y_1759_; 
v_val_1757_ = lean_ctor_get(v___x_1756_, 0);
lean_inc(v_val_1757_);
lean_dec_ref_known(v___x_1756_, 1);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2(v___f_1737_, v___f_1738_, v___x_1736_, v_val_1757_, v___y_1754_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_);
v___y_1758_ = _res.v0;
v___y_1759_ = _res.v1;
}
if (v___y_1759_ == 0)
{
v_candidates_1741_ = v___y_1758_;
v___y_1742_ = v___y_1713_;
v___y_1743_ = v___y_1714_;
v___y_1744_ = v___y_1715_;
v___y_1745_ = v___y_1716_;
goto v___jp_1740_;
}
else
{
uint8_t v_tag_1760_; 
lean_dec_ref(v___x_1739_);
lean_del_object(v___x_1722_);
v_tag_1760_ = 1;
struct lean_results_1 _res = {v___y_1758_, v_tag_1760_};
return _res;
}
}
else
{
v_candidates_1741_ = v___y_1754_;
v___y_1742_ = v___y_1713_;
v___y_1743_ = v___y_1714_;
v___y_1744_ = v___y_1715_;
v___y_1745_ = v___y_1716_;
goto v___jp_1740_;
}
}
else
{
uint8_t v_tag_1761_; 
lean_dec_ref(v___x_1739_);
lean_del_object(v___x_1722_);
v_tag_1761_ = 1;
struct lean_results_1 _res = {v___y_1754_, v_tag_1761_};
return _res;
}
v___jp_1740_:
{
lean_object* v___y_1746_; uint8_t v___y_1747_; 
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_1739_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_);
v___y_1746_ = _res.v0;
v___y_1747_ = _res.v1;
}
if (v___y_1747_ == 0)
{
uint8_t v___x_1748_; 
v___x_1748_ = lean_unbox(v___y_1746_);
lean_dec(v___y_1746_);
if (v___x_1748_ == 0)
{
v_a_1726_ = v_candidates_1741_;
goto v___jp_1725_;
}
else
{
uint8_t v___x_1749_; 
v___x_1749_ = l_Lean_LocalDecl_hasValue(v_val_1735_, v___x_1736_);
if (v___x_1749_ == 0)
{
lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; 
v___x_1750_ = l_Lean_LocalDecl_fvarId(v_val_1735_);
v___x_1751_ = lean_box(0);
v___x_1752_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2___redArg(v_candidates_1741_, v___x_1750_, v___x_1751_);
v_a_1726_ = v___x_1752_;
goto v___jp_1725_;
}
else
{
v_a_1726_ = v_candidates_1741_;
goto v___jp_1725_;
}
}
}
else
{
uint8_t v_tag_1753_; 
lean_dec_ref(v_candidates_1741_);
lean_del_object(v___x_1722_);
v_tag_1753_ = 1;
struct lean_results_1 _res = {v___y_1746_, v_tag_1753_};
return _res;
}
}
}
else
{
v_a_1726_ = v_snd_1720_;
goto v___jp_1725_;
}
}
else
{
v_a_1726_ = v_snd_1720_;
goto v___jp_1725_;
}
v___jp_1725_:
{
lean_object* v___x_1728_; 
if (v_isShared_1723_ == 0)
{
lean_ctor_set(v___x_1722_, 1, v_a_1726_);
lean_ctor_set(v___x_1722_, 0, v___x_1724_);
v___x_1728_ = v___x_1722_;
goto v_reusejp_1727_;
}
else
{
lean_object* v_reuseFailAlloc_1733_; 
v_reuseFailAlloc_1733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1733_, 0, v___x_1724_);
lean_ctor_set(v_reuseFailAlloc_1733_, 1, v_a_1726_);
v___x_1728_ = v_reuseFailAlloc_1733_;
goto v_reusejp_1727_;
}
v_reusejp_1727_:
{
size_t v___x_1729_; size_t v___x_1730_; 
v___x_1729_ = ((size_t)1ULL);
v___x_1730_ = lean_usize_add(v_i_1711_, v___x_1729_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14(v_as_1709_, v_sz_1710_, v___x_1730_, v___x_1728_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___boxed(lean_object* v_as_1764_, lean_object* v_sz_1765_, lean_object* v_i_1766_, lean_object* v_b_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_){
_start:
{
size_t v_sz_boxed_1773_; size_t v_i_boxed_1774_; lean_object* v_res_1775_; 
v_sz_boxed_1773_ = lean_unbox_usize(v_sz_1765_);
lean_dec(v_sz_1765_);
v_i_boxed_1774_ = lean_unbox_usize(v_i_1766_);
lean_dec(v_i_1766_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8(v_as_1764_, v_sz_boxed_1773_, v_i_boxed_1774_, v_b_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_);
v_res_1775_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1775_, 0, _res.v0);
}
lean_dec(v___y_1771_);
lean_dec_ref(v___y_1770_);
lean_dec(v___y_1769_);
lean_dec_ref(v___y_1768_);
lean_dec_ref(v_as_1764_);
return v_res_1775_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__12_spec__18(lean_object* v_as_1776_, size_t v_sz_1777_, size_t v_i_1778_, lean_object* v_b_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_){
_start:
{
uint8_t v___x_1785_; 
v___x_1785_ = lean_usize_dec_lt(v_i_1778_, v_sz_1777_);
if (v___x_1785_ == 0)
{
uint8_t v_tag_1786_; 
v_tag_1786_ = 0;
struct lean_results_1 _res = {v_b_1779_, v_tag_1786_};
return _res;
}
else
{
lean_object* v_snd_1787_; lean_object* v___x_1789_; uint8_t v_isShared_1790_; uint8_t v_isSharedCheck_1829_; 
v_snd_1787_ = lean_ctor_get(v_b_1779_, 1);
v_isSharedCheck_1829_ = !lean_is_exclusive(v_b_1779_);
if (v_isSharedCheck_1829_ == 0)
{
lean_object* v_unused_1830_; 
v_unused_1830_ = lean_ctor_get(v_b_1779_, 0);
lean_dec(v_unused_1830_);
v___x_1789_ = v_b_1779_;
v_isShared_1790_ = v_isSharedCheck_1829_;
goto v_resetjp_1788_;
}
else
{
lean_inc(v_snd_1787_);
lean_dec(v_b_1779_);
v___x_1789_ = lean_box(0);
v_isShared_1790_ = v_isSharedCheck_1829_;
goto v_resetjp_1788_;
}
v_resetjp_1788_:
{
lean_object* v___x_1791_; lean_object* v_a_1793_; lean_object* v_a_1801_; 
v___x_1791_ = lean_box(0);
v_a_1801_ = lean_array_uget_borrowed(v_as_1776_, v_i_1778_);
if (!lean_is_scalar(v_a_1801_))
{
lean_object* v_val_1802_; uint8_t v___x_1803_; 
v_val_1802_ = lean_ctor_get(v_a_1801_, 0);
v___x_1803_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1802_);
if (v___x_1803_ == 0)
{
lean_object* v___f_1804_; lean_object* v___f_1805_; lean_object* v___x_1806_; lean_object* v_candidates_1808_; lean_object* v___y_1809_; lean_object* v___y_1810_; lean_object* v___y_1811_; lean_object* v___y_1812_; lean_object* v___y_1821_; uint8_t v___y_1822_; 
v___f_1804_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___closed__0));
v___f_1805_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___closed__1));
v___x_1806_ = l_Lean_LocalDecl_type(v_val_1802_);
lean_inc_ref(v___x_1806_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2(v___f_1804_, v___f_1805_, v___x_1803_, v___x_1806_, v_snd_1787_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_);
v___y_1821_ = _res.v0;
v___y_1822_ = _res.v1;
}
if (v___y_1822_ == 0)
{
lean_object* v___x_1823_; 
v___x_1823_ = l_Lean_LocalDecl_value_x3f(v_val_1802_, v___x_1803_);
if (!lean_is_scalar(v___x_1823_))
{
lean_object* v_val_1824_; lean_object* v___y_1825_; uint8_t v___y_1826_; 
v_val_1824_ = lean_ctor_get(v___x_1823_, 0);
lean_inc(v_val_1824_);
lean_dec_ref_known(v___x_1823_, 1);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2(v___f_1804_, v___f_1805_, v___x_1803_, v_val_1824_, v___y_1821_, v___y_1780_, v___y_1781_, v___y_1782_, v___y_1783_);
v___y_1825_ = _res.v0;
v___y_1826_ = _res.v1;
}
if (v___y_1826_ == 0)
{
v_candidates_1808_ = v___y_1825_;
v___y_1809_ = v___y_1780_;
v___y_1810_ = v___y_1781_;
v___y_1811_ = v___y_1782_;
v___y_1812_ = v___y_1783_;
goto v___jp_1807_;
}
else
{
uint8_t v_tag_1827_; 
lean_dec_ref(v___x_1806_);
lean_del_object(v___x_1789_);
v_tag_1827_ = 1;
struct lean_results_1 _res = {v___y_1825_, v_tag_1827_};
return _res;
}
}
else
{
v_candidates_1808_ = v___y_1821_;
v___y_1809_ = v___y_1780_;
v___y_1810_ = v___y_1781_;
v___y_1811_ = v___y_1782_;
v___y_1812_ = v___y_1783_;
goto v___jp_1807_;
}
}
else
{
uint8_t v_tag_1828_; 
lean_dec_ref(v___x_1806_);
lean_del_object(v___x_1789_);
v_tag_1828_ = 1;
struct lean_results_1 _res = {v___y_1821_, v_tag_1828_};
return _res;
}
v___jp_1807_:
{
lean_object* v___y_1813_; uint8_t v___y_1814_; 
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_1806_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_);
v___y_1813_ = _res.v0;
v___y_1814_ = _res.v1;
}
if (v___y_1814_ == 0)
{
uint8_t v___x_1815_; 
v___x_1815_ = lean_unbox(v___y_1813_);
lean_dec(v___y_1813_);
if (v___x_1815_ == 0)
{
v_a_1793_ = v_candidates_1808_;
goto v___jp_1792_;
}
else
{
uint8_t v___x_1816_; 
v___x_1816_ = l_Lean_LocalDecl_hasValue(v_val_1802_, v___x_1803_);
if (v___x_1816_ == 0)
{
lean_object* v___x_1817_; lean_object* v___x_1818_; lean_object* v___x_1819_; 
v___x_1817_ = l_Lean_LocalDecl_fvarId(v_val_1802_);
v___x_1818_ = lean_box(0);
v___x_1819_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2___redArg(v_candidates_1808_, v___x_1817_, v___x_1818_);
v_a_1793_ = v___x_1819_;
goto v___jp_1792_;
}
else
{
v_a_1793_ = v_candidates_1808_;
goto v___jp_1792_;
}
}
}
else
{
uint8_t v_tag_1820_; 
lean_dec_ref(v_candidates_1808_);
lean_del_object(v___x_1789_);
v_tag_1820_ = 1;
struct lean_results_1 _res = {v___y_1813_, v_tag_1820_};
return _res;
}
}
}
else
{
v_a_1793_ = v_snd_1787_;
goto v___jp_1792_;
}
}
else
{
v_a_1793_ = v_snd_1787_;
goto v___jp_1792_;
}
v___jp_1792_:
{
lean_object* v___x_1795_; 
if (v_isShared_1790_ == 0)
{
lean_ctor_set(v___x_1789_, 1, v_a_1793_);
lean_ctor_set(v___x_1789_, 0, v___x_1791_);
v___x_1795_ = v___x_1789_;
goto v_reusejp_1794_;
}
else
{
lean_object* v_reuseFailAlloc_1800_; 
v_reuseFailAlloc_1800_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1800_, 0, v___x_1791_);
lean_ctor_set(v_reuseFailAlloc_1800_, 1, v_a_1793_);
v___x_1795_ = v_reuseFailAlloc_1800_;
goto v_reusejp_1794_;
}
v_reusejp_1794_:
{
size_t v___x_1796_; size_t v___x_1797_; 
v___x_1796_ = ((size_t)1ULL);
v___x_1797_ = lean_usize_add(v_i_1778_, v___x_1796_);
v_i_1778_ = v___x_1797_;
v_b_1779_ = v___x_1795_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__12_spec__18___boxed(lean_object* v_as_1831_, lean_object* v_sz_1832_, lean_object* v_i_1833_, lean_object* v_b_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_){
_start:
{
size_t v_sz_boxed_1840_; size_t v_i_boxed_1841_; lean_object* v_res_1842_; 
v_sz_boxed_1840_ = lean_unbox_usize(v_sz_1832_);
lean_dec(v_sz_1832_);
v_i_boxed_1841_ = lean_unbox_usize(v_i_1833_);
lean_dec(v_i_1833_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__12_spec__18(v_as_1831_, v_sz_boxed_1840_, v_i_boxed_1841_, v_b_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_);
v_res_1842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1842_, 0, _res.v0);
}
lean_dec(v___y_1838_);
lean_dec_ref(v___y_1837_);
lean_dec(v___y_1836_);
lean_dec_ref(v___y_1835_);
lean_dec_ref(v_as_1831_);
return v_res_1842_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__12(lean_object* v_as_1843_, size_t v_sz_1844_, size_t v_i_1845_, lean_object* v_b_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_){
_start:
{
uint8_t v___x_1852_; 
v___x_1852_ = lean_usize_dec_lt(v_i_1845_, v_sz_1844_);
if (v___x_1852_ == 0)
{
uint8_t v_tag_1853_; 
v_tag_1853_ = 0;
struct lean_results_1 _res = {v_b_1846_, v_tag_1853_};
return _res;
}
else
{
lean_object* v_snd_1854_; lean_object* v___x_1856_; uint8_t v_isShared_1857_; uint8_t v_isSharedCheck_1896_; 
v_snd_1854_ = lean_ctor_get(v_b_1846_, 1);
v_isSharedCheck_1896_ = !lean_is_exclusive(v_b_1846_);
if (v_isSharedCheck_1896_ == 0)
{
lean_object* v_unused_1897_; 
v_unused_1897_ = lean_ctor_get(v_b_1846_, 0);
lean_dec(v_unused_1897_);
v___x_1856_ = v_b_1846_;
v_isShared_1857_ = v_isSharedCheck_1896_;
goto v_resetjp_1855_;
}
else
{
lean_inc(v_snd_1854_);
lean_dec(v_b_1846_);
v___x_1856_ = lean_box(0);
v_isShared_1857_ = v_isSharedCheck_1896_;
goto v_resetjp_1855_;
}
v_resetjp_1855_:
{
lean_object* v___x_1858_; lean_object* v_a_1860_; lean_object* v_a_1868_; 
v___x_1858_ = lean_box(0);
v_a_1868_ = lean_array_uget_borrowed(v_as_1843_, v_i_1845_);
if (!lean_is_scalar(v_a_1868_))
{
lean_object* v_val_1869_; uint8_t v___x_1870_; 
v_val_1869_ = lean_ctor_get(v_a_1868_, 0);
v___x_1870_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1869_);
if (v___x_1870_ == 0)
{
lean_object* v___f_1871_; lean_object* v___f_1872_; lean_object* v___x_1873_; lean_object* v_candidates_1875_; lean_object* v___y_1876_; lean_object* v___y_1877_; lean_object* v___y_1878_; lean_object* v___y_1879_; lean_object* v___y_1888_; uint8_t v___y_1889_; 
v___f_1871_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___closed__0));
v___f_1872_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8_spec__14___closed__1));
v___x_1873_ = l_Lean_LocalDecl_type(v_val_1869_);
lean_inc_ref(v___x_1873_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2(v___f_1871_, v___f_1872_, v___x_1870_, v___x_1873_, v_snd_1854_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_);
v___y_1888_ = _res.v0;
v___y_1889_ = _res.v1;
}
if (v___y_1889_ == 0)
{
lean_object* v___x_1890_; 
v___x_1890_ = l_Lean_LocalDecl_value_x3f(v_val_1869_, v___x_1870_);
if (!lean_is_scalar(v___x_1890_))
{
lean_object* v_val_1891_; lean_object* v___y_1892_; uint8_t v___y_1893_; 
v_val_1891_ = lean_ctor_get(v___x_1890_, 0);
lean_inc(v_val_1891_);
lean_dec_ref_known(v___x_1890_, 1);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2(v___f_1871_, v___f_1872_, v___x_1870_, v_val_1891_, v___y_1888_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_);
v___y_1892_ = _res.v0;
v___y_1893_ = _res.v1;
}
if (v___y_1893_ == 0)
{
v_candidates_1875_ = v___y_1892_;
v___y_1876_ = v___y_1847_;
v___y_1877_ = v___y_1848_;
v___y_1878_ = v___y_1849_;
v___y_1879_ = v___y_1850_;
goto v___jp_1874_;
}
else
{
uint8_t v_tag_1894_; 
lean_dec_ref(v___x_1873_);
lean_del_object(v___x_1856_);
v_tag_1894_ = 1;
struct lean_results_1 _res = {v___y_1892_, v_tag_1894_};
return _res;
}
}
else
{
v_candidates_1875_ = v___y_1888_;
v___y_1876_ = v___y_1847_;
v___y_1877_ = v___y_1848_;
v___y_1878_ = v___y_1849_;
v___y_1879_ = v___y_1850_;
goto v___jp_1874_;
}
}
else
{
uint8_t v_tag_1895_; 
lean_dec_ref(v___x_1873_);
lean_del_object(v___x_1856_);
v_tag_1895_ = 1;
struct lean_results_1 _res = {v___y_1888_, v_tag_1895_};
return _res;
}
v___jp_1874_:
{
lean_object* v___y_1880_; uint8_t v___y_1881_; 
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_1873_, v___y_1876_, v___y_1877_, v___y_1878_, v___y_1879_);
v___y_1880_ = _res.v0;
v___y_1881_ = _res.v1;
}
if (v___y_1881_ == 0)
{
uint8_t v___x_1882_; 
v___x_1882_ = lean_unbox(v___y_1880_);
lean_dec(v___y_1880_);
if (v___x_1882_ == 0)
{
v_a_1860_ = v_candidates_1875_;
goto v___jp_1859_;
}
else
{
uint8_t v___x_1883_; 
v___x_1883_ = l_Lean_LocalDecl_hasValue(v_val_1869_, v___x_1870_);
if (v___x_1883_ == 0)
{
lean_object* v___x_1884_; lean_object* v___x_1885_; lean_object* v___x_1886_; 
v___x_1884_ = l_Lean_LocalDecl_fvarId(v_val_1869_);
v___x_1885_ = lean_box(0);
v___x_1886_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2___redArg(v_candidates_1875_, v___x_1884_, v___x_1885_);
v_a_1860_ = v___x_1886_;
goto v___jp_1859_;
}
else
{
v_a_1860_ = v_candidates_1875_;
goto v___jp_1859_;
}
}
}
else
{
uint8_t v_tag_1887_; 
lean_dec_ref(v_candidates_1875_);
lean_del_object(v___x_1856_);
v_tag_1887_ = 1;
struct lean_results_1 _res = {v___y_1880_, v_tag_1887_};
return _res;
}
}
}
else
{
v_a_1860_ = v_snd_1854_;
goto v___jp_1859_;
}
}
else
{
v_a_1860_ = v_snd_1854_;
goto v___jp_1859_;
}
v___jp_1859_:
{
lean_object* v___x_1862_; 
if (v_isShared_1857_ == 0)
{
lean_ctor_set(v___x_1856_, 1, v_a_1860_);
lean_ctor_set(v___x_1856_, 0, v___x_1858_);
v___x_1862_ = v___x_1856_;
goto v_reusejp_1861_;
}
else
{
lean_object* v_reuseFailAlloc_1867_; 
v_reuseFailAlloc_1867_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1867_, 0, v___x_1858_);
lean_ctor_set(v_reuseFailAlloc_1867_, 1, v_a_1860_);
v___x_1862_ = v_reuseFailAlloc_1867_;
goto v_reusejp_1861_;
}
v_reusejp_1861_:
{
size_t v___x_1863_; size_t v___x_1864_; 
v___x_1863_ = ((size_t)1ULL);
v___x_1864_ = lean_usize_add(v_i_1845_, v___x_1863_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__12_spec__18(v_as_1843_, v_sz_1844_, v___x_1864_, v___x_1862_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__12___boxed(lean_object* v_as_1898_, lean_object* v_sz_1899_, lean_object* v_i_1900_, lean_object* v_b_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_){
_start:
{
size_t v_sz_boxed_1907_; size_t v_i_boxed_1908_; lean_object* v_res_1909_; 
v_sz_boxed_1907_ = lean_unbox_usize(v_sz_1899_);
lean_dec(v_sz_1899_);
v_i_boxed_1908_ = lean_unbox_usize(v_i_1900_);
lean_dec(v_i_1900_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__12(v_as_1898_, v_sz_boxed_1907_, v_i_boxed_1908_, v_b_1901_, v___y_1902_, v___y_1903_, v___y_1904_, v___y_1905_);
v_res_1909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1909_, 0, _res.v0);
}
lean_dec(v___y_1905_);
lean_dec_ref(v___y_1904_);
lean_dec(v___y_1903_);
lean_dec_ref(v___y_1902_);
lean_dec_ref(v_as_1898_);
return v_res_1909_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7(lean_object* v_init_1910_, lean_object* v_n_1911_, lean_object* v_b_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_){
_start:
{
if (lean_ptr_tag(v_n_1911_) == 0)
{
lean_object* v_cs_1918_; lean_object* v___x_1919_; lean_object* v___x_1920_; size_t v_sz_1921_; size_t v___x_1922_; lean_object* v___y_1923_; uint8_t v___y_1924_; 
v_cs_1918_ = lean_ctor_get(v_n_1911_, 0);
v___x_1919_ = lean_box(0);
v___x_1920_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1920_, 0, v___x_1919_);
lean_ctor_set(v___x_1920_, 1, v_b_1912_);
v_sz_1921_ = lean_array_size(v_cs_1918_);
v___x_1922_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__11(v_init_1910_, v_cs_1918_, v_sz_1921_, v___x_1922_, v___x_1920_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_);
v___y_1923_ = _res.v0;
v___y_1924_ = _res.v1;
}
if (v___y_1924_ == 0)
{
lean_object* v_fst_1925_; 
v_fst_1925_ = lean_ctor_get(v___y_1923_, 0);
if (!lean_is_scalar(v_fst_1925_))
{
lean_object* v_val_1929_; uint8_t v_tag_1930_; 
lean_inc_ref(v_fst_1925_);
lean_dec(v___y_1923_);
v_val_1929_ = lean_ctor_get(v_fst_1925_, 0);
lean_inc(v_val_1929_);
lean_dec_ref_known(v_fst_1925_, 1);
v_tag_1930_ = 0;
struct lean_results_1 _res = {v_val_1929_, v_tag_1930_};
return _res;
}
else
{
lean_object* v_snd_1926_; lean_object* v___x_1927_; uint8_t v_tag_1928_; 
v_snd_1926_ = lean_ctor_get(v___y_1923_, 1);
lean_inc(v_snd_1926_);
lean_dec(v___y_1923_);
v___x_1927_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1927_, 0, v_snd_1926_);
v_tag_1928_ = 0;
struct lean_results_1 _res = {v___x_1927_, v_tag_1928_};
return _res;
}
}
else
{
uint8_t v_tag_1931_; 
v_tag_1931_ = 1;
struct lean_results_1 _res = {v___y_1923_, v_tag_1931_};
return _res;
}
}
else
{
lean_object* v_vs_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; size_t v_sz_1935_; size_t v___x_1936_; lean_object* v___y_1937_; uint8_t v___y_1938_; 
v_vs_1932_ = lean_ctor_get(v_n_1911_, 0);
v___x_1933_ = lean_box(0);
v___x_1934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1934_, 0, v___x_1933_);
lean_ctor_set(v___x_1934_, 1, v_b_1912_);
v_sz_1935_ = lean_array_size(v_vs_1932_);
v___x_1936_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__12(v_vs_1932_, v_sz_1935_, v___x_1936_, v___x_1934_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_);
v___y_1937_ = _res.v0;
v___y_1938_ = _res.v1;
}
if (v___y_1938_ == 0)
{
lean_object* v_fst_1939_; 
v_fst_1939_ = lean_ctor_get(v___y_1937_, 0);
if (!lean_is_scalar(v_fst_1939_))
{
lean_object* v_val_1943_; uint8_t v_tag_1944_; 
lean_inc_ref(v_fst_1939_);
lean_dec(v___y_1937_);
v_val_1943_ = lean_ctor_get(v_fst_1939_, 0);
lean_inc(v_val_1943_);
lean_dec_ref_known(v_fst_1939_, 1);
v_tag_1944_ = 0;
struct lean_results_1 _res = {v_val_1943_, v_tag_1944_};
return _res;
}
else
{
lean_object* v_snd_1940_; lean_object* v___x_1941_; uint8_t v_tag_1942_; 
v_snd_1940_ = lean_ctor_get(v___y_1937_, 1);
lean_inc(v_snd_1940_);
lean_dec(v___y_1937_);
v___x_1941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1941_, 0, v_snd_1940_);
v_tag_1942_ = 0;
struct lean_results_1 _res = {v___x_1941_, v_tag_1942_};
return _res;
}
}
else
{
uint8_t v_tag_1945_; 
v_tag_1945_ = 1;
struct lean_results_1 _res = {v___y_1937_, v_tag_1945_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__11(lean_object* v_init_1946_, lean_object* v_as_1947_, size_t v_sz_1948_, size_t v_i_1949_, lean_object* v_b_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_){
_start:
{
uint8_t v___x_1956_; 
v___x_1956_ = lean_usize_dec_lt(v_i_1949_, v_sz_1948_);
if (v___x_1956_ == 0)
{
uint8_t v_tag_1957_; 
v_tag_1957_ = 0;
struct lean_results_1 _res = {v_b_1950_, v_tag_1957_};
return _res;
}
else
{
lean_object* v_snd_1958_; lean_object* v___x_1960_; uint8_t v_isShared_1961_; uint8_t v_isSharedCheck_1980_; 
v_snd_1958_ = lean_ctor_get(v_b_1950_, 1);
v_isSharedCheck_1980_ = !lean_is_exclusive(v_b_1950_);
if (v_isSharedCheck_1980_ == 0)
{
lean_object* v_unused_1981_; 
v_unused_1981_ = lean_ctor_get(v_b_1950_, 0);
lean_dec(v_unused_1981_);
v___x_1960_ = v_b_1950_;
v_isShared_1961_ = v_isSharedCheck_1980_;
goto v_resetjp_1959_;
}
else
{
lean_inc(v_snd_1958_);
lean_dec(v_b_1950_);
v___x_1960_ = lean_box(0);
v_isShared_1961_ = v_isSharedCheck_1980_;
goto v_resetjp_1959_;
}
v_resetjp_1959_:
{
lean_object* v___x_1962_; lean_object* v_a_1963_; lean_object* v___y_1964_; uint8_t v___y_1965_; 
v___x_1962_ = lean_box(0);
v_a_1963_ = lean_array_uget_borrowed(v_as_1947_, v_i_1949_);
lean_inc(v_snd_1958_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7(v_init_1946_, v_a_1963_, v_snd_1958_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_);
v___y_1964_ = _res.v0;
v___y_1965_ = _res.v1;
}
if (v___y_1965_ == 0)
{
if (lean_obj_tag(v___y_1964_) == 0)
{
lean_object* v___x_1966_; lean_object* v___x_1968_; 
v___x_1966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1966_, 0, v___y_1964_);
if (v_isShared_1961_ == 0)
{
lean_ctor_set(v___x_1960_, 0, v___x_1966_);
v___x_1968_ = v___x_1960_;
goto v_reusejp_1967_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v___x_1966_);
lean_ctor_set(v_reuseFailAlloc_1970_, 1, v_snd_1958_);
v___x_1968_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1967_;
}
v_reusejp_1967_:
{
uint8_t v_tag_1969_; 
v_tag_1969_ = 0;
struct lean_results_1 _res = {v___x_1968_, v_tag_1969_};
return _res;
}
}
else
{
lean_object* v_a_1971_; lean_object* v___x_1973_; 
lean_dec(v_snd_1958_);
v_a_1971_ = lean_ctor_get(v___y_1964_, 0);
lean_inc(v_a_1971_);
lean_dec_ref_known(v___y_1964_, 1);
if (v_isShared_1961_ == 0)
{
lean_ctor_set(v___x_1960_, 1, v_a_1971_);
lean_ctor_set(v___x_1960_, 0, v___x_1962_);
v___x_1973_ = v___x_1960_;
goto v_reusejp_1972_;
}
else
{
lean_object* v_reuseFailAlloc_1978_; 
v_reuseFailAlloc_1978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1978_, 0, v___x_1962_);
lean_ctor_set(v_reuseFailAlloc_1978_, 1, v_a_1971_);
v___x_1973_ = v_reuseFailAlloc_1978_;
goto v_reusejp_1972_;
}
v_reusejp_1972_:
{
size_t v___x_1974_; size_t v___x_1975_; 
v___x_1974_ = ((size_t)1ULL);
v___x_1975_ = lean_usize_add(v_i_1949_, v___x_1974_);
v_i_1949_ = v___x_1975_;
v_b_1950_ = v___x_1973_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1979_; 
lean_del_object(v___x_1960_);
lean_dec(v_snd_1958_);
v_tag_1979_ = 1;
struct lean_results_1 _res = {v___y_1964_, v_tag_1979_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__11___boxed(lean_object* v_init_1982_, lean_object* v_as_1983_, lean_object* v_sz_1984_, lean_object* v_i_1985_, lean_object* v_b_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_, lean_object* v___y_1990_, lean_object* v___y_1991_){
_start:
{
size_t v_sz_boxed_1992_; size_t v_i_boxed_1993_; lean_object* v_res_1994_; 
v_sz_boxed_1992_ = lean_unbox_usize(v_sz_1984_);
lean_dec(v_sz_1984_);
v_i_boxed_1993_ = lean_unbox_usize(v_i_1985_);
lean_dec(v_i_1985_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7_spec__11(v_init_1982_, v_as_1983_, v_sz_boxed_1992_, v_i_boxed_1993_, v_b_1986_, v___y_1987_, v___y_1988_, v___y_1989_, v___y_1990_);
v_res_1994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1994_, 0, _res.v0);
}
lean_dec(v___y_1990_);
lean_dec_ref(v___y_1989_);
lean_dec(v___y_1988_);
lean_dec_ref(v___y_1987_);
lean_dec_ref(v_as_1983_);
lean_dec_ref(v_init_1982_);
return v_res_1994_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7___boxed(lean_object* v_init_1995_, lean_object* v_n_1996_, lean_object* v_b_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_){
_start:
{
lean_object* v_res_2003_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7(v_init_1995_, v_n_1996_, v_b_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_);
v_res_2003_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2003_, 0, _res.v0);
}
lean_dec(v___y_2001_);
lean_dec_ref(v___y_2000_);
lean_dec(v___y_1999_);
lean_dec_ref(v___y_1998_);
lean_dec_ref(v_n_1996_);
lean_dec_ref(v_init_1995_);
return v_res_2003_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3(lean_object* v_t_2004_, lean_object* v_init_2005_, lean_object* v___y_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, lean_object* v___y_2009_){
_start:
{
lean_object* v_root_2011_; lean_object* v_tail_2012_; lean_object* v___y_2013_; uint8_t v___y_2014_; 
v_root_2011_ = lean_ctor_get(v_t_2004_, 0);
v_tail_2012_ = lean_ctor_get(v_t_2004_, 1);
lean_inc_ref(v_init_2005_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__7(v_init_2005_, v_root_2011_, v_init_2005_, v___y_2006_, v___y_2007_, v___y_2008_, v___y_2009_);
v___y_2013_ = _res.v0;
v___y_2014_ = _res.v1;
}
lean_dec_ref(v_init_2005_);
if (v___y_2014_ == 0)
{
if (lean_obj_tag(v___y_2013_) == 0)
{
lean_object* v_a_2015_; uint8_t v_tag_2016_; 
v_a_2015_ = lean_ctor_get(v___y_2013_, 0);
lean_inc(v_a_2015_);
lean_dec_ref_known(v___y_2013_, 1);
v_tag_2016_ = 0;
struct lean_results_1 _res = {v_a_2015_, v_tag_2016_};
return _res;
}
else
{
lean_object* v_a_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; size_t v_sz_2020_; size_t v___x_2021_; lean_object* v___y_2022_; uint8_t v___y_2023_; 
v_a_2017_ = lean_ctor_get(v___y_2013_, 0);
lean_inc(v_a_2017_);
lean_dec_ref_known(v___y_2013_, 1);
v___x_2018_ = lean_box(0);
v___x_2019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2019_, 0, v___x_2018_);
lean_ctor_set(v___x_2019_, 1, v_a_2017_);
v_sz_2020_ = lean_array_size(v_tail_2012_);
v___x_2021_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8(v_tail_2012_, v_sz_2020_, v___x_2021_, v___x_2019_, v___y_2006_, v___y_2007_, v___y_2008_, v___y_2009_);
v___y_2022_ = _res.v0;
v___y_2023_ = _res.v1;
}
if (v___y_2023_ == 0)
{
lean_object* v_fst_2024_; 
v_fst_2024_ = lean_ctor_get(v___y_2022_, 0);
if (!lean_is_scalar(v_fst_2024_))
{
lean_object* v_val_2027_; uint8_t v_tag_2028_; 
lean_inc_ref(v_fst_2024_);
lean_dec(v___y_2022_);
v_val_2027_ = lean_ctor_get(v_fst_2024_, 0);
lean_inc(v_val_2027_);
lean_dec_ref_known(v_fst_2024_, 1);
v_tag_2028_ = 0;
struct lean_results_1 _res = {v_val_2027_, v_tag_2028_};
return _res;
}
else
{
lean_object* v_snd_2025_; uint8_t v_tag_2026_; 
v_snd_2025_ = lean_ctor_get(v___y_2022_, 1);
lean_inc(v_snd_2025_);
lean_dec(v___y_2022_);
v_tag_2026_ = 0;
struct lean_results_1 _res = {v_snd_2025_, v_tag_2026_};
return _res;
}
}
else
{
uint8_t v_tag_2029_; 
v_tag_2029_ = 1;
struct lean_results_1 _res = {v___y_2022_, v_tag_2029_};
return _res;
}
}
}
else
{
uint8_t v_tag_2030_; 
v_tag_2030_ = 1;
struct lean_results_1 _res = {v___y_2013_, v_tag_2030_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3___boxed(lean_object* v_t_2031_, lean_object* v_init_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_){
_start:
{
lean_object* v_res_2038_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3(v_t_2031_, v_init_2032_, v___y_2033_, v___y_2034_, v___y_2035_, v___y_2036_);
v_res_2038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2038_, 0, _res.v0);
}
lean_dec(v___y_2036_);
lean_dec_ref(v___y_2035_);
lean_dec(v___y_2034_);
lean_dec_ref(v___y_2033_);
lean_dec_ref(v_t_2031_);
return v_res_2038_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_MVarId_getNondepPropHyps_spec__4___redArg(lean_object* v_m_2039_, lean_object* v_a_2040_){
_start:
{
lean_object* v_buckets_2041_; lean_object* v___x_2042_; uint64_t v___x_2043_; uint64_t v___x_2044_; uint64_t v___x_2045_; uint64_t v_fold_2046_; uint64_t v___x_2047_; uint64_t v___x_2048_; uint64_t v___x_2049_; size_t v___x_2050_; size_t v___x_2051_; size_t v___x_2052_; size_t v___x_2053_; size_t v___x_2054_; lean_object* v___x_2055_; uint8_t v___x_2056_; 
v_buckets_2041_ = lean_ctor_get(v_m_2039_, 1);
v___x_2042_ = lean_array_get_size(v_buckets_2041_);
v___x_2043_ = l_Lean_instHashableFVarId_hash(v_a_2040_);
v___x_2044_ = 32ULL;
v___x_2045_ = lean_uint64_shift_right(v___x_2043_, v___x_2044_);
v_fold_2046_ = lean_uint64_xor(v___x_2043_, v___x_2045_);
v___x_2047_ = 16ULL;
v___x_2048_ = lean_uint64_shift_right(v_fold_2046_, v___x_2047_);
v___x_2049_ = lean_uint64_xor(v_fold_2046_, v___x_2048_);
v___x_2050_ = lean_uint64_to_usize(v___x_2049_);
v___x_2051_ = lean_usize_of_nat(v___x_2042_);
v___x_2052_ = ((size_t)1ULL);
v___x_2053_ = lean_usize_sub(v___x_2051_, v___x_2052_);
v___x_2054_ = lean_usize_land(v___x_2050_, v___x_2053_);
v___x_2055_ = lean_array_uget_borrowed(v_buckets_2041_, v___x_2054_);
v___x_2056_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__0___redArg(v_a_2040_, v___x_2055_);
return v___x_2056_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_MVarId_getNondepPropHyps_spec__4___redArg___boxed(lean_object* v_m_2057_, lean_object* v_a_2058_){
_start:
{
uint8_t v_res_2059_; lean_object* v_r_2060_; 
v_res_2059_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_MVarId_getNondepPropHyps_spec__4___redArg(v_m_2057_, v_a_2058_);
lean_dec(v_a_2058_);
lean_dec_ref(v_m_2057_);
v_r_2060_ = lean_box(v_res_2059_);
return v_r_2060_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19_spec__24___redArg(lean_object* v_a_2061_, lean_object* v_as_2062_, size_t v_sz_2063_, size_t v_i_2064_, lean_object* v_b_2065_){
_start:
{
uint8_t v___x_2067_; 
v___x_2067_ = lean_usize_dec_lt(v_i_2064_, v_sz_2063_);
if (v___x_2067_ == 0)
{
uint8_t v_tag_2068_; 
v_tag_2068_ = 0;
struct lean_results_1 _res = {v_b_2065_, v_tag_2068_};
return _res;
}
else
{
lean_object* v_snd_2069_; lean_object* v___x_2071_; uint8_t v_isShared_2072_; uint8_t v_isSharedCheck_2088_; 
v_snd_2069_ = lean_ctor_get(v_b_2065_, 1);
v_isSharedCheck_2088_ = !lean_is_exclusive(v_b_2065_);
if (v_isSharedCheck_2088_ == 0)
{
lean_object* v_unused_2089_; 
v_unused_2089_ = lean_ctor_get(v_b_2065_, 0);
lean_dec(v_unused_2089_);
v___x_2071_ = v_b_2065_;
v_isShared_2072_ = v_isSharedCheck_2088_;
goto v_resetjp_2070_;
}
else
{
lean_inc(v_snd_2069_);
lean_dec(v_b_2065_);
v___x_2071_ = lean_box(0);
v_isShared_2072_ = v_isSharedCheck_2088_;
goto v_resetjp_2070_;
}
v_resetjp_2070_:
{
lean_object* v___x_2073_; lean_object* v_a_2075_; lean_object* v_a_2083_; 
v___x_2073_ = lean_box(0);
v_a_2083_ = lean_array_uget_borrowed(v_as_2062_, v_i_2064_);
if (!lean_is_scalar(v_a_2083_))
{
lean_object* v_val_2084_; lean_object* v___x_2085_; uint8_t v___x_2086_; 
v_val_2084_ = lean_ctor_get(v_a_2083_, 0);
v___x_2085_ = l_Lean_LocalDecl_fvarId(v_val_2084_);
v___x_2086_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_MVarId_getNondepPropHyps_spec__4___redArg(v_a_2061_, v___x_2085_);
if (v___x_2086_ == 0)
{
lean_dec(v___x_2085_);
v_a_2075_ = v_snd_2069_;
goto v___jp_2074_;
}
else
{
lean_object* v___x_2087_; 
v___x_2087_ = lean_array_push(v_snd_2069_, v___x_2085_);
v_a_2075_ = v___x_2087_;
goto v___jp_2074_;
}
}
else
{
v_a_2075_ = v_snd_2069_;
goto v___jp_2074_;
}
v___jp_2074_:
{
lean_object* v___x_2077_; 
if (v_isShared_2072_ == 0)
{
lean_ctor_set(v___x_2071_, 1, v_a_2075_);
lean_ctor_set(v___x_2071_, 0, v___x_2073_);
v___x_2077_ = v___x_2071_;
goto v_reusejp_2076_;
}
else
{
lean_object* v_reuseFailAlloc_2082_; 
v_reuseFailAlloc_2082_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2082_, 0, v___x_2073_);
lean_ctor_set(v_reuseFailAlloc_2082_, 1, v_a_2075_);
v___x_2077_ = v_reuseFailAlloc_2082_;
goto v_reusejp_2076_;
}
v_reusejp_2076_:
{
size_t v___x_2078_; size_t v___x_2079_; 
v___x_2078_ = ((size_t)1ULL);
v___x_2079_ = lean_usize_add(v_i_2064_, v___x_2078_);
v_i_2064_ = v___x_2079_;
v_b_2065_ = v___x_2077_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19_spec__24___redArg___boxed(lean_object* v_a_2090_, lean_object* v_as_2091_, lean_object* v_sz_2092_, lean_object* v_i_2093_, lean_object* v_b_2094_, lean_object* v___y_2095_){
_start:
{
size_t v_sz_boxed_2096_; size_t v_i_boxed_2097_; lean_object* v_res_2098_; 
v_sz_boxed_2096_ = lean_unbox_usize(v_sz_2092_);
lean_dec(v_sz_2092_);
v_i_boxed_2097_ = lean_unbox_usize(v_i_2093_);
lean_dec(v_i_2093_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19_spec__24___redArg(v_a_2090_, v_as_2091_, v_sz_boxed_2096_, v_i_boxed_2097_, v_b_2094_);
v_res_2098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2098_, 0, _res.v0);
}
lean_dec_ref(v_as_2091_);
lean_dec_ref(v_a_2090_);
return v_res_2098_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19(lean_object* v_a_2099_, lean_object* v_as_2100_, size_t v_sz_2101_, size_t v_i_2102_, lean_object* v_b_2103_, lean_object* v___y_2104_, lean_object* v___y_2105_, lean_object* v___y_2106_, lean_object* v___y_2107_){
_start:
{
uint8_t v___x_2109_; 
v___x_2109_ = lean_usize_dec_lt(v_i_2102_, v_sz_2101_);
if (v___x_2109_ == 0)
{
uint8_t v_tag_2110_; 
v_tag_2110_ = 0;
struct lean_results_1 _res = {v_b_2103_, v_tag_2110_};
return _res;
}
else
{
lean_object* v_snd_2111_; lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2130_; 
v_snd_2111_ = lean_ctor_get(v_b_2103_, 1);
v_isSharedCheck_2130_ = !lean_is_exclusive(v_b_2103_);
if (v_isSharedCheck_2130_ == 0)
{
lean_object* v_unused_2131_; 
v_unused_2131_ = lean_ctor_get(v_b_2103_, 0);
lean_dec(v_unused_2131_);
v___x_2113_ = v_b_2103_;
v_isShared_2114_ = v_isSharedCheck_2130_;
goto v_resetjp_2112_;
}
else
{
lean_inc(v_snd_2111_);
lean_dec(v_b_2103_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2130_;
goto v_resetjp_2112_;
}
v_resetjp_2112_:
{
lean_object* v___x_2115_; lean_object* v_a_2117_; lean_object* v_a_2125_; 
v___x_2115_ = lean_box(0);
v_a_2125_ = lean_array_uget_borrowed(v_as_2100_, v_i_2102_);
if (!lean_is_scalar(v_a_2125_))
{
lean_object* v_val_2126_; lean_object* v___x_2127_; uint8_t v___x_2128_; 
v_val_2126_ = lean_ctor_get(v_a_2125_, 0);
v___x_2127_ = l_Lean_LocalDecl_fvarId(v_val_2126_);
v___x_2128_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_MVarId_getNondepPropHyps_spec__4___redArg(v_a_2099_, v___x_2127_);
if (v___x_2128_ == 0)
{
lean_dec(v___x_2127_);
v_a_2117_ = v_snd_2111_;
goto v___jp_2116_;
}
else
{
lean_object* v___x_2129_; 
v___x_2129_ = lean_array_push(v_snd_2111_, v___x_2127_);
v_a_2117_ = v___x_2129_;
goto v___jp_2116_;
}
}
else
{
v_a_2117_ = v_snd_2111_;
goto v___jp_2116_;
}
v___jp_2116_:
{
lean_object* v___x_2119_; 
if (v_isShared_2114_ == 0)
{
lean_ctor_set(v___x_2113_, 1, v_a_2117_);
lean_ctor_set(v___x_2113_, 0, v___x_2115_);
v___x_2119_ = v___x_2113_;
goto v_reusejp_2118_;
}
else
{
lean_object* v_reuseFailAlloc_2124_; 
v_reuseFailAlloc_2124_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2124_, 0, v___x_2115_);
lean_ctor_set(v_reuseFailAlloc_2124_, 1, v_a_2117_);
v___x_2119_ = v_reuseFailAlloc_2124_;
goto v_reusejp_2118_;
}
v_reusejp_2118_:
{
size_t v___x_2120_; size_t v___x_2121_; 
v___x_2120_ = ((size_t)1ULL);
v___x_2121_ = lean_usize_add(v_i_2102_, v___x_2120_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19_spec__24___redArg(v_a_2099_, v_as_2100_, v_sz_2101_, v___x_2121_, v___x_2119_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19___boxed(lean_object* v_a_2132_, lean_object* v_as_2133_, lean_object* v_sz_2134_, lean_object* v_i_2135_, lean_object* v_b_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_){
_start:
{
size_t v_sz_boxed_2142_; size_t v_i_boxed_2143_; lean_object* v_res_2144_; 
v_sz_boxed_2142_ = lean_unbox_usize(v_sz_2134_);
lean_dec(v_sz_2134_);
v_i_boxed_2143_ = lean_unbox_usize(v_i_2135_);
lean_dec(v_i_2135_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19(v_a_2132_, v_as_2133_, v_sz_boxed_2142_, v_i_boxed_2143_, v_b_2136_, v___y_2137_, v___y_2138_, v___y_2139_, v___y_2140_);
v_res_2144_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2144_, 0, _res.v0);
}
lean_dec(v___y_2140_);
lean_dec_ref(v___y_2139_);
lean_dec(v___y_2138_);
lean_dec_ref(v___y_2137_);
lean_dec_ref(v_as_2133_);
lean_dec_ref(v_a_2132_);
return v_res_2144_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11(lean_object* v_init_2145_, lean_object* v_a_2146_, lean_object* v_n_2147_, lean_object* v_b_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_){
_start:
{
if (lean_ptr_tag(v_n_2147_) == 0)
{
lean_object* v_cs_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; size_t v_sz_2157_; size_t v___x_2158_; lean_object* v___y_2159_; uint8_t v___y_2160_; 
v_cs_2154_ = lean_ctor_get(v_n_2147_, 0);
v___x_2155_ = lean_box(0);
v___x_2156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2156_, 0, v___x_2155_);
lean_ctor_set(v___x_2156_, 1, v_b_2148_);
v_sz_2157_ = lean_array_size(v_cs_2154_);
v___x_2158_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__18(v_init_2145_, v_a_2146_, v_cs_2154_, v_sz_2157_, v___x_2158_, v___x_2156_, v___y_2149_, v___y_2150_, v___y_2151_, v___y_2152_);
v___y_2159_ = _res.v0;
v___y_2160_ = _res.v1;
}
if (v___y_2160_ == 0)
{
lean_object* v_fst_2161_; 
v_fst_2161_ = lean_ctor_get(v___y_2159_, 0);
if (!lean_is_scalar(v_fst_2161_))
{
lean_object* v_val_2165_; uint8_t v_tag_2166_; 
lean_inc_ref(v_fst_2161_);
lean_dec(v___y_2159_);
v_val_2165_ = lean_ctor_get(v_fst_2161_, 0);
lean_inc(v_val_2165_);
lean_dec_ref_known(v_fst_2161_, 1);
v_tag_2166_ = 0;
struct lean_results_1 _res = {v_val_2165_, v_tag_2166_};
return _res;
}
else
{
lean_object* v_snd_2162_; lean_object* v___x_2163_; uint8_t v_tag_2164_; 
v_snd_2162_ = lean_ctor_get(v___y_2159_, 1);
lean_inc(v_snd_2162_);
lean_dec(v___y_2159_);
v___x_2163_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2163_, 0, v_snd_2162_);
v_tag_2164_ = 0;
struct lean_results_1 _res = {v___x_2163_, v_tag_2164_};
return _res;
}
}
else
{
uint8_t v_tag_2167_; 
v_tag_2167_ = 1;
struct lean_results_1 _res = {v___y_2159_, v_tag_2167_};
return _res;
}
}
else
{
lean_object* v_vs_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; size_t v_sz_2171_; size_t v___x_2172_; lean_object* v___y_2173_; uint8_t v___y_2174_; 
v_vs_2168_ = lean_ctor_get(v_n_2147_, 0);
v___x_2169_ = lean_box(0);
v___x_2170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2170_, 0, v___x_2169_);
lean_ctor_set(v___x_2170_, 1, v_b_2148_);
v_sz_2171_ = lean_array_size(v_vs_2168_);
v___x_2172_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19(v_a_2146_, v_vs_2168_, v_sz_2171_, v___x_2172_, v___x_2170_, v___y_2149_, v___y_2150_, v___y_2151_, v___y_2152_);
v___y_2173_ = _res.v0;
v___y_2174_ = _res.v1;
}
if (v___y_2174_ == 0)
{
lean_object* v_fst_2175_; 
v_fst_2175_ = lean_ctor_get(v___y_2173_, 0);
if (!lean_is_scalar(v_fst_2175_))
{
lean_object* v_val_2179_; uint8_t v_tag_2180_; 
lean_inc_ref(v_fst_2175_);
lean_dec(v___y_2173_);
v_val_2179_ = lean_ctor_get(v_fst_2175_, 0);
lean_inc(v_val_2179_);
lean_dec_ref_known(v_fst_2175_, 1);
v_tag_2180_ = 0;
struct lean_results_1 _res = {v_val_2179_, v_tag_2180_};
return _res;
}
else
{
lean_object* v_snd_2176_; lean_object* v___x_2177_; uint8_t v_tag_2178_; 
v_snd_2176_ = lean_ctor_get(v___y_2173_, 1);
lean_inc(v_snd_2176_);
lean_dec(v___y_2173_);
v___x_2177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2177_, 0, v_snd_2176_);
v_tag_2178_ = 0;
struct lean_results_1 _res = {v___x_2177_, v_tag_2178_};
return _res;
}
}
else
{
uint8_t v_tag_2181_; 
v_tag_2181_ = 1;
struct lean_results_1 _res = {v___y_2173_, v_tag_2181_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__18(lean_object* v_init_2182_, lean_object* v_a_2183_, lean_object* v_as_2184_, size_t v_sz_2185_, size_t v_i_2186_, lean_object* v_b_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_){
_start:
{
uint8_t v___x_2193_; 
v___x_2193_ = lean_usize_dec_lt(v_i_2186_, v_sz_2185_);
if (v___x_2193_ == 0)
{
uint8_t v_tag_2194_; 
v_tag_2194_ = 0;
struct lean_results_1 _res = {v_b_2187_, v_tag_2194_};
return _res;
}
else
{
lean_object* v_snd_2195_; lean_object* v___x_2197_; uint8_t v_isShared_2198_; uint8_t v_isSharedCheck_2217_; 
v_snd_2195_ = lean_ctor_get(v_b_2187_, 1);
v_isSharedCheck_2217_ = !lean_is_exclusive(v_b_2187_);
if (v_isSharedCheck_2217_ == 0)
{
lean_object* v_unused_2218_; 
v_unused_2218_ = lean_ctor_get(v_b_2187_, 0);
lean_dec(v_unused_2218_);
v___x_2197_ = v_b_2187_;
v_isShared_2198_ = v_isSharedCheck_2217_;
goto v_resetjp_2196_;
}
else
{
lean_inc(v_snd_2195_);
lean_dec(v_b_2187_);
v___x_2197_ = lean_box(0);
v_isShared_2198_ = v_isSharedCheck_2217_;
goto v_resetjp_2196_;
}
v_resetjp_2196_:
{
lean_object* v___x_2199_; lean_object* v_a_2200_; lean_object* v___y_2201_; uint8_t v___y_2202_; 
v___x_2199_ = lean_box(0);
v_a_2200_ = lean_array_uget_borrowed(v_as_2184_, v_i_2186_);
lean_inc(v_snd_2195_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11(v_init_2182_, v_a_2183_, v_a_2200_, v_snd_2195_, v___y_2188_, v___y_2189_, v___y_2190_, v___y_2191_);
v___y_2201_ = _res.v0;
v___y_2202_ = _res.v1;
}
if (v___y_2202_ == 0)
{
if (lean_obj_tag(v___y_2201_) == 0)
{
lean_object* v___x_2203_; lean_object* v___x_2205_; 
v___x_2203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2203_, 0, v___y_2201_);
if (v_isShared_2198_ == 0)
{
lean_ctor_set(v___x_2197_, 0, v___x_2203_);
v___x_2205_ = v___x_2197_;
goto v_reusejp_2204_;
}
else
{
lean_object* v_reuseFailAlloc_2207_; 
v_reuseFailAlloc_2207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2207_, 0, v___x_2203_);
lean_ctor_set(v_reuseFailAlloc_2207_, 1, v_snd_2195_);
v___x_2205_ = v_reuseFailAlloc_2207_;
goto v_reusejp_2204_;
}
v_reusejp_2204_:
{
uint8_t v_tag_2206_; 
v_tag_2206_ = 0;
struct lean_results_1 _res = {v___x_2205_, v_tag_2206_};
return _res;
}
}
else
{
lean_object* v_a_2208_; lean_object* v___x_2210_; 
lean_dec(v_snd_2195_);
v_a_2208_ = lean_ctor_get(v___y_2201_, 0);
lean_inc(v_a_2208_);
lean_dec_ref_known(v___y_2201_, 1);
if (v_isShared_2198_ == 0)
{
lean_ctor_set(v___x_2197_, 1, v_a_2208_);
lean_ctor_set(v___x_2197_, 0, v___x_2199_);
v___x_2210_ = v___x_2197_;
goto v_reusejp_2209_;
}
else
{
lean_object* v_reuseFailAlloc_2215_; 
v_reuseFailAlloc_2215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2215_, 0, v___x_2199_);
lean_ctor_set(v_reuseFailAlloc_2215_, 1, v_a_2208_);
v___x_2210_ = v_reuseFailAlloc_2215_;
goto v_reusejp_2209_;
}
v_reusejp_2209_:
{
size_t v___x_2211_; size_t v___x_2212_; 
v___x_2211_ = ((size_t)1ULL);
v___x_2212_ = lean_usize_add(v_i_2186_, v___x_2211_);
v_i_2186_ = v___x_2212_;
v_b_2187_ = v___x_2210_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2216_; 
lean_del_object(v___x_2197_);
lean_dec(v_snd_2195_);
v_tag_2216_ = 1;
struct lean_results_1 _res = {v___y_2201_, v_tag_2216_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__18___boxed(lean_object* v_init_2219_, lean_object* v_a_2220_, lean_object* v_as_2221_, lean_object* v_sz_2222_, lean_object* v_i_2223_, lean_object* v_b_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_){
_start:
{
size_t v_sz_boxed_2230_; size_t v_i_boxed_2231_; lean_object* v_res_2232_; 
v_sz_boxed_2230_ = lean_unbox_usize(v_sz_2222_);
lean_dec(v_sz_2222_);
v_i_boxed_2231_ = lean_unbox_usize(v_i_2223_);
lean_dec(v_i_2223_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__18(v_init_2219_, v_a_2220_, v_as_2221_, v_sz_boxed_2230_, v_i_boxed_2231_, v_b_2224_, v___y_2225_, v___y_2226_, v___y_2227_, v___y_2228_);
v_res_2232_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2232_, 0, _res.v0);
}
lean_dec(v___y_2228_);
lean_dec_ref(v___y_2227_);
lean_dec(v___y_2226_);
lean_dec_ref(v___y_2225_);
lean_dec_ref(v_as_2221_);
lean_dec_ref(v_a_2220_);
lean_dec_ref(v_init_2219_);
return v_res_2232_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11___boxed(lean_object* v_init_2233_, lean_object* v_a_2234_, lean_object* v_n_2235_, lean_object* v_b_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_){
_start:
{
lean_object* v_res_2242_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11(v_init_2233_, v_a_2234_, v_n_2235_, v_b_2236_, v___y_2237_, v___y_2238_, v___y_2239_, v___y_2240_);
v_res_2242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2242_, 0, _res.v0);
}
lean_dec(v___y_2240_);
lean_dec_ref(v___y_2239_);
lean_dec(v___y_2238_);
lean_dec_ref(v___y_2237_);
lean_dec_ref(v_n_2235_);
lean_dec_ref(v_a_2234_);
lean_dec_ref(v_init_2233_);
return v_res_2242_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12_spec__21___redArg(lean_object* v_a_2243_, lean_object* v_as_2244_, size_t v_sz_2245_, size_t v_i_2246_, lean_object* v_b_2247_){
_start:
{
uint8_t v___x_2249_; 
v___x_2249_ = lean_usize_dec_lt(v_i_2246_, v_sz_2245_);
if (v___x_2249_ == 0)
{
uint8_t v_tag_2250_; 
v_tag_2250_ = 0;
struct lean_results_1 _res = {v_b_2247_, v_tag_2250_};
return _res;
}
else
{
lean_object* v_snd_2251_; lean_object* v___x_2253_; uint8_t v_isShared_2254_; uint8_t v_isSharedCheck_2270_; 
v_snd_2251_ = lean_ctor_get(v_b_2247_, 1);
v_isSharedCheck_2270_ = !lean_is_exclusive(v_b_2247_);
if (v_isSharedCheck_2270_ == 0)
{
lean_object* v_unused_2271_; 
v_unused_2271_ = lean_ctor_get(v_b_2247_, 0);
lean_dec(v_unused_2271_);
v___x_2253_ = v_b_2247_;
v_isShared_2254_ = v_isSharedCheck_2270_;
goto v_resetjp_2252_;
}
else
{
lean_inc(v_snd_2251_);
lean_dec(v_b_2247_);
v___x_2253_ = lean_box(0);
v_isShared_2254_ = v_isSharedCheck_2270_;
goto v_resetjp_2252_;
}
v_resetjp_2252_:
{
lean_object* v___x_2255_; lean_object* v_a_2257_; lean_object* v_a_2265_; 
v___x_2255_ = lean_box(0);
v_a_2265_ = lean_array_uget_borrowed(v_as_2244_, v_i_2246_);
if (!lean_is_scalar(v_a_2265_))
{
lean_object* v_val_2266_; lean_object* v___x_2267_; uint8_t v___x_2268_; 
v_val_2266_ = lean_ctor_get(v_a_2265_, 0);
v___x_2267_ = l_Lean_LocalDecl_fvarId(v_val_2266_);
v___x_2268_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_MVarId_getNondepPropHyps_spec__4___redArg(v_a_2243_, v___x_2267_);
if (v___x_2268_ == 0)
{
lean_dec(v___x_2267_);
v_a_2257_ = v_snd_2251_;
goto v___jp_2256_;
}
else
{
lean_object* v___x_2269_; 
v___x_2269_ = lean_array_push(v_snd_2251_, v___x_2267_);
v_a_2257_ = v___x_2269_;
goto v___jp_2256_;
}
}
else
{
v_a_2257_ = v_snd_2251_;
goto v___jp_2256_;
}
v___jp_2256_:
{
lean_object* v___x_2259_; 
if (v_isShared_2254_ == 0)
{
lean_ctor_set(v___x_2253_, 1, v_a_2257_);
lean_ctor_set(v___x_2253_, 0, v___x_2255_);
v___x_2259_ = v___x_2253_;
goto v_reusejp_2258_;
}
else
{
lean_object* v_reuseFailAlloc_2264_; 
v_reuseFailAlloc_2264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2264_, 0, v___x_2255_);
lean_ctor_set(v_reuseFailAlloc_2264_, 1, v_a_2257_);
v___x_2259_ = v_reuseFailAlloc_2264_;
goto v_reusejp_2258_;
}
v_reusejp_2258_:
{
size_t v___x_2260_; size_t v___x_2261_; 
v___x_2260_ = ((size_t)1ULL);
v___x_2261_ = lean_usize_add(v_i_2246_, v___x_2260_);
v_i_2246_ = v___x_2261_;
v_b_2247_ = v___x_2259_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12_spec__21___redArg___boxed(lean_object* v_a_2272_, lean_object* v_as_2273_, lean_object* v_sz_2274_, lean_object* v_i_2275_, lean_object* v_b_2276_, lean_object* v___y_2277_){
_start:
{
size_t v_sz_boxed_2278_; size_t v_i_boxed_2279_; lean_object* v_res_2280_; 
v_sz_boxed_2278_ = lean_unbox_usize(v_sz_2274_);
lean_dec(v_sz_2274_);
v_i_boxed_2279_ = lean_unbox_usize(v_i_2275_);
lean_dec(v_i_2275_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12_spec__21___redArg(v_a_2272_, v_as_2273_, v_sz_boxed_2278_, v_i_boxed_2279_, v_b_2276_);
v_res_2280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2280_, 0, _res.v0);
}
lean_dec_ref(v_as_2273_);
lean_dec_ref(v_a_2272_);
return v_res_2280_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12(lean_object* v_a_2281_, lean_object* v_as_2282_, size_t v_sz_2283_, size_t v_i_2284_, lean_object* v_b_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_){
_start:
{
uint8_t v___x_2291_; 
v___x_2291_ = lean_usize_dec_lt(v_i_2284_, v_sz_2283_);
if (v___x_2291_ == 0)
{
uint8_t v_tag_2292_; 
v_tag_2292_ = 0;
struct lean_results_1 _res = {v_b_2285_, v_tag_2292_};
return _res;
}
else
{
lean_object* v_snd_2293_; lean_object* v___x_2295_; uint8_t v_isShared_2296_; uint8_t v_isSharedCheck_2312_; 
v_snd_2293_ = lean_ctor_get(v_b_2285_, 1);
v_isSharedCheck_2312_ = !lean_is_exclusive(v_b_2285_);
if (v_isSharedCheck_2312_ == 0)
{
lean_object* v_unused_2313_; 
v_unused_2313_ = lean_ctor_get(v_b_2285_, 0);
lean_dec(v_unused_2313_);
v___x_2295_ = v_b_2285_;
v_isShared_2296_ = v_isSharedCheck_2312_;
goto v_resetjp_2294_;
}
else
{
lean_inc(v_snd_2293_);
lean_dec(v_b_2285_);
v___x_2295_ = lean_box(0);
v_isShared_2296_ = v_isSharedCheck_2312_;
goto v_resetjp_2294_;
}
v_resetjp_2294_:
{
lean_object* v___x_2297_; lean_object* v_a_2299_; lean_object* v_a_2307_; 
v___x_2297_ = lean_box(0);
v_a_2307_ = lean_array_uget_borrowed(v_as_2282_, v_i_2284_);
if (!lean_is_scalar(v_a_2307_))
{
lean_object* v_val_2308_; lean_object* v___x_2309_; uint8_t v___x_2310_; 
v_val_2308_ = lean_ctor_get(v_a_2307_, 0);
v___x_2309_ = l_Lean_LocalDecl_fvarId(v_val_2308_);
v___x_2310_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_MVarId_getNondepPropHyps_spec__4___redArg(v_a_2281_, v___x_2309_);
if (v___x_2310_ == 0)
{
lean_dec(v___x_2309_);
v_a_2299_ = v_snd_2293_;
goto v___jp_2298_;
}
else
{
lean_object* v___x_2311_; 
v___x_2311_ = lean_array_push(v_snd_2293_, v___x_2309_);
v_a_2299_ = v___x_2311_;
goto v___jp_2298_;
}
}
else
{
v_a_2299_ = v_snd_2293_;
goto v___jp_2298_;
}
v___jp_2298_:
{
lean_object* v___x_2301_; 
if (v_isShared_2296_ == 0)
{
lean_ctor_set(v___x_2295_, 1, v_a_2299_);
lean_ctor_set(v___x_2295_, 0, v___x_2297_);
v___x_2301_ = v___x_2295_;
goto v_reusejp_2300_;
}
else
{
lean_object* v_reuseFailAlloc_2306_; 
v_reuseFailAlloc_2306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2306_, 0, v___x_2297_);
lean_ctor_set(v_reuseFailAlloc_2306_, 1, v_a_2299_);
v___x_2301_ = v_reuseFailAlloc_2306_;
goto v_reusejp_2300_;
}
v_reusejp_2300_:
{
size_t v___x_2302_; size_t v___x_2303_; 
v___x_2302_ = ((size_t)1ULL);
v___x_2303_ = lean_usize_add(v_i_2284_, v___x_2302_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12_spec__21___redArg(v_a_2281_, v_as_2282_, v_sz_2283_, v___x_2303_, v___x_2301_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12___boxed(lean_object* v_a_2314_, lean_object* v_as_2315_, lean_object* v_sz_2316_, lean_object* v_i_2317_, lean_object* v_b_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_){
_start:
{
size_t v_sz_boxed_2324_; size_t v_i_boxed_2325_; lean_object* v_res_2326_; 
v_sz_boxed_2324_ = lean_unbox_usize(v_sz_2316_);
lean_dec(v_sz_2316_);
v_i_boxed_2325_ = lean_unbox_usize(v_i_2317_);
lean_dec(v_i_2317_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12(v_a_2314_, v_as_2315_, v_sz_boxed_2324_, v_i_boxed_2325_, v_b_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_);
v_res_2326_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2326_, 0, _res.v0);
}
lean_dec(v___y_2322_);
lean_dec_ref(v___y_2321_);
lean_dec(v___y_2320_);
lean_dec_ref(v___y_2319_);
lean_dec_ref(v_as_2315_);
lean_dec_ref(v_a_2314_);
return v_res_2326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5(lean_object* v_a_2327_, lean_object* v_t_2328_, lean_object* v_init_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_){
_start:
{
lean_object* v_root_2335_; lean_object* v_tail_2336_; lean_object* v___y_2337_; uint8_t v___y_2338_; 
v_root_2335_ = lean_ctor_get(v_t_2328_, 0);
v_tail_2336_ = lean_ctor_get(v_t_2328_, 1);
lean_inc_ref(v_init_2329_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11(v_init_2329_, v_a_2327_, v_root_2335_, v_init_2329_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_);
v___y_2337_ = _res.v0;
v___y_2338_ = _res.v1;
}
lean_dec_ref(v_init_2329_);
if (v___y_2338_ == 0)
{
if (lean_obj_tag(v___y_2337_) == 0)
{
lean_object* v_a_2339_; uint8_t v_tag_2340_; 
v_a_2339_ = lean_ctor_get(v___y_2337_, 0);
lean_inc(v_a_2339_);
lean_dec_ref_known(v___y_2337_, 1);
v_tag_2340_ = 0;
struct lean_results_1 _res = {v_a_2339_, v_tag_2340_};
return _res;
}
else
{
lean_object* v_a_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; size_t v_sz_2344_; size_t v___x_2345_; lean_object* v___y_2346_; uint8_t v___y_2347_; 
v_a_2341_ = lean_ctor_get(v___y_2337_, 0);
lean_inc(v_a_2341_);
lean_dec_ref_known(v___y_2337_, 1);
v___x_2342_ = lean_box(0);
v___x_2343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2343_, 0, v___x_2342_);
lean_ctor_set(v___x_2343_, 1, v_a_2341_);
v_sz_2344_ = lean_array_size(v_tail_2336_);
v___x_2345_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12(v_a_2327_, v_tail_2336_, v_sz_2344_, v___x_2345_, v___x_2343_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_);
v___y_2346_ = _res.v0;
v___y_2347_ = _res.v1;
}
if (v___y_2347_ == 0)
{
lean_object* v_fst_2348_; 
v_fst_2348_ = lean_ctor_get(v___y_2346_, 0);
if (!lean_is_scalar(v_fst_2348_))
{
lean_object* v_val_2351_; uint8_t v_tag_2352_; 
lean_inc_ref(v_fst_2348_);
lean_dec(v___y_2346_);
v_val_2351_ = lean_ctor_get(v_fst_2348_, 0);
lean_inc(v_val_2351_);
lean_dec_ref_known(v_fst_2348_, 1);
v_tag_2352_ = 0;
struct lean_results_1 _res = {v_val_2351_, v_tag_2352_};
return _res;
}
else
{
lean_object* v_snd_2349_; uint8_t v_tag_2350_; 
v_snd_2349_ = lean_ctor_get(v___y_2346_, 1);
lean_inc(v_snd_2349_);
lean_dec(v___y_2346_);
v_tag_2350_ = 0;
struct lean_results_1 _res = {v_snd_2349_, v_tag_2350_};
return _res;
}
}
else
{
uint8_t v_tag_2353_; 
v_tag_2353_ = 1;
struct lean_results_1 _res = {v___y_2346_, v_tag_2353_};
return _res;
}
}
}
else
{
uint8_t v_tag_2354_; 
v_tag_2354_ = 1;
struct lean_results_1 _res = {v___y_2337_, v_tag_2354_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5___boxed(lean_object* v_a_2355_, lean_object* v_t_2356_, lean_object* v_init_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_){
_start:
{
lean_object* v_res_2363_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5(v_a_2355_, v_t_2356_, v_init_2357_, v___y_2358_, v___y_2359_, v___y_2360_, v___y_2361_);
v_res_2363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2363_, 0, _res.v0);
}
lean_dec(v___y_2361_);
lean_dec_ref(v___y_2360_);
lean_dec(v___y_2359_);
lean_dec_ref(v___y_2358_);
lean_dec_ref(v_t_2356_);
lean_dec_ref(v_a_2355_);
return v_res_2363_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getNondepPropHyps___lam__2(lean_object* v_candidates_2366_, lean_object* v_mvarId_2367_, lean_object* v___f_2368_, lean_object* v___f_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_, lean_object* v___y_2373_){
_start:
{
lean_object* v_lctx_2375_; lean_object* v_decls_2376_; lean_object* v___y_2377_; uint8_t v___y_2378_; 
v_lctx_2375_ = lean_ctor_get(v___y_2370_, 2);
v_decls_2376_ = lean_ctor_get(v_lctx_2375_, 1);
lean_inc_ref(v_decls_2376_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3(v_decls_2376_, v_candidates_2366_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_);
v___y_2377_ = _res.v0;
v___y_2378_ = _res.v1;
}
if (v___y_2378_ == 0)
{
lean_object* v___y_2379_; uint8_t v___y_2380_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2367_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_);
v___y_2379_ = _res.v0;
v___y_2380_ = _res.v1;
}
if (v___y_2380_ == 0)
{
lean_object* v___y_2381_; uint8_t v___y_2382_; uint8_t v___x_2383_; lean_object* v___x_2384_; lean_object* v___y_2386_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_MVarId_getType_x27_spec__0___redArg(v___y_2379_, v___y_2371_);
v___y_2381_ = _res.v0;
v___y_2382_ = _res.v1;
}
v___x_2383_ = l_Lean_Expr_hasFVar(v___y_2381_);
v___x_2384_ = lean_st_mk_ref(v___y_2377_);
if (v___x_2383_ == 0)
{
lean_object* v___x_2399_; lean_object* v___x_2400_; 
lean_dec(v___y_2381_);
lean_dec_ref(v___f_2369_);
v___x_2399_ = lean_box(0);
lean_inc(v___y_2373_);
lean_inc_ref(v___y_2372_);
lean_inc(v___y_2371_);
lean_inc_ref(v___y_2370_);
lean_inc(v___x_2384_);
v___x_2400_ = lean_apply_7(v___f_2368_, v___x_2399_, v___x_2384_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_, lean_box(0));
v___y_2386_ = v___x_2400_;
goto v___jp_2385_;
}
else
{
lean_object* v___x_2401_; uint8_t v___x_2402_; lean_object* v___y_2403_; uint8_t v___y_2404_; 
v___x_2401_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__3_spec__8___lam__2___closed__0));
v___x_2402_ = 0;
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1(v___x_2401_, v___f_2369_, v___y_2381_, v___x_2402_, v___x_2384_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_);
v___y_2403_ = _res.v0;
v___y_2404_ = _res.v1;
}
if (v___y_2404_ == 0)
{
lean_object* v___x_2405_; 
lean_inc(v___y_2373_);
lean_inc_ref(v___y_2372_);
lean_inc(v___y_2371_);
lean_inc_ref(v___y_2370_);
lean_inc(v___x_2384_);
v___x_2405_ = lean_apply_7(v___f_2368_, v___y_2403_, v___x_2384_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_, lean_box(0));
v___y_2386_ = v___x_2405_;
goto v___jp_2385_;
}
else
{
uint8_t v_tag_2406_; 
lean_dec(v___x_2384_);
lean_dec_ref(v_decls_2376_);
lean_dec(v___y_2373_);
lean_dec_ref(v___y_2372_);
lean_dec(v___y_2371_);
lean_dec_ref(v___y_2370_);
lean_dec_ref(v___f_2368_);
v_tag_2406_ = 1;
struct lean_results_1 _res = {v___y_2403_, v_tag_2406_};
return _res;
}
}
v___jp_2385_:
{
if (lean_ptr_tag(v___y_2386_) == 0)
{
lean_object* v_a_2387_; lean_object* v___x_2388_; lean_object* v_size_2389_; lean_object* v___x_2390_; uint8_t v___x_2391_; 
v_a_2387_ = lean_ctor_get(v___y_2386_, 0);
lean_inc(v_a_2387_);
lean_dec_ref_known(v___y_2386_, 1);
v___x_2388_ = lean_st_ref_get(v___x_2384_);
lean_dec(v___x_2384_);
lean_dec(v___x_2388_);
v_size_2389_ = lean_ctor_get(v_a_2387_, 0);
v___x_2390_ = lean_unsigned_to_nat(0u);
v___x_2391_ = lean_nat_dec_eq(v_size_2389_, v___x_2390_);
if (v___x_2391_ == 0)
{
lean_object* v___x_2392_; lean_object* v___y_2393_; uint8_t v___y_2394_; 
v___x_2392_ = ((lean_object*)(l_Lean_MVarId_getNondepPropHyps___lam__2___closed__0));
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5(v_a_2387_, v_decls_2376_, v___x_2392_, v___y_2370_, v___y_2371_, v___y_2372_, v___y_2373_);
v___y_2393_ = _res.v0;
v___y_2394_ = _res.v1;
}
lean_dec(v___y_2373_);
lean_dec_ref(v___y_2372_);
lean_dec(v___y_2371_);
lean_dec_ref(v___y_2370_);
lean_dec_ref(v_decls_2376_);
lean_dec(v_a_2387_);
struct lean_results_1 _res = {v___y_2393_, v___y_2394_};
return _res;
}
else
{
lean_object* v___x_2395_; uint8_t v_tag_2396_; 
lean_dec(v_a_2387_);
lean_dec_ref(v_decls_2376_);
lean_dec(v___y_2373_);
lean_dec_ref(v___y_2372_);
lean_dec(v___y_2371_);
lean_dec_ref(v___y_2370_);
v___x_2395_ = ((lean_object*)(l_Lean_MVarId_getNondepPropHyps___lam__2___closed__0));
v_tag_2396_ = 0;
struct lean_results_1 _res = {v___x_2395_, v_tag_2396_};
return _res;
}
}
else
{
lean_object* v_a_2397_; uint8_t v_tag_2398_; 
lean_dec(v___x_2384_);
lean_dec_ref(v_decls_2376_);
lean_dec(v___y_2373_);
lean_dec_ref(v___y_2372_);
lean_dec(v___y_2371_);
lean_dec_ref(v___y_2370_);
v_a_2397_ = lean_ctor_get(v___y_2386_, 0);
lean_inc(v_a_2397_);
lean_dec_ref_known(v___y_2386_, 1);
v_tag_2398_ = 1;
struct lean_results_1 _res = {v_a_2397_, v_tag_2398_};
return _res;
}
}
}
else
{
uint8_t v_tag_2407_; 
lean_dec(v___y_2377_);
lean_dec_ref(v_decls_2376_);
lean_dec(v___y_2373_);
lean_dec_ref(v___y_2372_);
lean_dec(v___y_2371_);
lean_dec_ref(v___y_2370_);
lean_dec_ref(v___f_2369_);
lean_dec_ref(v___f_2368_);
v_tag_2407_ = 1;
struct lean_results_1 _res = {v___y_2379_, v_tag_2407_};
return _res;
}
}
else
{
uint8_t v_tag_2408_; 
lean_dec_ref(v_decls_2376_);
lean_dec(v___y_2373_);
lean_dec_ref(v___y_2372_);
lean_dec(v___y_2371_);
lean_dec_ref(v___y_2370_);
lean_dec_ref(v___f_2369_);
lean_dec_ref(v___f_2368_);
lean_dec(v_mvarId_2367_);
v_tag_2408_ = 1;
struct lean_results_1 _res = {v___y_2377_, v_tag_2408_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_getNondepPropHyps___lam__2___boxed(lean_object* v_candidates_2409_, lean_object* v_mvarId_2410_, lean_object* v___f_2411_, lean_object* v___f_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_, lean_object* v___y_2417_){
_start:
{
lean_object* v_res_2418_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getNondepPropHyps___lam__2(v_candidates_2409_, v_mvarId_2410_, v___f_2411_, v___f_2412_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_);
v_res_2418_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2418_, 0, _res.v0);
}
return v_res_2418_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_getNondepPropHyps(lean_object* v_mvarId_2421_, lean_object* v_a_2422_, lean_object* v_a_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_){
_start:
{
lean_object* v___f_2427_; lean_object* v___f_2428_; lean_object* v_candidates_2429_; lean_object* v___f_2430_; 
v___f_2427_ = ((lean_object*)(l_Lean_MVarId_getNondepPropHyps___closed__0));
v___f_2428_ = ((lean_object*)(l_Lean_MVarId_getNondepPropHyps___closed__1));
v_candidates_2429_ = l_Lean_instEmptyCollectionFVarIdHashSet;
lean_inc(v_mvarId_2421_);
v___f_2430_ = lean_alloc_closure((void*)(l_Lean_MVarId_getNondepPropHyps___lam__2___boxed), 9, 4);
lean_closure_set(v___f_2430_, 0, v_candidates_2429_);
lean_closure_set(v___f_2430_, 1, v_mvarId_2421_);
lean_closure_set(v___f_2430_, 2, v___f_2428_);
lean_closure_set(v___f_2430_, 3, v___f_2427_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_admit_spec__1___redArg(v_mvarId_2421_, v___f_2430_, v_a_2422_, v_a_2423_, v_a_2424_, v_a_2425_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_getNondepPropHyps___boxed(lean_object* v_mvarId_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_, lean_object* v_a_2436_, lean_object* v_a_2437_, lean_object* v_a_2438_){
_start:
{
lean_object* v_res_2439_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getNondepPropHyps(v_mvarId_2433_, v_a_2434_, v_a_2435_, v_a_2436_, v_a_2437_);
v_res_2439_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2439_, 0, _res.v0);
}
lean_dec(v_a_2437_);
lean_dec_ref(v_a_2436_);
lean_dec(v_a_2435_);
lean_dec_ref(v_a_2434_);
return v_res_2439_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0(lean_object* v_00_u03b2_2440_, lean_object* v_m_2441_, lean_object* v_a_2442_){
_start:
{
lean_object* v___x_2443_; 
v___x_2443_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0___redArg(v_m_2441_, v_a_2442_);
return v___x_2443_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0___boxed(lean_object* v_00_u03b2_2444_, lean_object* v_m_2445_, lean_object* v_a_2446_){
_start:
{
lean_object* v_res_2447_; 
v_res_2447_ = l_Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0(v_00_u03b2_2444_, v_m_2445_, v_a_2446_);
lean_dec(v_a_2446_);
return v_res_2447_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2(lean_object* v_00_u03b2_2448_, lean_object* v_m_2449_, lean_object* v_a_2450_, lean_object* v_b_2451_){
_start:
{
lean_object* v___x_2452_; 
v___x_2452_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2___redArg(v_m_2449_, v_a_2450_, v_b_2451_);
return v___x_2452_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_MVarId_getNondepPropHyps_spec__4(lean_object* v_00_u03b2_2453_, lean_object* v_m_2454_, lean_object* v_a_2455_){
_start:
{
uint8_t v___x_2456_; 
v___x_2456_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_MVarId_getNondepPropHyps_spec__4___redArg(v_m_2454_, v_a_2455_);
return v___x_2456_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_MVarId_getNondepPropHyps_spec__4___boxed(lean_object* v_00_u03b2_2457_, lean_object* v_m_2458_, lean_object* v_a_2459_){
_start:
{
uint8_t v_res_2460_; lean_object* v_r_2461_; 
v_res_2460_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_MVarId_getNondepPropHyps_spec__4(v_00_u03b2_2457_, v_m_2458_, v_a_2459_);
lean_dec(v_a_2459_);
lean_dec_ref(v_m_2458_);
v_r_2461_ = lean_box(v_res_2460_);
return v_r_2461_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__0(lean_object* v_00_u03b2_2462_, lean_object* v_a_2463_, lean_object* v_x_2464_){
_start:
{
uint8_t v___x_2465_; 
v___x_2465_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__0___redArg(v_a_2463_, v_x_2464_);
return v___x_2465_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2466_, lean_object* v_a_2467_, lean_object* v_x_2468_){
_start:
{
uint8_t v_res_2469_; lean_object* v_r_2470_; 
v_res_2469_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__0(v_00_u03b2_2466_, v_a_2467_, v_x_2468_);
lean_dec(v_x_2468_);
lean_dec(v_a_2467_);
v_r_2470_ = lean_box(v_res_2469_);
return v_r_2470_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__1(lean_object* v_00_u03b2_2471_, lean_object* v_a_2472_, lean_object* v_x_2473_){
_start:
{
lean_object* v___x_2474_; 
v___x_2474_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__1___redArg(v_a_2472_, v_x_2473_);
return v___x_2474_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__1___boxed(lean_object* v_00_u03b2_2475_, lean_object* v_a_2476_, lean_object* v_x_2477_){
_start:
{
lean_object* v_res_2478_; 
v_res_2478_ = l_Std_DHashMap_Internal_AssocList_erase___at___00Std_DHashMap_Internal_Raw_u2080_erase___at___00Lean_MVarId_getNondepPropHyps_spec__0_spec__1(v_00_u03b2_2475_, v_a_2476_, v_x_2477_);
lean_dec(v_a_2476_);
return v_res_2478_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__4(lean_object* v_e_2479_, lean_object* v_a_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_){
_start:
{
return l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__4___redArg(v_e_2479_, v_a_2480_);
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__4___boxed(lean_object* v_e_2489_, lean_object* v_a_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_){
_start:
{
lean_object* v_res_2497_; 
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_visited___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__4(v_e_2489_, v_a_2490_, v___y_2491_, v___y_2492_, v___y_2493_, v___y_2494_, v___y_2495_);
v_res_2497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2497_, 0, _res.v0);
}
lean_dec(v___y_2495_);
lean_dec_ref(v___y_2494_);
lean_dec(v___y_2493_);
lean_dec_ref(v___y_2492_);
lean_dec(v___y_2491_);
lean_dec(v_a_2490_);
return v_res_2497_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5(lean_object* v_00_u03b2_2498_, lean_object* v_data_2499_){
_start:
{
lean_object* v___x_2500_; 
v___x_2500_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5___redArg(v_data_2499_);
return v___x_2500_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5(lean_object* v_e_2501_, lean_object* v_a_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_){
_start:
{
return l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5___redArg(v_e_2501_, v_a_2502_);
}
}
LEAN_EXPORT lean_object* l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5___boxed(lean_object* v_e_2511_, lean_object* v_a_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_, lean_object* v___y_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_){
_start:
{
lean_object* v_res_2519_; 
{
struct lean_results_1 _res = l_Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5(v_e_2511_, v_a_2512_, v___y_2513_, v___y_2514_, v___y_2515_, v___y_2516_, v___y_2517_);
v_res_2519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2519_, 0, _res.v0);
}
lean_dec(v___y_2517_);
lean_dec_ref(v___y_2516_);
lean_dec(v___y_2515_);
lean_dec_ref(v___y_2514_);
lean_dec(v___y_2513_);
lean_dec(v_a_2512_);
return v_res_2519_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5_spec__8(lean_object* v_00_u03b2_2520_, lean_object* v_i_2521_, lean_object* v_source_2522_, lean_object* v_target_2523_){
_start:
{
lean_object* v___x_2524_; 
v___x_2524_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5_spec__8___redArg(v_i_2521_, v_source_2522_, v_target_2523_);
return v___x_2524_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12_spec__21(lean_object* v_a_2525_, lean_object* v_as_2526_, size_t v_sz_2527_, size_t v_i_2528_, lean_object* v_b_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_, lean_object* v___y_2533_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12_spec__21___redArg(v_a_2525_, v_as_2526_, v_sz_2527_, v_i_2528_, v_b_2529_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12_spec__21___boxed(lean_object* v_a_2537_, lean_object* v_as_2538_, lean_object* v_sz_2539_, lean_object* v_i_2540_, lean_object* v_b_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_){
_start:
{
size_t v_sz_boxed_2547_; size_t v_i_boxed_2548_; lean_object* v_res_2549_; 
v_sz_boxed_2547_ = lean_unbox_usize(v_sz_2539_);
lean_dec(v_sz_2539_);
v_i_boxed_2548_ = lean_unbox_usize(v_i_2540_);
lean_dec(v_i_2540_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__12_spec__21(v_a_2537_, v_as_2538_, v_sz_boxed_2547_, v_i_boxed_2548_, v_b_2541_, v___y_2542_, v___y_2543_, v___y_2544_, v___y_2545_);
v_res_2549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2549_, 0, _res.v0);
}
lean_dec(v___y_2545_);
lean_dec_ref(v___y_2544_);
lean_dec(v___y_2543_);
lean_dec_ref(v___y_2542_);
lean_dec_ref(v_as_2538_);
lean_dec_ref(v_a_2537_);
return v_res_2549_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10(lean_object* v_00_u03b2_2550_, lean_object* v_m_2551_, lean_object* v_a_2552_){
_start:
{
uint8_t v___x_2553_; 
v___x_2553_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10___redArg(v_m_2551_, v_a_2552_);
return v___x_2553_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10___boxed(lean_object* v_00_u03b2_2554_, lean_object* v_m_2555_, lean_object* v_a_2556_){
_start:
{
uint8_t v_res_2557_; lean_object* v_r_2558_; 
v_res_2557_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10(v_00_u03b2_2554_, v_m_2555_, v_a_2556_);
lean_dec_ref(v_a_2556_);
lean_dec_ref(v_m_2555_);
v_r_2558_ = lean_box(v_res_2557_);
return v_r_2558_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11(lean_object* v_00_u03b2_2559_, lean_object* v_m_2560_, lean_object* v_a_2561_, lean_object* v_b_2562_){
_start:
{
lean_object* v___x_2563_; 
v___x_2563_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11___redArg(v_m_2560_, v_a_2561_, v_b_2562_);
return v___x_2563_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5_spec__8_spec__14(lean_object* v_00_u03b2_2564_, lean_object* v_x_2565_, lean_object* v_x_2566_){
_start:
{
lean_object* v___x_2567_; 
v___x_2567_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_MVarId_getNondepPropHyps_spec__2_spec__5_spec__8_spec__14___redArg(v_x_2565_, v_x_2566_);
return v___x_2567_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19_spec__24(lean_object* v_a_2568_, lean_object* v_as_2569_, size_t v_sz_2570_, size_t v_i_2571_, lean_object* v_b_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19_spec__24___redArg(v_a_2568_, v_as_2569_, v_sz_2570_, v_i_2571_, v_b_2572_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19_spec__24___boxed(lean_object* v_a_2580_, lean_object* v_as_2581_, lean_object* v_sz_2582_, lean_object* v_i_2583_, lean_object* v_b_2584_, lean_object* v___y_2585_, lean_object* v___y_2586_, lean_object* v___y_2587_, lean_object* v___y_2588_, lean_object* v___y_2589_){
_start:
{
size_t v_sz_boxed_2590_; size_t v_i_boxed_2591_; lean_object* v_res_2592_; 
v_sz_boxed_2590_ = lean_unbox_usize(v_sz_2582_);
lean_dec(v_sz_2582_);
v_i_boxed_2591_ = lean_unbox_usize(v_i_2583_);
lean_dec(v_i_2583_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_getNondepPropHyps_spec__5_spec__11_spec__19_spec__24(v_a_2580_, v_as_2581_, v_sz_boxed_2590_, v_i_boxed_2591_, v_b_2584_, v___y_2585_, v___y_2586_, v___y_2587_, v___y_2588_);
v_res_2592_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2592_, 0, _res.v0);
}
lean_dec(v___y_2588_);
lean_dec_ref(v___y_2587_);
lean_dec(v___y_2586_);
lean_dec_ref(v___y_2585_);
lean_dec_ref(v_as_2581_);
lean_dec_ref(v_a_2580_);
return v_res_2592_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10_spec__16(lean_object* v_00_u03b2_2593_, lean_object* v_a_2594_, lean_object* v_x_2595_){
_start:
{
uint8_t v___x_2596_; 
v___x_2596_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10_spec__16___redArg(v_a_2594_, v_x_2595_);
return v___x_2596_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10_spec__16___boxed(lean_object* v_00_u03b2_2597_, lean_object* v_a_2598_, lean_object* v_x_2599_){
_start:
{
uint8_t v_res_2600_; lean_object* v_r_2601_; 
v_res_2600_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__10_spec__16(v_00_u03b2_2597_, v_a_2598_, v_x_2599_);
lean_dec(v_x_2599_);
lean_dec_ref(v_a_2598_);
v_r_2601_ = lean_box(v_res_2600_);
return v_r_2601_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18(lean_object* v_00_u03b2_2602_, lean_object* v_data_2603_){
_start:
{
lean_object* v___x_2604_; 
v___x_2604_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18___redArg(v_data_2603_);
return v___x_2604_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18_spec__26(lean_object* v_00_u03b2_2605_, lean_object* v_i_2606_, lean_object* v_source_2607_, lean_object* v_target_2608_){
_start:
{
lean_object* v___x_2609_; 
v___x_2609_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18_spec__26___redArg(v_i_2606_, v_source_2607_, v_target_2608_);
return v___x_2609_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18_spec__26_spec__30(lean_object* v_00_u03b2_2610_, lean_object* v_x_2611_, lean_object* v_x_2612_){
_start:
{
lean_object* v___x_2613_; 
v___x_2613_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lean_ForEachExprWhere_checked___at___00__private_Lean_Util_ForEachExprWhere_0__Lean_ForEachExprWhere_visit_go___at___00Lean_ForEachExprWhere_visit___at___00Lean_MVarId_getNondepPropHyps_spec__1_spec__3_spec__5_spec__11_spec__18_spec__26_spec__30___redArg(v_x_2611_, v_x_2612_);
return v___x_2613_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_2619_; lean_object* v___x_2620_; 
v___x_2619_ = l_Lean_maxRecDepthErrorMessage;
v___x_2620_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2620_, 0, v___x_2619_);
return v___x_2620_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__4(void){
_start:
{
lean_object* v___x_2621_; lean_object* v___x_2622_; 
v___x_2621_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__3, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__3_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__3);
v___x_2622_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2622_, 0, v___x_2621_);
return v___x_2622_;
}
}
static lean_object* _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__5(void){
_start:
{
lean_object* v___x_2623_; lean_object* v___x_2624_; lean_object* v___x_2625_; 
v___x_2623_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__4, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__4_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__4);
v___x_2624_ = ((lean_object*)(l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__2));
v___x_2625_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2625_, 0, v___x_2624_);
lean_ctor_set(v___x_2625_, 1, v___x_2623_);
return v___x_2625_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg(lean_object* v_ref_2626_){
_start:
{
lean_object* v___x_2628_; lean_object* v___x_2629_; uint8_t v_tag_2630_; 
v___x_2628_ = lean_obj_once(&l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__5, &l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__5_once, _init_l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___closed__5);
v___x_2629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2629_, 0, v_ref_2626_);
lean_ctor_set(v___x_2629_, 1, v___x_2628_);
v_tag_2630_ = 1;
struct lean_results_1 _res = {v___x_2629_, v_tag_2630_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg___boxed(lean_object* v_ref_2631_, lean_object* v___y_2632_){
_start:
{
lean_object* v_res_2633_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg(v_ref_2631_);
v_res_2633_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2633_, 0, _res.v0);
}
return v_res_2633_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1(lean_object* v_00_u03b1_2634_, lean_object* v_ref_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_){
_start:
{
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg(v_ref_2635_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___boxed(lean_object* v_00_u03b1_2644_, lean_object* v_ref_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_){
_start:
{
lean_object* v_res_2652_; 
{
struct lean_results_1 _res = l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1(v_00_u03b1_2644_, v_ref_2645_, v___y_2646_, v___y_2647_, v___y_2648_, v___y_2649_, v___y_2650_);
v_res_2652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2652_, 0, _res.v0);
}
lean_dec(v___y_2650_);
lean_dec_ref(v___y_2649_);
lean_dec(v___y_2648_);
lean_dec_ref(v___y_2647_);
lean_dec(v___y_2646_);
return v_res_2652_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go(lean_object* v_x_2653_, lean_object* v_mvarId_2654_, lean_object* v_a_2655_, lean_object* v_a_2656_, lean_object* v_a_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_){
_start:
{
lean_object* v_toCold_2661_; lean_object* v_currRecDepth_2662_; lean_object* v_ref_2663_; uint16_t v_optionFlags_2664_; uint8_t v_suppressElabErrors_2665_; uint8_t v_checkDeprecated_2666_; uint8_t v_isRecordingDeps_2667_; lean_object* v_maxRecDepth_2684_; lean_object* v___x_2685_; uint8_t v___x_2686_; 
v_toCold_2661_ = lean_ctor_get(v_a_2658_, 0);
v_currRecDepth_2662_ = lean_ctor_get(v_a_2658_, 1);
v_ref_2663_ = lean_ctor_get(v_a_2658_, 2);
v_optionFlags_2664_ = lean_ctor_get_uint16(v_a_2658_, sizeof(void*)*3);
v_suppressElabErrors_2665_ = lean_ctor_get_uint8(v_a_2658_, sizeof(void*)*3 + 2);
v_checkDeprecated_2666_ = lean_ctor_get_uint8(v_a_2658_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2667_ = lean_ctor_get_uint8(v_a_2658_, sizeof(void*)*3 + 4);
v_maxRecDepth_2684_ = lean_ctor_get(v_toCold_2661_, 3);
v___x_2685_ = lean_unsigned_to_nat(0u);
v___x_2686_ = lean_nat_dec_eq(v_maxRecDepth_2684_, v___x_2685_);
if (v___x_2686_ == 0)
{
uint8_t v___x_2687_; 
v___x_2687_ = lean_nat_dec_eq(v_currRecDepth_2662_, v_maxRecDepth_2684_);
if (v___x_2687_ == 0)
{
goto v___jp_2668_;
}
else
{
lean_dec(v_mvarId_2654_);
lean_dec_ref(v_x_2653_);
lean_inc(v_ref_2663_);
return l_Lean_throwMaxRecDepthAt___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__1___redArg(v_ref_2663_);
}
}
else
{
goto v___jp_2668_;
}
v___jp_2668_:
{
lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___x_2672_; 
v___x_2669_ = lean_unsigned_to_nat(1u);
v___x_2670_ = lean_nat_add(v_currRecDepth_2662_, v___x_2669_);
lean_inc(v_ref_2663_);
lean_inc_ref(v_toCold_2661_);
v___x_2671_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2671_, 0, v_toCold_2661_);
lean_ctor_set(v___x_2671_, 1, v___x_2670_);
lean_ctor_set(v___x_2671_, 2, v_ref_2663_);
lean_ctor_set_uint16(v___x_2671_, sizeof(void*)*3, v_optionFlags_2664_);
lean_ctor_set_uint8(v___x_2671_, sizeof(void*)*3 + 2, v_suppressElabErrors_2665_);
lean_ctor_set_uint8(v___x_2671_, sizeof(void*)*3 + 3, v_checkDeprecated_2666_);
lean_ctor_set_uint8(v___x_2671_, sizeof(void*)*3 + 4, v_isRecordingDeps_2667_);
lean_inc_ref(v_x_2653_);
lean_inc(v_a_2659_);
lean_inc_ref(v___x_2671_);
lean_inc(v_a_2657_);
lean_inc_ref(v_a_2656_);
lean_inc(v_mvarId_2654_);
v___x_2672_ = lean_apply_6(v_x_2653_, v_mvarId_2654_, v_a_2656_, v_a_2657_, v___x_2671_, v_a_2659_, lean_box(0));
if (lean_ptr_tag(v___x_2672_) == 0)
{
lean_object* v_a_2673_; 
v_a_2673_ = lean_ctor_get(v___x_2672_, 0);
lean_inc(v_a_2673_);
lean_dec_ref_known(v___x_2672_, 1);
if (!lean_is_scalar(v_a_2673_))
{
lean_object* v_val_2679_; lean_object* v___y_2680_; uint8_t v___y_2681_; 
lean_dec(v_mvarId_2654_);
v_val_2679_ = lean_ctor_get(v_a_2673_, 0);
lean_inc(v_val_2679_);
lean_dec_ref_known(v_a_2673_, 1);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__0(v_x_2653_, v_val_2679_, v_a_2655_, v_a_2656_, v_a_2657_, v___x_2671_, v_a_2659_);
v___y_2680_ = _res.v0;
v___y_2681_ = _res.v1;
}
lean_dec_ref_known(v___x_2671_, 3);
struct lean_results_1 _res = {v___y_2680_, v___y_2681_};
return _res;
}
else
{
lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___x_2677_; uint8_t v_tag_2678_; 
lean_dec_ref_known(v___x_2671_, 3);
lean_dec_ref(v_x_2653_);
v___x_2674_ = lean_st_ref_take(v_a_2655_);
v___x_2675_ = lean_box(0);
v___x_2676_ = lean_array_push(v___x_2674_, v_mvarId_2654_);
v___x_2677_ = lean_st_ref_put(v_a_2655_, v___x_2676_);
v_tag_2678_ = 0;
struct lean_results_1 _res = {v___x_2675_, v_tag_2678_};
return _res;
}
}
else
{
lean_object* v_a_2682_; uint8_t v_tag_2683_; 
lean_dec_ref_known(v___x_2671_, 3);
lean_dec(v_mvarId_2654_);
lean_dec_ref(v_x_2653_);
v_a_2682_ = lean_ctor_get(v___x_2672_, 0);
lean_inc(v_a_2682_);
lean_dec_ref_known(v___x_2672_, 1);
v_tag_2683_ = 1;
struct lean_results_1 _res = {v_a_2682_, v_tag_2683_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__0(lean_object* v_x_2690_, lean_object* v_as_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_){
_start:
{
if (!lean_is_scalar(v_as_2691_))
{
lean_object* v_head_2700_; lean_object* v_tail_2701_; lean_object* v___y_2702_; uint8_t v___y_2703_; 
v_head_2700_ = lean_ctor_get(v_as_2691_, 0);
lean_inc(v_head_2700_);
v_tail_2701_ = lean_ctor_get(v_as_2691_, 1);
lean_inc(v_tail_2701_);
lean_dec_ref_known(v_as_2691_, 2);
lean_inc_ref(v_x_2690_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go(v_x_2690_, v_head_2700_, v___y_2692_, v___y_2693_, v___y_2694_, v___y_2695_, v___y_2696_);
v___y_2702_ = _res.v0;
v___y_2703_ = _res.v1;
}
if (v___y_2703_ == 0)
{
lean_dec(v___y_2702_);
v_as_2691_ = v_tail_2701_;
goto _start;
}
else
{
lean_dec(v_tail_2701_);
lean_dec_ref(v_x_2690_);
struct lean_results_1 _res = {v___y_2702_, v___y_2703_};
return _res;
}
}
else
{
lean_object* v___x_2698_; uint8_t v_tag_2699_; 
lean_dec_ref(v_x_2690_);
v___x_2698_ = lean_box(0);
v_tag_2699_ = 0;
struct lean_results_1 _res = {v___x_2698_, v_tag_2699_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__0___boxed(lean_object* v_x_2706_, lean_object* v_as_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_){
_start:
{
lean_object* v_res_2714_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go_spec__0(v_x_2706_, v_as_2707_, v___y_2708_, v___y_2709_, v___y_2710_, v___y_2711_, v___y_2712_);
v_res_2714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2714_, 0, _res.v0);
}
lean_dec(v___y_2712_);
lean_dec_ref(v___y_2711_);
lean_dec(v___y_2710_);
lean_dec_ref(v___y_2709_);
lean_dec(v___y_2708_);
return v_res_2714_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go___boxed(lean_object* v_x_2715_, lean_object* v_mvarId_2716_, lean_object* v_a_2717_, lean_object* v_a_2718_, lean_object* v_a_2719_, lean_object* v_a_2720_, lean_object* v_a_2721_, lean_object* v_a_2722_){
_start:
{
lean_object* v_res_2723_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go(v_x_2715_, v_mvarId_2716_, v_a_2717_, v_a_2718_, v_a_2719_, v_a_2720_, v_a_2721_);
v_res_2723_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2723_, 0, _res.v0);
}
lean_dec(v_a_2721_);
lean_dec_ref(v_a_2720_);
lean_dec(v_a_2719_);
lean_dec_ref(v_a_2718_);
lean_dec(v_a_2717_);
return v_res_2723_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_saturate(lean_object* v_mvarId_2724_, lean_object* v_x_2725_, lean_object* v_a_2726_, lean_object* v_a_2727_, lean_object* v_a_2728_, lean_object* v_a_2729_){
_start:
{
lean_object* v___x_2731_; lean_object* v___x_2732_; lean_object* v___y_2733_; uint8_t v___y_2734_; 
v___x_2731_ = ((lean_object*)(l_Lean_MVarId_getNondepPropHyps___lam__2___closed__0));
v___x_2732_ = lean_st_mk_ref(v___x_2731_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_saturate_go(v_x_2725_, v_mvarId_2724_, v___x_2732_, v_a_2726_, v_a_2727_, v_a_2728_, v_a_2729_);
v___y_2733_ = _res.v0;
v___y_2734_ = _res.v1;
}
if (v___y_2734_ == 0)
{
lean_object* v___x_2735_; lean_object* v___x_2736_; uint8_t v_tag_2737_; 
lean_dec(v___y_2733_);
v___x_2735_ = lean_st_ref_get(v___x_2732_);
lean_dec(v___x_2732_);
v___x_2736_ = lean_array_to_list(v___x_2735_);
v_tag_2737_ = 0;
struct lean_results_1 _res = {v___x_2736_, v_tag_2737_};
return _res;
}
else
{
uint8_t v_tag_2738_; 
lean_dec(v___x_2732_);
v_tag_2738_ = 1;
struct lean_results_1 _res = {v___y_2733_, v_tag_2738_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_saturate___boxed(lean_object* v_mvarId_2739_, lean_object* v_x_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_, lean_object* v_a_2745_){
_start:
{
lean_object* v_res_2746_; 
{
struct lean_results_1 _res = l_Lean_Meta_saturate(v_mvarId_2739_, v_x_2740_, v_a_2741_, v_a_2742_, v_a_2743_, v_a_2744_);
v_res_2746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2746_, 0, _res.v0);
}
lean_dec(v_a_2744_);
lean_dec_ref(v_a_2743_);
lean_dec(v_a_2742_);
lean_dec_ref(v_a_2741_);
return v_res_2746_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_exactlyOne(lean_object* v_mvarIds_2747_, lean_object* v_msg_2748_, lean_object* v_a_2749_, lean_object* v_a_2750_, lean_object* v_a_2751_, lean_object* v_a_2752_){
_start:
{
if (lean_obj_tag(v_mvarIds_2747_) == 1)
{
lean_object* v_tail_2754_; 
v_tail_2754_ = lean_ctor_get(v_mvarIds_2747_, 1);
if (lean_obj_tag(v_tail_2754_) == 0)
{
lean_object* v_head_2755_; uint8_t v_tag_2756_; 
lean_dec_ref(v_msg_2748_);
v_head_2755_ = lean_ctor_get(v_mvarIds_2747_, 0);
v_tag_2756_ = 0;
lean_inc(v_head_2755_);
struct lean_results_1 _res = {v_head_2755_, v_tag_2756_};
return _res;
}
else
{
return l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0___redArg(v_msg_2748_, v_a_2749_, v_a_2750_, v_a_2751_, v_a_2752_);
}
}
else
{
return l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0___redArg(v_msg_2748_, v_a_2749_, v_a_2750_, v_a_2751_, v_a_2752_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_exactlyOne___boxed(lean_object* v_mvarIds_2761_, lean_object* v_msg_2762_, lean_object* v_a_2763_, lean_object* v_a_2764_, lean_object* v_a_2765_, lean_object* v_a_2766_, lean_object* v_a_2767_){
_start:
{
lean_object* v_res_2768_; 
{
struct lean_results_1 _res = l_Lean_Meta_exactlyOne(v_mvarIds_2761_, v_msg_2762_, v_a_2763_, v_a_2764_, v_a_2765_, v_a_2766_);
v_res_2768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2768_, 0, _res.v0);
}
lean_dec(v_a_2766_);
lean_dec_ref(v_a_2765_);
lean_dec(v_a_2764_);
lean_dec_ref(v_a_2763_);
lean_dec(v_mvarIds_2761_);
return v_res_2768_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ensureAtMostOne(lean_object* v_mvarIds_2769_, lean_object* v_msg_2770_, lean_object* v_a_2771_, lean_object* v_a_2772_, lean_object* v_a_2773_, lean_object* v_a_2774_){
_start:
{
if (!lean_is_scalar(v_mvarIds_2769_))
{
lean_object* v_tail_2778_; 
v_tail_2778_ = lean_ctor_get(v_mvarIds_2769_, 1);
if (lean_obj_tag(v_tail_2778_) == 0)
{
lean_object* v_head_2779_; lean_object* v___x_2780_; uint8_t v_tag_2781_; 
lean_dec_ref(v_msg_2770_);
v_head_2779_ = lean_ctor_get(v_mvarIds_2769_, 0);
lean_inc(v_head_2779_);
v___x_2780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2780_, 0, v_head_2779_);
v_tag_2781_ = 0;
struct lean_results_1 _res = {v___x_2780_, v_tag_2781_};
return _res;
}
else
{
return l_Lean_throwError___at___00Lean_Meta_throwTacticEx_spec__0___redArg(v_msg_2770_, v_a_2771_, v_a_2772_, v_a_2773_, v_a_2774_);
}
}
else
{
lean_object* v___x_2776_; uint8_t v_tag_2777_; 
lean_dec_ref(v_msg_2770_);
v___x_2776_ = lean_box(0);
v_tag_2777_ = 0;
struct lean_results_1 _res = {v___x_2776_, v_tag_2777_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ensureAtMostOne___boxed(lean_object* v_mvarIds_2784_, lean_object* v_msg_2785_, lean_object* v_a_2786_, lean_object* v_a_2787_, lean_object* v_a_2788_, lean_object* v_a_2789_, lean_object* v_a_2790_){
_start:
{
lean_object* v_res_2791_; 
{
struct lean_results_1 _res = l_Lean_Meta_ensureAtMostOne(v_mvarIds_2784_, v_msg_2785_, v_a_2786_, v_a_2787_, v_a_2788_, v_a_2789_);
v_res_2791_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2791_, 0, _res.v0);
}
lean_dec(v_a_2789_);
lean_dec_ref(v_a_2788_);
lean_dec(v_a_2787_);
lean_dec_ref(v_a_2786_);
lean_dec(v_mvarIds_2784_);
return v_res_2791_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__2_spec__3(lean_object* v_as_2792_, size_t v_sz_2793_, size_t v_i_2794_, lean_object* v_b_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_){
_start:
{
uint8_t v___x_2801_; 
v___x_2801_ = lean_usize_dec_lt(v_i_2794_, v_sz_2793_);
if (v___x_2801_ == 0)
{
uint8_t v_tag_2802_; 
v_tag_2802_ = 0;
struct lean_results_1 _res = {v_b_2795_, v_tag_2802_};
return _res;
}
else
{
lean_object* v_snd_2803_; lean_object* v___x_2805_; uint8_t v_isShared_2806_; uint8_t v_isSharedCheck_2827_; 
v_snd_2803_ = lean_ctor_get(v_b_2795_, 1);
v_isSharedCheck_2827_ = !lean_is_exclusive(v_b_2795_);
if (v_isSharedCheck_2827_ == 0)
{
lean_object* v_unused_2828_; 
v_unused_2828_ = lean_ctor_get(v_b_2795_, 0);
lean_dec(v_unused_2828_);
v___x_2805_ = v_b_2795_;
v_isShared_2806_ = v_isSharedCheck_2827_;
goto v_resetjp_2804_;
}
else
{
lean_inc(v_snd_2803_);
lean_dec(v_b_2795_);
v___x_2805_ = lean_box(0);
v_isShared_2806_ = v_isSharedCheck_2827_;
goto v_resetjp_2804_;
}
v_resetjp_2804_:
{
lean_object* v___x_2807_; lean_object* v_a_2809_; lean_object* v_a_2817_; 
v___x_2807_ = lean_box(0);
v_a_2817_ = lean_array_uget_borrowed(v_as_2792_, v_i_2794_);
if (!lean_is_scalar(v_a_2817_))
{
lean_object* v_val_2818_; uint8_t v___x_2819_; 
v_val_2818_ = lean_ctor_get(v_a_2817_, 0);
v___x_2819_ = l_Lean_LocalDecl_isImplementationDetail(v_val_2818_);
if (v___x_2819_ == 0)
{
lean_object* v___x_2820_; lean_object* v___y_2821_; uint8_t v___y_2822_; 
v___x_2820_ = l_Lean_LocalDecl_type(v_val_2818_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_2820_, v___y_2796_, v___y_2797_, v___y_2798_, v___y_2799_);
v___y_2821_ = _res.v0;
v___y_2822_ = _res.v1;
}
if (v___y_2822_ == 0)
{
uint8_t v___x_2823_; 
v___x_2823_ = lean_unbox(v___y_2821_);
lean_dec(v___y_2821_);
if (v___x_2823_ == 0)
{
v_a_2809_ = v_snd_2803_;
goto v___jp_2808_;
}
else
{
lean_object* v___x_2824_; lean_object* v___x_2825_; 
v___x_2824_ = l_Lean_LocalDecl_fvarId(v_val_2818_);
v___x_2825_ = lean_array_push(v_snd_2803_, v___x_2824_);
v_a_2809_ = v___x_2825_;
goto v___jp_2808_;
}
}
else
{
uint8_t v_tag_2826_; 
lean_del_object(v___x_2805_);
lean_dec(v_snd_2803_);
v_tag_2826_ = 1;
struct lean_results_1 _res = {v___y_2821_, v_tag_2826_};
return _res;
}
}
else
{
v_a_2809_ = v_snd_2803_;
goto v___jp_2808_;
}
}
else
{
v_a_2809_ = v_snd_2803_;
goto v___jp_2808_;
}
v___jp_2808_:
{
lean_object* v___x_2811_; 
if (v_isShared_2806_ == 0)
{
lean_ctor_set(v___x_2805_, 1, v_a_2809_);
lean_ctor_set(v___x_2805_, 0, v___x_2807_);
v___x_2811_ = v___x_2805_;
goto v_reusejp_2810_;
}
else
{
lean_object* v_reuseFailAlloc_2816_; 
v_reuseFailAlloc_2816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2816_, 0, v___x_2807_);
lean_ctor_set(v_reuseFailAlloc_2816_, 1, v_a_2809_);
v___x_2811_ = v_reuseFailAlloc_2816_;
goto v_reusejp_2810_;
}
v_reusejp_2810_:
{
size_t v___x_2812_; size_t v___x_2813_; 
v___x_2812_ = ((size_t)1ULL);
v___x_2813_ = lean_usize_add(v_i_2794_, v___x_2812_);
v_i_2794_ = v___x_2813_;
v_b_2795_ = v___x_2811_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__2_spec__3___boxed(lean_object* v_as_2829_, lean_object* v_sz_2830_, lean_object* v_i_2831_, lean_object* v_b_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_, lean_object* v___y_2837_){
_start:
{
size_t v_sz_boxed_2838_; size_t v_i_boxed_2839_; lean_object* v_res_2840_; 
v_sz_boxed_2838_ = lean_unbox_usize(v_sz_2830_);
lean_dec(v_sz_2830_);
v_i_boxed_2839_ = lean_unbox_usize(v_i_2831_);
lean_dec(v_i_2831_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__2_spec__3(v_as_2829_, v_sz_boxed_2838_, v_i_boxed_2839_, v_b_2832_, v___y_2833_, v___y_2834_, v___y_2835_, v___y_2836_);
v_res_2840_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2840_, 0, _res.v0);
}
lean_dec(v___y_2836_);
lean_dec_ref(v___y_2835_);
lean_dec(v___y_2834_);
lean_dec_ref(v___y_2833_);
lean_dec_ref(v_as_2829_);
return v_res_2840_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__2(lean_object* v_as_2841_, size_t v_sz_2842_, size_t v_i_2843_, lean_object* v_b_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_){
_start:
{
uint8_t v___x_2850_; 
v___x_2850_ = lean_usize_dec_lt(v_i_2843_, v_sz_2842_);
if (v___x_2850_ == 0)
{
uint8_t v_tag_2851_; 
v_tag_2851_ = 0;
struct lean_results_1 _res = {v_b_2844_, v_tag_2851_};
return _res;
}
else
{
lean_object* v_snd_2852_; lean_object* v___x_2854_; uint8_t v_isShared_2855_; uint8_t v_isSharedCheck_2876_; 
v_snd_2852_ = lean_ctor_get(v_b_2844_, 1);
v_isSharedCheck_2876_ = !lean_is_exclusive(v_b_2844_);
if (v_isSharedCheck_2876_ == 0)
{
lean_object* v_unused_2877_; 
v_unused_2877_ = lean_ctor_get(v_b_2844_, 0);
lean_dec(v_unused_2877_);
v___x_2854_ = v_b_2844_;
v_isShared_2855_ = v_isSharedCheck_2876_;
goto v_resetjp_2853_;
}
else
{
lean_inc(v_snd_2852_);
lean_dec(v_b_2844_);
v___x_2854_ = lean_box(0);
v_isShared_2855_ = v_isSharedCheck_2876_;
goto v_resetjp_2853_;
}
v_resetjp_2853_:
{
lean_object* v___x_2856_; lean_object* v_a_2858_; lean_object* v_a_2866_; 
v___x_2856_ = lean_box(0);
v_a_2866_ = lean_array_uget_borrowed(v_as_2841_, v_i_2843_);
if (!lean_is_scalar(v_a_2866_))
{
lean_object* v_val_2867_; uint8_t v___x_2868_; 
v_val_2867_ = lean_ctor_get(v_a_2866_, 0);
v___x_2868_ = l_Lean_LocalDecl_isImplementationDetail(v_val_2867_);
if (v___x_2868_ == 0)
{
lean_object* v___x_2869_; lean_object* v___y_2870_; uint8_t v___y_2871_; 
v___x_2869_ = l_Lean_LocalDecl_type(v_val_2867_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_2869_, v___y_2845_, v___y_2846_, v___y_2847_, v___y_2848_);
v___y_2870_ = _res.v0;
v___y_2871_ = _res.v1;
}
if (v___y_2871_ == 0)
{
uint8_t v___x_2872_; 
v___x_2872_ = lean_unbox(v___y_2870_);
lean_dec(v___y_2870_);
if (v___x_2872_ == 0)
{
v_a_2858_ = v_snd_2852_;
goto v___jp_2857_;
}
else
{
lean_object* v___x_2873_; lean_object* v___x_2874_; 
v___x_2873_ = l_Lean_LocalDecl_fvarId(v_val_2867_);
v___x_2874_ = lean_array_push(v_snd_2852_, v___x_2873_);
v_a_2858_ = v___x_2874_;
goto v___jp_2857_;
}
}
else
{
uint8_t v_tag_2875_; 
lean_del_object(v___x_2854_);
lean_dec(v_snd_2852_);
v_tag_2875_ = 1;
struct lean_results_1 _res = {v___y_2870_, v_tag_2875_};
return _res;
}
}
else
{
v_a_2858_ = v_snd_2852_;
goto v___jp_2857_;
}
}
else
{
v_a_2858_ = v_snd_2852_;
goto v___jp_2857_;
}
v___jp_2857_:
{
lean_object* v___x_2860_; 
if (v_isShared_2855_ == 0)
{
lean_ctor_set(v___x_2854_, 1, v_a_2858_);
lean_ctor_set(v___x_2854_, 0, v___x_2856_);
v___x_2860_ = v___x_2854_;
goto v_reusejp_2859_;
}
else
{
lean_object* v_reuseFailAlloc_2865_; 
v_reuseFailAlloc_2865_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2865_, 0, v___x_2856_);
lean_ctor_set(v_reuseFailAlloc_2865_, 1, v_a_2858_);
v___x_2860_ = v_reuseFailAlloc_2865_;
goto v_reusejp_2859_;
}
v_reusejp_2859_:
{
size_t v___x_2861_; size_t v___x_2862_; 
v___x_2861_ = ((size_t)1ULL);
v___x_2862_ = lean_usize_add(v_i_2843_, v___x_2861_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__2_spec__3(v_as_2841_, v_sz_2842_, v___x_2862_, v___x_2860_, v___y_2845_, v___y_2846_, v___y_2847_, v___y_2848_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__2___boxed(lean_object* v_as_2878_, lean_object* v_sz_2879_, lean_object* v_i_2880_, lean_object* v_b_2881_, lean_object* v___y_2882_, lean_object* v___y_2883_, lean_object* v___y_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_){
_start:
{
size_t v_sz_boxed_2887_; size_t v_i_boxed_2888_; lean_object* v_res_2889_; 
v_sz_boxed_2887_ = lean_unbox_usize(v_sz_2879_);
lean_dec(v_sz_2879_);
v_i_boxed_2888_ = lean_unbox_usize(v_i_2880_);
lean_dec(v_i_2880_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__2(v_as_2878_, v_sz_boxed_2887_, v_i_boxed_2888_, v_b_2881_, v___y_2882_, v___y_2883_, v___y_2884_, v___y_2885_);
v_res_2889_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2889_, 0, _res.v0);
}
lean_dec(v___y_2885_);
lean_dec_ref(v___y_2884_);
lean_dec(v___y_2883_);
lean_dec_ref(v___y_2882_);
lean_dec_ref(v_as_2878_);
return v_res_2889_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0(lean_object* v_init_2890_, lean_object* v_n_2891_, lean_object* v_b_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_){
_start:
{
if (lean_ptr_tag(v_n_2891_) == 0)
{
lean_object* v_cs_2898_; lean_object* v___x_2899_; lean_object* v___x_2900_; size_t v_sz_2901_; size_t v___x_2902_; lean_object* v___y_2903_; uint8_t v___y_2904_; 
v_cs_2898_ = lean_ctor_get(v_n_2891_, 0);
v___x_2899_ = lean_box(0);
v___x_2900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2900_, 0, v___x_2899_);
lean_ctor_set(v___x_2900_, 1, v_b_2892_);
v_sz_2901_ = lean_array_size(v_cs_2898_);
v___x_2902_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__1(v_init_2890_, v_cs_2898_, v_sz_2901_, v___x_2902_, v___x_2900_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_);
v___y_2903_ = _res.v0;
v___y_2904_ = _res.v1;
}
if (v___y_2904_ == 0)
{
lean_object* v_fst_2905_; 
v_fst_2905_ = lean_ctor_get(v___y_2903_, 0);
if (!lean_is_scalar(v_fst_2905_))
{
lean_object* v_val_2909_; uint8_t v_tag_2910_; 
lean_inc_ref(v_fst_2905_);
lean_dec(v___y_2903_);
v_val_2909_ = lean_ctor_get(v_fst_2905_, 0);
lean_inc(v_val_2909_);
lean_dec_ref_known(v_fst_2905_, 1);
v_tag_2910_ = 0;
struct lean_results_1 _res = {v_val_2909_, v_tag_2910_};
return _res;
}
else
{
lean_object* v_snd_2906_; lean_object* v___x_2907_; uint8_t v_tag_2908_; 
v_snd_2906_ = lean_ctor_get(v___y_2903_, 1);
lean_inc(v_snd_2906_);
lean_dec(v___y_2903_);
v___x_2907_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2907_, 0, v_snd_2906_);
v_tag_2908_ = 0;
struct lean_results_1 _res = {v___x_2907_, v_tag_2908_};
return _res;
}
}
else
{
uint8_t v_tag_2911_; 
v_tag_2911_ = 1;
struct lean_results_1 _res = {v___y_2903_, v_tag_2911_};
return _res;
}
}
else
{
lean_object* v_vs_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; size_t v_sz_2915_; size_t v___x_2916_; lean_object* v___y_2917_; uint8_t v___y_2918_; 
v_vs_2912_ = lean_ctor_get(v_n_2891_, 0);
v___x_2913_ = lean_box(0);
v___x_2914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2914_, 0, v___x_2913_);
lean_ctor_set(v___x_2914_, 1, v_b_2892_);
v_sz_2915_ = lean_array_size(v_vs_2912_);
v___x_2916_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__2(v_vs_2912_, v_sz_2915_, v___x_2916_, v___x_2914_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_);
v___y_2917_ = _res.v0;
v___y_2918_ = _res.v1;
}
if (v___y_2918_ == 0)
{
lean_object* v_fst_2919_; 
v_fst_2919_ = lean_ctor_get(v___y_2917_, 0);
if (!lean_is_scalar(v_fst_2919_))
{
lean_object* v_val_2923_; uint8_t v_tag_2924_; 
lean_inc_ref(v_fst_2919_);
lean_dec(v___y_2917_);
v_val_2923_ = lean_ctor_get(v_fst_2919_, 0);
lean_inc(v_val_2923_);
lean_dec_ref_known(v_fst_2919_, 1);
v_tag_2924_ = 0;
struct lean_results_1 _res = {v_val_2923_, v_tag_2924_};
return _res;
}
else
{
lean_object* v_snd_2920_; lean_object* v___x_2921_; uint8_t v_tag_2922_; 
v_snd_2920_ = lean_ctor_get(v___y_2917_, 1);
lean_inc(v_snd_2920_);
lean_dec(v___y_2917_);
v___x_2921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2921_, 0, v_snd_2920_);
v_tag_2922_ = 0;
struct lean_results_1 _res = {v___x_2921_, v_tag_2922_};
return _res;
}
}
else
{
uint8_t v_tag_2925_; 
v_tag_2925_ = 1;
struct lean_results_1 _res = {v___y_2917_, v_tag_2925_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__1(lean_object* v_init_2926_, lean_object* v_as_2927_, size_t v_sz_2928_, size_t v_i_2929_, lean_object* v_b_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_){
_start:
{
uint8_t v___x_2936_; 
v___x_2936_ = lean_usize_dec_lt(v_i_2929_, v_sz_2928_);
if (v___x_2936_ == 0)
{
uint8_t v_tag_2937_; 
v_tag_2937_ = 0;
struct lean_results_1 _res = {v_b_2930_, v_tag_2937_};
return _res;
}
else
{
lean_object* v_snd_2938_; lean_object* v___x_2940_; uint8_t v_isShared_2941_; uint8_t v_isSharedCheck_2960_; 
v_snd_2938_ = lean_ctor_get(v_b_2930_, 1);
v_isSharedCheck_2960_ = !lean_is_exclusive(v_b_2930_);
if (v_isSharedCheck_2960_ == 0)
{
lean_object* v_unused_2961_; 
v_unused_2961_ = lean_ctor_get(v_b_2930_, 0);
lean_dec(v_unused_2961_);
v___x_2940_ = v_b_2930_;
v_isShared_2941_ = v_isSharedCheck_2960_;
goto v_resetjp_2939_;
}
else
{
lean_inc(v_snd_2938_);
lean_dec(v_b_2930_);
v___x_2940_ = lean_box(0);
v_isShared_2941_ = v_isSharedCheck_2960_;
goto v_resetjp_2939_;
}
v_resetjp_2939_:
{
lean_object* v___x_2942_; lean_object* v_a_2943_; lean_object* v___y_2944_; uint8_t v___y_2945_; 
v___x_2942_ = lean_box(0);
v_a_2943_ = lean_array_uget_borrowed(v_as_2927_, v_i_2929_);
lean_inc(v_snd_2938_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0(v_init_2926_, v_a_2943_, v_snd_2938_, v___y_2931_, v___y_2932_, v___y_2933_, v___y_2934_);
v___y_2944_ = _res.v0;
v___y_2945_ = _res.v1;
}
if (v___y_2945_ == 0)
{
if (lean_obj_tag(v___y_2944_) == 0)
{
lean_object* v___x_2946_; lean_object* v___x_2948_; 
v___x_2946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2946_, 0, v___y_2944_);
if (v_isShared_2941_ == 0)
{
lean_ctor_set(v___x_2940_, 0, v___x_2946_);
v___x_2948_ = v___x_2940_;
goto v_reusejp_2947_;
}
else
{
lean_object* v_reuseFailAlloc_2950_; 
v_reuseFailAlloc_2950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2950_, 0, v___x_2946_);
lean_ctor_set(v_reuseFailAlloc_2950_, 1, v_snd_2938_);
v___x_2948_ = v_reuseFailAlloc_2950_;
goto v_reusejp_2947_;
}
v_reusejp_2947_:
{
uint8_t v_tag_2949_; 
v_tag_2949_ = 0;
struct lean_results_1 _res = {v___x_2948_, v_tag_2949_};
return _res;
}
}
else
{
lean_object* v_a_2951_; lean_object* v___x_2953_; 
lean_dec(v_snd_2938_);
v_a_2951_ = lean_ctor_get(v___y_2944_, 0);
lean_inc(v_a_2951_);
lean_dec_ref_known(v___y_2944_, 1);
if (v_isShared_2941_ == 0)
{
lean_ctor_set(v___x_2940_, 1, v_a_2951_);
lean_ctor_set(v___x_2940_, 0, v___x_2942_);
v___x_2953_ = v___x_2940_;
goto v_reusejp_2952_;
}
else
{
lean_object* v_reuseFailAlloc_2958_; 
v_reuseFailAlloc_2958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2958_, 0, v___x_2942_);
lean_ctor_set(v_reuseFailAlloc_2958_, 1, v_a_2951_);
v___x_2953_ = v_reuseFailAlloc_2958_;
goto v_reusejp_2952_;
}
v_reusejp_2952_:
{
size_t v___x_2954_; size_t v___x_2955_; 
v___x_2954_ = ((size_t)1ULL);
v___x_2955_ = lean_usize_add(v_i_2929_, v___x_2954_);
v_i_2929_ = v___x_2955_;
v_b_2930_ = v___x_2953_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2959_; 
lean_del_object(v___x_2940_);
lean_dec(v_snd_2938_);
v_tag_2959_ = 1;
struct lean_results_1 _res = {v___y_2944_, v_tag_2959_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__1___boxed(lean_object* v_init_2962_, lean_object* v_as_2963_, lean_object* v_sz_2964_, lean_object* v_i_2965_, lean_object* v_b_2966_, lean_object* v___y_2967_, lean_object* v___y_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_, lean_object* v___y_2971_){
_start:
{
size_t v_sz_boxed_2972_; size_t v_i_boxed_2973_; lean_object* v_res_2974_; 
v_sz_boxed_2972_ = lean_unbox_usize(v_sz_2964_);
lean_dec(v_sz_2964_);
v_i_boxed_2973_ = lean_unbox_usize(v_i_2965_);
lean_dec(v_i_2965_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0_spec__1(v_init_2962_, v_as_2963_, v_sz_boxed_2972_, v_i_boxed_2973_, v_b_2966_, v___y_2967_, v___y_2968_, v___y_2969_, v___y_2970_);
v_res_2974_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2974_, 0, _res.v0);
}
lean_dec(v___y_2970_);
lean_dec_ref(v___y_2969_);
lean_dec(v___y_2968_);
lean_dec_ref(v___y_2967_);
lean_dec_ref(v_as_2963_);
lean_dec_ref(v_init_2962_);
return v_res_2974_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0___boxed(lean_object* v_init_2975_, lean_object* v_n_2976_, lean_object* v_b_2977_, lean_object* v___y_2978_, lean_object* v___y_2979_, lean_object* v___y_2980_, lean_object* v___y_2981_, lean_object* v___y_2982_){
_start:
{
lean_object* v_res_2983_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0(v_init_2975_, v_n_2976_, v_b_2977_, v___y_2978_, v___y_2979_, v___y_2980_, v___y_2981_);
v_res_2983_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2983_, 0, _res.v0);
}
lean_dec(v___y_2981_);
lean_dec_ref(v___y_2980_);
lean_dec(v___y_2979_);
lean_dec_ref(v___y_2978_);
lean_dec_ref(v_n_2976_);
lean_dec_ref(v_init_2975_);
return v_res_2983_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__1_spec__4(lean_object* v_as_2984_, size_t v_sz_2985_, size_t v_i_2986_, lean_object* v_b_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_){
_start:
{
uint8_t v___x_2993_; 
v___x_2993_ = lean_usize_dec_lt(v_i_2986_, v_sz_2985_);
if (v___x_2993_ == 0)
{
uint8_t v_tag_2994_; 
v_tag_2994_ = 0;
struct lean_results_1 _res = {v_b_2987_, v_tag_2994_};
return _res;
}
else
{
lean_object* v_snd_2995_; lean_object* v___x_2997_; uint8_t v_isShared_2998_; uint8_t v_isSharedCheck_3019_; 
v_snd_2995_ = lean_ctor_get(v_b_2987_, 1);
v_isSharedCheck_3019_ = !lean_is_exclusive(v_b_2987_);
if (v_isSharedCheck_3019_ == 0)
{
lean_object* v_unused_3020_; 
v_unused_3020_ = lean_ctor_get(v_b_2987_, 0);
lean_dec(v_unused_3020_);
v___x_2997_ = v_b_2987_;
v_isShared_2998_ = v_isSharedCheck_3019_;
goto v_resetjp_2996_;
}
else
{
lean_inc(v_snd_2995_);
lean_dec(v_b_2987_);
v___x_2997_ = lean_box(0);
v_isShared_2998_ = v_isSharedCheck_3019_;
goto v_resetjp_2996_;
}
v_resetjp_2996_:
{
lean_object* v___x_2999_; lean_object* v_a_3001_; lean_object* v_a_3009_; 
v___x_2999_ = lean_box(0);
v_a_3009_ = lean_array_uget_borrowed(v_as_2984_, v_i_2986_);
if (!lean_is_scalar(v_a_3009_))
{
lean_object* v_val_3010_; uint8_t v___x_3011_; 
v_val_3010_ = lean_ctor_get(v_a_3009_, 0);
v___x_3011_ = l_Lean_LocalDecl_isImplementationDetail(v_val_3010_);
if (v___x_3011_ == 0)
{
lean_object* v___x_3012_; lean_object* v___y_3013_; uint8_t v___y_3014_; 
v___x_3012_ = l_Lean_LocalDecl_type(v_val_3010_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_3012_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_);
v___y_3013_ = _res.v0;
v___y_3014_ = _res.v1;
}
if (v___y_3014_ == 0)
{
uint8_t v___x_3015_; 
v___x_3015_ = lean_unbox(v___y_3013_);
lean_dec(v___y_3013_);
if (v___x_3015_ == 0)
{
v_a_3001_ = v_snd_2995_;
goto v___jp_3000_;
}
else
{
lean_object* v___x_3016_; lean_object* v___x_3017_; 
v___x_3016_ = l_Lean_LocalDecl_fvarId(v_val_3010_);
v___x_3017_ = lean_array_push(v_snd_2995_, v___x_3016_);
v_a_3001_ = v___x_3017_;
goto v___jp_3000_;
}
}
else
{
uint8_t v_tag_3018_; 
lean_del_object(v___x_2997_);
lean_dec(v_snd_2995_);
v_tag_3018_ = 1;
struct lean_results_1 _res = {v___y_3013_, v_tag_3018_};
return _res;
}
}
else
{
v_a_3001_ = v_snd_2995_;
goto v___jp_3000_;
}
}
else
{
v_a_3001_ = v_snd_2995_;
goto v___jp_3000_;
}
v___jp_3000_:
{
lean_object* v___x_3003_; 
if (v_isShared_2998_ == 0)
{
lean_ctor_set(v___x_2997_, 1, v_a_3001_);
lean_ctor_set(v___x_2997_, 0, v___x_2999_);
v___x_3003_ = v___x_2997_;
goto v_reusejp_3002_;
}
else
{
lean_object* v_reuseFailAlloc_3008_; 
v_reuseFailAlloc_3008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3008_, 0, v___x_2999_);
lean_ctor_set(v_reuseFailAlloc_3008_, 1, v_a_3001_);
v___x_3003_ = v_reuseFailAlloc_3008_;
goto v_reusejp_3002_;
}
v_reusejp_3002_:
{
size_t v___x_3004_; size_t v___x_3005_; 
v___x_3004_ = ((size_t)1ULL);
v___x_3005_ = lean_usize_add(v_i_2986_, v___x_3004_);
v_i_2986_ = v___x_3005_;
v_b_2987_ = v___x_3003_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__1_spec__4___boxed(lean_object* v_as_3021_, lean_object* v_sz_3022_, lean_object* v_i_3023_, lean_object* v_b_3024_, lean_object* v___y_3025_, lean_object* v___y_3026_, lean_object* v___y_3027_, lean_object* v___y_3028_, lean_object* v___y_3029_){
_start:
{
size_t v_sz_boxed_3030_; size_t v_i_boxed_3031_; lean_object* v_res_3032_; 
v_sz_boxed_3030_ = lean_unbox_usize(v_sz_3022_);
lean_dec(v_sz_3022_);
v_i_boxed_3031_ = lean_unbox_usize(v_i_3023_);
lean_dec(v_i_3023_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__1_spec__4(v_as_3021_, v_sz_boxed_3030_, v_i_boxed_3031_, v_b_3024_, v___y_3025_, v___y_3026_, v___y_3027_, v___y_3028_);
v_res_3032_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3032_, 0, _res.v0);
}
lean_dec(v___y_3028_);
lean_dec_ref(v___y_3027_);
lean_dec(v___y_3026_);
lean_dec_ref(v___y_3025_);
lean_dec_ref(v_as_3021_);
return v_res_3032_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__1(lean_object* v_as_3033_, size_t v_sz_3034_, size_t v_i_3035_, lean_object* v_b_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_){
_start:
{
uint8_t v___x_3042_; 
v___x_3042_ = lean_usize_dec_lt(v_i_3035_, v_sz_3034_);
if (v___x_3042_ == 0)
{
uint8_t v_tag_3043_; 
v_tag_3043_ = 0;
struct lean_results_1 _res = {v_b_3036_, v_tag_3043_};
return _res;
}
else
{
lean_object* v_snd_3044_; lean_object* v___x_3046_; uint8_t v_isShared_3047_; uint8_t v_isSharedCheck_3068_; 
v_snd_3044_ = lean_ctor_get(v_b_3036_, 1);
v_isSharedCheck_3068_ = !lean_is_exclusive(v_b_3036_);
if (v_isSharedCheck_3068_ == 0)
{
lean_object* v_unused_3069_; 
v_unused_3069_ = lean_ctor_get(v_b_3036_, 0);
lean_dec(v_unused_3069_);
v___x_3046_ = v_b_3036_;
v_isShared_3047_ = v_isSharedCheck_3068_;
goto v_resetjp_3045_;
}
else
{
lean_inc(v_snd_3044_);
lean_dec(v_b_3036_);
v___x_3046_ = lean_box(0);
v_isShared_3047_ = v_isSharedCheck_3068_;
goto v_resetjp_3045_;
}
v_resetjp_3045_:
{
lean_object* v___x_3048_; lean_object* v_a_3050_; lean_object* v_a_3058_; 
v___x_3048_ = lean_box(0);
v_a_3058_ = lean_array_uget_borrowed(v_as_3033_, v_i_3035_);
if (!lean_is_scalar(v_a_3058_))
{
lean_object* v_val_3059_; uint8_t v___x_3060_; 
v_val_3059_ = lean_ctor_get(v_a_3058_, 0);
v___x_3060_ = l_Lean_LocalDecl_isImplementationDetail(v_val_3059_);
if (v___x_3060_ == 0)
{
lean_object* v___x_3061_; lean_object* v___y_3062_; uint8_t v___y_3063_; 
v___x_3061_ = l_Lean_LocalDecl_type(v_val_3059_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_3061_, v___y_3037_, v___y_3038_, v___y_3039_, v___y_3040_);
v___y_3062_ = _res.v0;
v___y_3063_ = _res.v1;
}
if (v___y_3063_ == 0)
{
uint8_t v___x_3064_; 
v___x_3064_ = lean_unbox(v___y_3062_);
lean_dec(v___y_3062_);
if (v___x_3064_ == 0)
{
v_a_3050_ = v_snd_3044_;
goto v___jp_3049_;
}
else
{
lean_object* v___x_3065_; lean_object* v___x_3066_; 
v___x_3065_ = l_Lean_LocalDecl_fvarId(v_val_3059_);
v___x_3066_ = lean_array_push(v_snd_3044_, v___x_3065_);
v_a_3050_ = v___x_3066_;
goto v___jp_3049_;
}
}
else
{
uint8_t v_tag_3067_; 
lean_del_object(v___x_3046_);
lean_dec(v_snd_3044_);
v_tag_3067_ = 1;
struct lean_results_1 _res = {v___y_3062_, v_tag_3067_};
return _res;
}
}
else
{
v_a_3050_ = v_snd_3044_;
goto v___jp_3049_;
}
}
else
{
v_a_3050_ = v_snd_3044_;
goto v___jp_3049_;
}
v___jp_3049_:
{
lean_object* v___x_3052_; 
if (v_isShared_3047_ == 0)
{
lean_ctor_set(v___x_3046_, 1, v_a_3050_);
lean_ctor_set(v___x_3046_, 0, v___x_3048_);
v___x_3052_ = v___x_3046_;
goto v_reusejp_3051_;
}
else
{
lean_object* v_reuseFailAlloc_3057_; 
v_reuseFailAlloc_3057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3057_, 0, v___x_3048_);
lean_ctor_set(v_reuseFailAlloc_3057_, 1, v_a_3050_);
v___x_3052_ = v_reuseFailAlloc_3057_;
goto v_reusejp_3051_;
}
v_reusejp_3051_:
{
size_t v___x_3053_; size_t v___x_3054_; 
v___x_3053_ = ((size_t)1ULL);
v___x_3054_ = lean_usize_add(v_i_3035_, v___x_3053_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__1_spec__4(v_as_3033_, v_sz_3034_, v___x_3054_, v___x_3052_, v___y_3037_, v___y_3038_, v___y_3039_, v___y_3040_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__1___boxed(lean_object* v_as_3070_, lean_object* v_sz_3071_, lean_object* v_i_3072_, lean_object* v_b_3073_, lean_object* v___y_3074_, lean_object* v___y_3075_, lean_object* v___y_3076_, lean_object* v___y_3077_, lean_object* v___y_3078_){
_start:
{
size_t v_sz_boxed_3079_; size_t v_i_boxed_3080_; lean_object* v_res_3081_; 
v_sz_boxed_3079_ = lean_unbox_usize(v_sz_3071_);
lean_dec(v_sz_3071_);
v_i_boxed_3080_ = lean_unbox_usize(v_i_3072_);
lean_dec(v_i_3072_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__1(v_as_3070_, v_sz_boxed_3079_, v_i_boxed_3080_, v_b_3073_, v___y_3074_, v___y_3075_, v___y_3076_, v___y_3077_);
v_res_3081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3081_, 0, _res.v0);
}
lean_dec(v___y_3077_);
lean_dec_ref(v___y_3076_);
lean_dec(v___y_3075_);
lean_dec_ref(v___y_3074_);
lean_dec_ref(v_as_3070_);
return v_res_3081_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0(lean_object* v_t_3082_, lean_object* v_init_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_, lean_object* v___y_3086_, lean_object* v___y_3087_){
_start:
{
lean_object* v_root_3089_; lean_object* v_tail_3090_; lean_object* v___y_3091_; uint8_t v___y_3092_; 
v_root_3089_ = lean_ctor_get(v_t_3082_, 0);
v_tail_3090_ = lean_ctor_get(v_t_3082_, 1);
lean_inc_ref(v_init_3083_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__0(v_init_3083_, v_root_3089_, v_init_3083_, v___y_3084_, v___y_3085_, v___y_3086_, v___y_3087_);
v___y_3091_ = _res.v0;
v___y_3092_ = _res.v1;
}
lean_dec_ref(v_init_3083_);
if (v___y_3092_ == 0)
{
if (lean_obj_tag(v___y_3091_) == 0)
{
lean_object* v_a_3093_; uint8_t v_tag_3094_; 
v_a_3093_ = lean_ctor_get(v___y_3091_, 0);
lean_inc(v_a_3093_);
lean_dec_ref_known(v___y_3091_, 1);
v_tag_3094_ = 0;
struct lean_results_1 _res = {v_a_3093_, v_tag_3094_};
return _res;
}
else
{
lean_object* v_a_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; size_t v_sz_3098_; size_t v___x_3099_; lean_object* v___y_3100_; uint8_t v___y_3101_; 
v_a_3095_ = lean_ctor_get(v___y_3091_, 0);
lean_inc(v_a_3095_);
lean_dec_ref_known(v___y_3091_, 1);
v___x_3096_ = lean_box(0);
v___x_3097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3097_, 0, v___x_3096_);
lean_ctor_set(v___x_3097_, 1, v_a_3095_);
v_sz_3098_ = lean_array_size(v_tail_3090_);
v___x_3099_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0_spec__1(v_tail_3090_, v_sz_3098_, v___x_3099_, v___x_3097_, v___y_3084_, v___y_3085_, v___y_3086_, v___y_3087_);
v___y_3100_ = _res.v0;
v___y_3101_ = _res.v1;
}
if (v___y_3101_ == 0)
{
lean_object* v_fst_3102_; 
v_fst_3102_ = lean_ctor_get(v___y_3100_, 0);
if (!lean_is_scalar(v_fst_3102_))
{
lean_object* v_val_3105_; uint8_t v_tag_3106_; 
lean_inc_ref(v_fst_3102_);
lean_dec(v___y_3100_);
v_val_3105_ = lean_ctor_get(v_fst_3102_, 0);
lean_inc(v_val_3105_);
lean_dec_ref_known(v_fst_3102_, 1);
v_tag_3106_ = 0;
struct lean_results_1 _res = {v_val_3105_, v_tag_3106_};
return _res;
}
else
{
lean_object* v_snd_3103_; uint8_t v_tag_3104_; 
v_snd_3103_ = lean_ctor_get(v___y_3100_, 1);
lean_inc(v_snd_3103_);
lean_dec(v___y_3100_);
v_tag_3104_ = 0;
struct lean_results_1 _res = {v_snd_3103_, v_tag_3104_};
return _res;
}
}
else
{
uint8_t v_tag_3107_; 
v_tag_3107_ = 1;
struct lean_results_1 _res = {v___y_3100_, v_tag_3107_};
return _res;
}
}
}
else
{
uint8_t v_tag_3108_; 
v_tag_3108_ = 1;
struct lean_results_1 _res = {v___y_3091_, v_tag_3108_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0___boxed(lean_object* v_t_3109_, lean_object* v_init_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_){
_start:
{
lean_object* v_res_3116_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0(v_t_3109_, v_init_3110_, v___y_3111_, v___y_3112_, v___y_3113_, v___y_3114_);
v_res_3116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3116_, 0, _res.v0);
}
lean_dec(v___y_3114_);
lean_dec_ref(v___y_3113_);
lean_dec(v___y_3112_);
lean_dec_ref(v___y_3111_);
lean_dec_ref(v_t_3109_);
return v_res_3116_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_getPropHyps(lean_object* v_a_3117_, lean_object* v_a_3118_, lean_object* v_a_3119_, lean_object* v_a_3120_){
_start:
{
lean_object* v_lctx_3122_; lean_object* v_decls_3123_; lean_object* v_result_3124_; 
v_lctx_3122_ = lean_ctor_get(v_a_3117_, 2);
v_decls_3123_ = lean_ctor_get(v_lctx_3122_, 1);
v_result_3124_ = ((lean_object*)(l_Lean_MVarId_getNondepPropHyps___lam__2___closed__0));
return l_Lean_PersistentArray_forIn___at___00Lean_Meta_getPropHyps_spec__0(v_decls_3123_, v_result_3124_, v_a_3117_, v_a_3118_, v_a_3119_, v_a_3120_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_getPropHyps___boxed(lean_object* v_a_3127_, lean_object* v_a_3128_, lean_object* v_a_3129_, lean_object* v_a_3130_, lean_object* v_a_3131_){
_start:
{
lean_object* v_res_3132_; 
{
struct lean_results_1 _res = l_Lean_Meta_getPropHyps(v_a_3127_, v_a_3128_, v_a_3129_, v_a_3130_);
v_res_3132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3132_, 0, _res.v0);
}
lean_dec(v_a_3130_);
lean_dec_ref(v_a_3129_);
lean_dec(v_a_3128_);
lean_dec_ref(v_a_3127_);
return v_res_3132_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_inferInstance___lam__0(lean_object* v_mvarId_3140_, lean_object* v___x_3141_, lean_object* v___y_3142_, lean_object* v___y_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_){
_start:
{
lean_object* v___y_3147_; uint8_t v___y_3148_; 
lean_inc(v___x_3141_);
lean_inc(v_mvarId_3140_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_3140_, v___x_3141_, v___y_3142_, v___y_3143_, v___y_3144_, v___y_3145_);
v___y_3147_ = _res.v0;
v___y_3148_ = _res.v1;
}
if (v___y_3148_ == 0)
{
lean_object* v___y_3149_; uint8_t v___y_3150_; 
lean_dec(v___y_3147_);
lean_inc(v_mvarId_3140_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_3140_, v___y_3142_, v___y_3143_, v___y_3144_, v___y_3145_);
v___y_3149_ = _res.v0;
v___y_3150_ = _res.v1;
}
if (v___y_3150_ == 0)
{
lean_object* v___x_3151_; lean_object* v___y_3152_; uint8_t v___y_3153_; 
v___x_3151_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance(v___y_3149_, v___x_3151_, v___y_3142_, v___y_3143_, v___y_3144_, v___y_3145_);
v___y_3152_ = _res.v0;
v___y_3153_ = _res.v1;
}
if (v___y_3153_ == 0)
{
lean_object* v___x_3154_; lean_object* v___y_3155_; uint8_t v___y_3156_; 
lean_inc(v_mvarId_3140_);
v___x_3154_ = l_Lean_mkMVar(v_mvarId_3140_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v___x_3154_, v___y_3152_, v___y_3142_, v___y_3143_, v___y_3144_, v___y_3145_);
v___y_3155_ = _res.v0;
v___y_3156_ = _res.v1;
}
if (v___y_3156_ == 0)
{
uint8_t v___x_3157_; 
v___x_3157_ = lean_unbox(v___y_3155_);
lean_dec(v___y_3155_);
if (v___x_3157_ == 0)
{
lean_object* v___x_3158_; lean_object* v___x_3159_; 
v___x_3158_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3158_, 0, v_mvarId_3140_);
v___x_3159_ = ((lean_object*)(l_Lean_MVarId_inferInstance___lam__0___closed__3));
return l_Lean_Meta_throwTacticEx___redArg(v___x_3141_, v___x_3158_, v___x_3159_, v___y_3142_, v___y_3143_, v___y_3144_, v___y_3145_);
}
else
{
lean_object* v___x_3162_; uint8_t v_tag_3163_; 
lean_dec(v___x_3141_);
lean_dec(v_mvarId_3140_);
v___x_3162_ = lean_box(0);
v_tag_3163_ = 0;
struct lean_results_1 _res = {v___x_3162_, v_tag_3163_};
return _res;
}
}
else
{
uint8_t v_tag_3164_; 
lean_dec(v___x_3141_);
lean_dec(v_mvarId_3140_);
v_tag_3164_ = 1;
struct lean_results_1 _res = {v___y_3155_, v_tag_3164_};
return _res;
}
}
else
{
uint8_t v_tag_3165_; 
lean_dec(v___x_3141_);
lean_dec(v_mvarId_3140_);
v_tag_3165_ = 1;
struct lean_results_1 _res = {v___y_3152_, v_tag_3165_};
return _res;
}
}
else
{
uint8_t v_tag_3166_; 
lean_dec(v___x_3141_);
lean_dec(v_mvarId_3140_);
v_tag_3166_ = 1;
struct lean_results_1 _res = {v___y_3149_, v_tag_3166_};
return _res;
}
}
else
{
lean_dec(v___x_3141_);
lean_dec(v_mvarId_3140_);
struct lean_results_1 _res = {v___y_3147_, v___y_3148_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_inferInstance___lam__0___boxed(lean_object* v_mvarId_3167_, lean_object* v___x_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_){
_start:
{
lean_object* v_res_3174_; 
{
struct lean_results_1 _res = l_Lean_MVarId_inferInstance___lam__0(v_mvarId_3167_, v___x_3168_, v___y_3169_, v___y_3170_, v___y_3171_, v___y_3172_);
v_res_3174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3174_, 0, _res.v0);
}
lean_dec(v___y_3172_);
lean_dec_ref(v___y_3171_);
lean_dec(v___y_3170_);
lean_dec_ref(v___y_3169_);
return v_res_3174_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_inferInstance(lean_object* v_mvarId_3178_, lean_object* v_a_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_, lean_object* v_a_3182_){
_start:
{
lean_object* v___x_3184_; lean_object* v___f_3185_; 
v___x_3184_ = ((lean_object*)(l_Lean_MVarId_inferInstance___closed__1));
lean_inc(v_mvarId_3178_);
v___f_3185_ = lean_alloc_closure((void*)(l_Lean_MVarId_inferInstance___lam__0___boxed), 7, 2);
lean_closure_set(v___f_3185_, 0, v_mvarId_3178_);
lean_closure_set(v___f_3185_, 1, v___x_3184_);
return l_Lean_MVarId_withContext___at___00Lean_MVarId_admit_spec__1___redArg(v_mvarId_3178_, v___f_3185_, v_a_3179_, v_a_3180_, v_a_3181_, v_a_3182_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_inferInstance___boxed(lean_object* v_mvarId_3188_, lean_object* v_a_3189_, lean_object* v_a_3190_, lean_object* v_a_3191_, lean_object* v_a_3192_, lean_object* v_a_3193_){
_start:
{
lean_object* v_res_3194_; 
{
struct lean_results_1 _res = l_Lean_MVarId_inferInstance(v_mvarId_3188_, v_a_3189_, v_a_3190_, v_a_3191_, v_a_3192_);
v_res_3194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3194_, 0, _res.v0);
}
lean_dec(v_a_3192_);
lean_dec_ref(v_a_3191_);
lean_dec(v_a_3190_);
lean_dec_ref(v_a_3189_);
return v_res_3194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_ctorIdx___impl(lean_object* v_x_3195_){
_start:
{
lean_object* v___x_3196_; 
v___x_3196_ = lean_obj_tag_nat(v_x_3195_);
return v___x_3196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_ctorIdx___impl___boxed(lean_object* v_x_3197_){
_start:
{
lean_object* v_res_3198_; 
v_res_3198_ = l_Lean_Meta_TacticResultCNM_ctorIdx___impl(v_x_3197_);
lean_dec(v_x_3197_);
return v_res_3198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_ctorElim___redArg(lean_object* v_t_3199_, lean_object* v_k_3200_){
_start:
{
if (lean_obj_tag(v_t_3199_) == 2)
{
lean_object* v_mvarId_3201_; lean_object* v___x_3202_; 
v_mvarId_3201_ = lean_ctor_get(v_t_3199_, 0);
lean_inc(v_mvarId_3201_);
lean_dec_ref_known(v_t_3199_, 1);
v___x_3202_ = lean_apply_1(v_k_3200_, v_mvarId_3201_);
return v___x_3202_;
}
else
{
lean_dec(v_t_3199_);
return v_k_3200_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_ctorElim(lean_object* v_motive_3203_, lean_object* v_ctorIdx_3204_, lean_object* v_t_3205_, lean_object* v_h_3206_, lean_object* v_k_3207_){
_start:
{
lean_object* v___x_3208_; 
v___x_3208_ = l_Lean_Meta_TacticResultCNM_ctorElim___redArg(v_t_3205_, v_k_3207_);
return v___x_3208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_ctorElim___boxed(lean_object* v_motive_3209_, lean_object* v_ctorIdx_3210_, lean_object* v_t_3211_, lean_object* v_h_3212_, lean_object* v_k_3213_){
_start:
{
lean_object* v_res_3214_; 
v_res_3214_ = l_Lean_Meta_TacticResultCNM_ctorElim(v_motive_3209_, v_ctorIdx_3210_, v_t_3211_, v_h_3212_, v_k_3213_);
lean_dec(v_ctorIdx_3210_);
return v_res_3214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_closed_elim___redArg(lean_object* v_t_3215_, lean_object* v_closed_3216_){
_start:
{
lean_object* v___x_3217_; 
v___x_3217_ = l_Lean_Meta_TacticResultCNM_ctorElim___redArg(v_t_3215_, v_closed_3216_);
return v___x_3217_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_closed_elim(lean_object* v_motive_3218_, lean_object* v_t_3219_, lean_object* v_h_3220_, lean_object* v_closed_3221_){
_start:
{
lean_object* v___x_3222_; 
v___x_3222_ = l_Lean_Meta_TacticResultCNM_ctorElim___redArg(v_t_3219_, v_closed_3221_);
return v___x_3222_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_noChange_elim___redArg(lean_object* v_t_3223_, lean_object* v_noChange_3224_){
_start:
{
lean_object* v___x_3225_; 
v___x_3225_ = l_Lean_Meta_TacticResultCNM_ctorElim___redArg(v_t_3223_, v_noChange_3224_);
return v___x_3225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_noChange_elim(lean_object* v_motive_3226_, lean_object* v_t_3227_, lean_object* v_h_3228_, lean_object* v_noChange_3229_){
_start:
{
lean_object* v___x_3230_; 
v___x_3230_ = l_Lean_Meta_TacticResultCNM_ctorElim___redArg(v_t_3227_, v_noChange_3229_);
return v___x_3230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_modified_elim___redArg(lean_object* v_t_3231_, lean_object* v_modified_3232_){
_start:
{
lean_object* v___x_3233_; 
v___x_3233_ = l_Lean_Meta_TacticResultCNM_ctorElim___redArg(v_t_3231_, v_modified_3232_);
return v___x_3233_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_TacticResultCNM_modified_elim(lean_object* v_motive_3234_, lean_object* v_t_3235_, lean_object* v_h_3236_, lean_object* v_modified_3237_){
_start:
{
lean_object* v___x_3238_; 
v___x_3238_ = l_Lean_Meta_TacticResultCNM_ctorElim___redArg(v_t_3235_, v_modified_3237_);
return v___x_3238_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isSubsingleton(lean_object* v_g_3242_, lean_object* v_a_3243_, lean_object* v_a_3244_, lean_object* v_a_3245_, lean_object* v_a_3246_){
_start:
{
lean_object* v_a_3249_; lean_object* v___y_3256_; uint8_t v___y_3257_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_g_3242_, v_a_3243_, v_a_3244_, v_a_3245_, v_a_3246_);
v___y_3256_ = _res.v0;
v___y_3257_ = _res.v1;
}
if (v___y_3257_ == 0)
{
lean_object* v___x_3258_; lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v___x_3261_; lean_object* v___y_3262_; uint8_t v___y_3263_; 
v___x_3258_ = ((lean_object*)(l_Lean_MVarId_isSubsingleton___closed__1));
v___x_3259_ = lean_unsigned_to_nat(1u);
v___x_3260_ = lean_mk_empty_array_with_capacity(v___x_3259_);
v___x_3261_ = lean_array_push(v___x_3260_, v___y_3256_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAppM(v___x_3258_, v___x_3261_, v_a_3243_, v_a_3244_, v_a_3245_, v_a_3246_);
v___y_3262_ = _res.v0;
v___y_3263_ = _res.v1;
}
if (v___y_3263_ == 0)
{
lean_object* v___x_3264_; lean_object* v___y_3265_; uint8_t v___y_3266_; 
v___x_3264_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance(v___y_3262_, v___x_3264_, v_a_3243_, v_a_3244_, v_a_3245_, v_a_3246_);
v___y_3265_ = _res.v0;
v___y_3266_ = _res.v1;
}
if (v___y_3266_ == 0)
{
uint8_t v___x_3267_; uint8_t v_tag_3268_; lean_object* v___x_3269_; 
lean_dec(v___y_3265_);
v___x_3267_ = 1;
v_tag_3268_ = 0;
v___x_3269_ = lean_box(v___x_3267_);
struct lean_results_1 _res = {v___x_3269_, v_tag_3268_};
return _res;
}
else
{
v_a_3249_ = v___y_3265_;
goto v___jp_3248_;
}
}
else
{
v_a_3249_ = v___y_3262_;
goto v___jp_3248_;
}
}
else
{
v_a_3249_ = v___y_3256_;
goto v___jp_3248_;
}
v___jp_3248_:
{
uint8_t v___x_3250_; 
v___x_3250_ = l_Lean_Exception_isInterrupt(v_a_3249_);
if (v___x_3250_ == 0)
{
uint8_t v___x_3251_; 
lean_inc_ref(v_a_3249_);
v___x_3251_ = l_Lean_Exception_isRuntime(v_a_3249_);
if (v___x_3251_ == 0)
{
uint8_t v_tag_3252_; lean_object* v___x_3253_; 
lean_dec_ref(v_a_3249_);
v_tag_3252_ = 0;
v___x_3253_ = lean_box(v___x_3251_);
struct lean_results_1 _res = {v___x_3253_, v_tag_3252_};
return _res;
}
else
{
uint8_t v_tag_3254_; 
v_tag_3254_ = 1;
struct lean_results_1 _res = {v_a_3249_, v_tag_3254_};
return _res;
}
}
else
{
uint8_t v_tag_3255_; 
v_tag_3255_ = 1;
struct lean_results_1 _res = {v_a_3249_, v_tag_3255_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isSubsingleton___boxed(lean_object* v_g_3270_, lean_object* v_a_3271_, lean_object* v_a_3272_, lean_object* v_a_3273_, lean_object* v_a_3274_, lean_object* v_a_3275_){
_start:
{
lean_object* v_res_3276_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isSubsingleton(v_g_3270_, v_a_3271_, v_a_3272_, v_a_3273_, v_a_3274_);
v_res_3276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3276_, 0, _res.v0);
}
lean_dec(v_a_3274_);
lean_dec_ref(v_a_3273_);
lean_dec(v_a_3272_);
lean_dec_ref(v_a_3271_);
return v_res_3276_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4_(){
_start:
{
lean_object* v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; 
v___x_3294_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4_));
v___x_3295_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4_));
v___x_3296_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4_));
return l_Lean_Option_register___at___00__private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4__spec__0(v___x_3294_, v___x_3295_, v___x_3296_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4____boxed(lean_object* v_a_3299_){
_start:
{
lean_object* v_res_3300_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4_();
v_res_3300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3300_, 0, _res.v0);
}
return v_res_3300_;
}
}
lean_object* runtime_initialize_Lean_Util_ForEachExprWhere(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_PPGoal(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Util(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Util_ForEachExprWhere(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_PPGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_2566314605____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_debug_terminalTacticsAsSorry = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_debug_terminalTacticsAsSorry);
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_1901113268____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Util_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Util_3824588779____hygCtx___hyg_4____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_Meta_tactic_skipAssignedInstances = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_Meta_tactic_skipAssignedInstances);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Util(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Util_ForEachExprWhere(uint8_t builtin);
lean_object* initialize_Lean_Meta_PPGoal(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Util(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Util_ForEachExprWhere(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_PPGoal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Util(builtin);
}
#ifdef __cplusplus
}
#endif
