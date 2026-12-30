// Lean compiler output
// Module: Lean.Meta.Tactic.Simp.SimpAll
// Imports: public import Lean.Meta.Tactic.Simp.Main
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
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Meta_SimpTheoremsArray_eraseTheorem(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkExpectedTypeHint(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_SimpTheoremsArray_addTheorem(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Simp_Context_setSimpTheorems(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isTrue(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getPropHyps(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instInhabitedOrigin_default;
uint8_t l_Lean_Meta_SimpTheoremsArray_isErased(lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_userName(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_simpStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_simpTarget(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
struct lean_results_1 l_Lean_MVarId_getNondepPropHyps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
struct lean_results_1 l_Lean_MVarId_assertHypotheses(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_tryClearMany(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
static const lean_string_object l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__0 = (const lean_object*)&l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__0_value;
static const lean_ctor_object l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__0_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__1 = (const lean_object*)&l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__1_value;
static lean_once_cell_t l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__2;
static lean_once_cell_t l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_SimpAll_instInhabitedEntry_default;
LEAN_EXPORT lean_object* l_Lean_Meta_SimpAll_instInhabitedEntry;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__1_spec__1(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_getSimpTheorems___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_getSimpTheorems___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_getSimpTheorems(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_getSimpTheorems___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "↓ "};
static const lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__1;
static const lean_string_object l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 4, .m_data = "↓ ← "};
static const lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__3;
static const lean_string_object l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 2, .m_data = "← "};
static const lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__5;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___lam__0___boxed(lean_object**);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__1_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__2 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__2_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__3 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__3_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "all"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__4 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__4_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__5_value_aux_0),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__5_value_aux_1),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(166, 18, 104, 2, 176, 25, 65, 55)}};
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__5_value_aux_2),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(238, 191, 30, 88, 6, 20, 173, 203)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__5 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__5_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__6 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__6_value;
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__7 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__7_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__8;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "entry.id: "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__9 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__9_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__10;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__11 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__11_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__12;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " => "};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__13 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__13_value;
static lean_once_cell_t l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__14;
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_SimpAll_main_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_SimpAll_main_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_SimpAll_main___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_SimpAll_main___closed__0 = (const lean_object*)&l_Lean_Meta_SimpAll_main___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SimpAll_main(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SimpAll_main___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_SimpAll_main_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_SimpAll_main_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_simpAll_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_simpAll_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_simpAll_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_simpAll_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_simpAll_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_simpAll_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_simpAll___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "simp_all made no progress"};
static const lean_object* l_Lean_Meta_simpAll___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_simpAll___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_simpAll___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_simpAll___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_simpAll___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_simpAll___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_simpAll___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_simpAll___closed__0 = (const lean_object*)&l_Lean_Meta_simpAll___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_simpAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_simpAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_simpAll_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_simpAll_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(195, 68, 87, 56, 63, 220, 109, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Simp"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(203, 9, 234, 253, 232, 127, 99, 179)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "SimpAll"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(29, 213, 72, 64, 71, 193, 146, 44)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(40, 3, 80, 75, 73, 97, 213, 244)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(129, 231, 222, 201, 110, 167, 174, 19)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(65, 169, 0, 235, 118, 49, 137, 5)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(248, 76, 186, 86, 98, 101, 42, 101)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(73, 219, 235, 57, 166, 132, 179, 114)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(140, 232, 35, 40, 194, 216, 253, 41)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(176, 101, 77, 233, 232, 200, 249, 82)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(205, 207, 103, 84, 232, 152, 203, 58)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(165, 176, 134, 74, 196, 115, 113, 3)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(19, 93, 220, 66, 184, 67, 196, 199)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)(((size_t)(816399212) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(88, 120, 139, 198, 148, 13, 137, 50)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(31, 237, 39, 184, 252, 108, 58, 179)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__25_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__25_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__25_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__26_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__25_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(167, 74, 8, 72, 135, 211, 100, 76)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__26_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__26_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__27_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__26_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(82, 156, 118, 24, 13, 231, 86, 144)}};
static const lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__27_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__27_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2____boxed(lean_object*);
static lean_object* _init_l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = ((lean_object*)(l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__1));
v___x_6_ = l_Lean_Expr_const___override(v___x_5_, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__3(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_7_ = lean_obj_once(&l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__2, &l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__2_once, _init_l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__2);
v___x_8_ = l_Lean_Meta_instInhabitedOrigin_default;
v___x_9_ = lean_box(0);
v___x_10_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_10_, 0, v___x_9_);
lean_ctor_set(v___x_10_, 1, v___x_9_);
lean_ctor_set(v___x_10_, 2, v___x_8_);
lean_ctor_set(v___x_10_, 3, v___x_7_);
lean_ctor_set(v___x_10_, 4, v___x_7_);
lean_ctor_set(v___x_10_, 5, v___x_7_);
return v___x_10_;
}
}
static lean_object* _init_l_Lean_Meta_SimpAll_instInhabitedEntry_default(void){
_start:
{
lean_object* v___x_11_; 
v___x_11_ = lean_obj_once(&l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__3, &l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__3_once, _init_l_Lean_Meta_SimpAll_instInhabitedEntry_default___closed__3);
return v___x_11_;
}
}
static lean_object* _init_l_Lean_Meta_SimpAll_instInhabitedEntry(void){
_start:
{
lean_object* v___x_12_; 
v___x_12_ = l_Lean_Meta_SimpAll_instInhabitedEntry_default;
return v___x_12_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0___redArg___lam__0(lean_object* v_x_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_){
_start:
{
lean_object* v___x_20_; 
lean_inc(v___y_14_);
v___x_20_ = lean_apply_6(v_x_13_, v___y_14_, v___y_15_, v___y_16_, v___y_17_, v___y_18_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_20_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_20_);
lean_dec_ref(v___x_20_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0___redArg___lam__0___boxed(lean_object* v_x_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_){
_start:
{
lean_object* v_res_28_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0___redArg___lam__0(v_x_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_);
v_res_28_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_28_, 0, _res.v0);
}
lean_dec(v___y_22_);
return v_res_28_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0___redArg(lean_object* v_mvarId_29_, lean_object* v_x_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_){
_start:
{
lean_object* v___f_37_; lean_object* v___y_38_; uint8_t v___y_39_; 
lean_inc(v___y_31_);
v___f_37_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_37_, 0, v_x_30_);
lean_closure_set(v___f_37_, 1, v___y_31_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_29_, v___f_37_, v___y_32_, v___y_33_, v___y_34_, v___y_35_);
v___y_38_ = _res.v0;
v___y_39_ = _res.v1;
}
if (v___y_39_ == 0)
{
struct lean_results_1 _res = {v___y_38_, v___y_39_};
return _res;
}
else
{
uint8_t v_tag_40_; 
v_tag_40_ = 1;
struct lean_results_1 _res = {v___y_38_, v_tag_40_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0___redArg___boxed(lean_object* v_mvarId_41_, lean_object* v_x_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_){
_start:
{
lean_object* v_res_49_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0___redArg(v_mvarId_41_, v_x_42_, v___y_43_, v___y_44_, v___y_45_, v___y_46_, v___y_47_);
v_res_49_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_49_, 0, _res.v0);
}
lean_dec(v___y_47_);
lean_dec_ref(v___y_46_);
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
lean_dec(v___y_43_);
return v_res_49_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0(lean_object* v_00_u03b1_50_, lean_object* v_mvarId_51_, lean_object* v_x_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0___redArg(v_mvarId_51_, v_x_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0___boxed(lean_object* v_00_u03b1_61_, lean_object* v_mvarId_62_, lean_object* v_x_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
lean_object* v_res_70_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0(v_00_u03b1_61_, v_mvarId_62_, v_x_63_, v___y_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_);
v_res_70_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_70_, 0, _res.v0);
}
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
lean_dec(v___y_66_);
lean_dec_ref(v___y_65_);
lean_dec(v___y_64_);
return v_res_70_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__2___redArg(lean_object* v_e_71_, lean_object* v___y_72_){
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
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__2___redArg___boxed(lean_object* v_e_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
lean_object* v_res_99_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__2___redArg(v_e_96_, v___y_97_);
v_res_99_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_99_, 0, _res.v0);
}
lean_dec(v___y_97_);
return v_res_99_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__2(lean_object* v_e_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__2___redArg(v_e_100_, v___y_103_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__2___boxed(lean_object* v_e_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
lean_object* v_res_116_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__2(v_e_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_);
v_res_116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_116_, 0, _res.v0);
}
lean_dec(v___y_114_);
lean_dec_ref(v___y_113_);
lean_dec(v___y_112_);
lean_dec_ref(v___y_111_);
lean_dec(v___y_110_);
return v_res_116_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries___lam__0(lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_, lean_object* v___y_121_){
_start:
{
return l_Lean_Meta_getPropHyps(v___y_118_, v___y_119_, v___y_120_, v___y_121_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries___lam__0___boxed(lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_){
_start:
{
lean_object* v_res_131_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries___lam__0(v___y_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_);
v_res_131_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_131_, 0, _res.v0);
}
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
lean_dec(v___y_127_);
lean_dec_ref(v___y_126_);
lean_dec(v___y_125_);
return v_res_131_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__1_spec__1(lean_object* v_a_132_, lean_object* v_as_133_, size_t v_i_134_, size_t v_stop_135_){
_start:
{
uint8_t v___x_136_; 
v___x_136_ = lean_usize_dec_eq(v_i_134_, v_stop_135_);
if (v___x_136_ == 0)
{
lean_object* v___x_137_; uint8_t v___x_138_; 
v___x_137_ = lean_array_uget_borrowed(v_as_133_, v_i_134_);
v___x_138_ = l_Lean_instBEqFVarId_beq(v_a_132_, v___x_137_);
if (v___x_138_ == 0)
{
size_t v___x_139_; size_t v___x_140_; 
v___x_139_ = ((size_t)1ULL);
v___x_140_ = lean_usize_add(v_i_134_, v___x_139_);
v_i_134_ = v___x_140_;
goto _start;
}
else
{
return v___x_138_;
}
}
else
{
uint8_t v___x_142_; 
v___x_142_ = 0;
return v___x_142_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__1_spec__1___boxed(lean_object* v_a_143_, lean_object* v_as_144_, lean_object* v_i_145_, lean_object* v_stop_146_){
_start:
{
size_t v_i_boxed_147_; size_t v_stop_boxed_148_; uint8_t v_res_149_; lean_object* v_r_150_; 
v_i_boxed_147_ = lean_unbox_usize(v_i_145_);
lean_dec(v_i_145_);
v_stop_boxed_148_ = lean_unbox_usize(v_stop_146_);
lean_dec(v_stop_146_);
v_res_149_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__1_spec__1(v_a_143_, v_as_144_, v_i_boxed_147_, v_stop_boxed_148_);
lean_dec_ref(v_as_144_);
lean_dec(v_a_143_);
v_r_150_ = lean_box(v_res_149_);
return v_r_150_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__1(lean_object* v_as_151_, lean_object* v_a_152_){
_start:
{
lean_object* v___x_153_; lean_object* v___x_154_; uint8_t v___x_155_; 
v___x_153_ = lean_unsigned_to_nat(0u);
v___x_154_ = lean_array_get_size(v_as_151_);
v___x_155_ = lean_nat_dec_lt(v___x_153_, v___x_154_);
if (v___x_155_ == 0)
{
return v___x_155_;
}
else
{
size_t v___x_156_; size_t v___x_157_; uint8_t v___x_158_; 
v___x_156_ = ((size_t)0ULL);
v___x_157_ = lean_usize_of_nat(v___x_154_);
v___x_158_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__1_spec__1(v_a_152_, v_as_151_, v___x_156_, v___x_157_);
return v___x_158_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__1___boxed(lean_object* v_as_159_, lean_object* v_a_160_){
_start:
{
uint8_t v_res_161_; lean_object* v_r_162_; 
v_res_161_ = l_Array_contains___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__1(v_as_159_, v_a_160_);
lean_dec(v_a_160_);
lean_dec_ref(v_as_159_);
v_r_162_ = lean_box(v_res_161_);
return v_r_162_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__3(lean_object* v_a_163_, lean_object* v_as_164_, size_t v_sz_165_, size_t v_i_166_, lean_object* v_b_167_, lean_object* v___y_168_, lean_object* v___y_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_){
_start:
{
lean_object* v_a_175_; uint8_t v___x_180_; 
v___x_180_ = lean_usize_dec_lt(v_i_166_, v_sz_165_);
if (v___x_180_ == 0)
{
uint8_t v_tag_181_; 
v_tag_181_ = 0;
struct lean_results_1 _res = {v_b_167_, v_tag_181_};
return _res;
}
else
{
lean_object* v_a_182_; lean_object* v___x_183_; uint8_t v___x_184_; 
v_a_182_ = lean_array_uget_borrowed(v_as_164_, v_i_166_);
lean_inc(v_a_182_);
v___x_183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_183_, 0, v_a_182_);
v___x_184_ = l_Lean_Meta_SimpTheoremsArray_isErased(v_b_167_, v___x_183_);
if (v___x_184_ == 0)
{
lean_object* v___y_185_; uint8_t v___y_186_; 
lean_inc(v_a_182_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_a_182_, v___y_169_, v___y_171_, v___y_172_);
v___y_185_ = _res.v0;
v___y_186_ = _res.v1;
}
if (v___y_186_ == 0)
{
lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v_ctx_189_; lean_object* v_indexConfig_190_; lean_object* v___y_191_; uint8_t v___y_192_; 
lean_inc(v___y_185_);
v___x_187_ = l_Lean_LocalDecl_toExpr(v___y_185_);
v___x_188_ = lean_st_ref_get(v___y_168_);
v_ctx_189_ = lean_ctor_get(v___x_188_, 2);
lean_inc_ref(v_ctx_189_);
lean_dec(v___x_188_);
v_indexConfig_190_ = lean_ctor_get(v_ctx_189_, 5);
lean_inc_ref(v_indexConfig_190_);
lean_dec_ref(v_ctx_189_);
lean_inc_ref(v___x_187_);
lean_inc_ref(v___x_183_);
{
struct lean_results_1 _res = l_Lean_Meta_SimpTheoremsArray_addTheorem(v_b_167_, v___x_183_, v___x_187_, v_indexConfig_190_, v___y_169_, v___y_170_, v___y_171_, v___y_172_);
v___y_191_ = _res.v0;
v___y_192_ = _res.v1;
}
if (v___y_192_ == 0)
{
lean_object* v___x_193_; uint8_t v_modified_194_; lean_object* v_mvarId_195_; lean_object* v_entries_196_; lean_object* v_ctx_197_; lean_object* v_simprocs_198_; lean_object* v_usedTheorems_199_; lean_object* v_diag_200_; lean_object* v___x_202_; uint8_t v_isShared_203_; uint8_t v_isSharedCheck_233_; 
v___x_193_ = lean_st_ref_take(v___y_168_);
v_modified_194_ = lean_ctor_get_uint8(v___x_193_, sizeof(void*)*6);
v_mvarId_195_ = lean_ctor_get(v___x_193_, 0);
v_entries_196_ = lean_ctor_get(v___x_193_, 1);
v_ctx_197_ = lean_ctor_get(v___x_193_, 2);
v_simprocs_198_ = lean_ctor_get(v___x_193_, 3);
v_usedTheorems_199_ = lean_ctor_get(v___x_193_, 4);
v_diag_200_ = lean_ctor_get(v___x_193_, 5);
v_isSharedCheck_233_ = !lean_is_exclusive(v___x_193_);
if (v_isSharedCheck_233_ == 0)
{
v___x_202_ = v___x_193_;
v_isShared_203_ = v_isSharedCheck_233_;
goto v_resetjp_201_;
}
else
{
lean_inc(v_diag_200_);
lean_inc(v_usedTheorems_199_);
lean_inc(v_simprocs_198_);
lean_inc(v_ctx_197_);
lean_inc(v_entries_196_);
lean_inc(v_mvarId_195_);
lean_dec(v___x_193_);
v___x_202_ = lean_box(0);
v_isShared_203_ = v_isSharedCheck_233_;
goto v_resetjp_201_;
}
v_resetjp_201_:
{
lean_object* v___x_204_; lean_object* v___x_206_; 
lean_inc(v___y_191_);
v___x_204_ = l_Lean_Meta_Simp_Context_setSimpTheorems(v_ctx_197_, v___y_191_);
if (v_isShared_203_ == 0)
{
lean_ctor_set(v___x_202_, 2, v___x_204_);
v___x_206_ = v___x_202_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v_mvarId_195_);
lean_ctor_set(v_reuseFailAlloc_232_, 1, v_entries_196_);
lean_ctor_set(v_reuseFailAlloc_232_, 2, v___x_204_);
lean_ctor_set(v_reuseFailAlloc_232_, 3, v_simprocs_198_);
lean_ctor_set(v_reuseFailAlloc_232_, 4, v_usedTheorems_199_);
lean_ctor_set(v_reuseFailAlloc_232_, 5, v_diag_200_);
lean_ctor_set_uint8(v_reuseFailAlloc_232_, sizeof(void*)*6, v_modified_194_);
v___x_206_ = v_reuseFailAlloc_232_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
lean_object* v___x_207_; uint8_t v___x_208_; 
v___x_207_ = lean_st_ref_put(v___y_168_, v___x_206_);
v___x_208_ = l_Array_contains___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__1(v_a_163_, v_a_182_);
if (v___x_208_ == 0)
{
lean_dec_ref(v___x_187_);
lean_dec(v___y_185_);
lean_dec_ref_known(v___x_183_, 1);
v_a_175_ = v___y_191_;
goto v___jp_174_;
}
else
{
lean_object* v___x_209_; lean_object* v___y_210_; uint8_t v___y_211_; 
v___x_209_ = l_Lean_LocalDecl_type(v___y_185_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__2___redArg(v___x_209_, v___y_170_);
v___y_210_ = _res.v0;
v___y_211_ = _res.v1;
}
if (v___y_211_ == 0)
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; uint8_t v_modified_215_; lean_object* v_mvarId_216_; lean_object* v_entries_217_; lean_object* v_ctx_218_; lean_object* v_simprocs_219_; lean_object* v_usedTheorems_220_; lean_object* v_diag_221_; lean_object* v___x_223_; uint8_t v_isShared_224_; uint8_t v_isSharedCheck_230_; 
v___x_212_ = l_Lean_LocalDecl_userName(v___y_185_);
lean_dec(v___y_185_);
lean_inc(v___y_210_);
lean_inc(v_a_182_);
v___x_213_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_213_, 0, v_a_182_);
lean_ctor_set(v___x_213_, 1, v___x_212_);
lean_ctor_set(v___x_213_, 2, v___x_183_);
lean_ctor_set(v___x_213_, 3, v___y_210_);
lean_ctor_set(v___x_213_, 4, v___y_210_);
lean_ctor_set(v___x_213_, 5, v___x_187_);
v___x_214_ = lean_st_ref_take(v___y_168_);
v_modified_215_ = lean_ctor_get_uint8(v___x_214_, sizeof(void*)*6);
v_mvarId_216_ = lean_ctor_get(v___x_214_, 0);
v_entries_217_ = lean_ctor_get(v___x_214_, 1);
v_ctx_218_ = lean_ctor_get(v___x_214_, 2);
v_simprocs_219_ = lean_ctor_get(v___x_214_, 3);
v_usedTheorems_220_ = lean_ctor_get(v___x_214_, 4);
v_diag_221_ = lean_ctor_get(v___x_214_, 5);
v_isSharedCheck_230_ = !lean_is_exclusive(v___x_214_);
if (v_isSharedCheck_230_ == 0)
{
v___x_223_ = v___x_214_;
v_isShared_224_ = v_isSharedCheck_230_;
goto v_resetjp_222_;
}
else
{
lean_inc(v_diag_221_);
lean_inc(v_usedTheorems_220_);
lean_inc(v_simprocs_219_);
lean_inc(v_ctx_218_);
lean_inc(v_entries_217_);
lean_inc(v_mvarId_216_);
lean_dec(v___x_214_);
v___x_223_ = lean_box(0);
v_isShared_224_ = v_isSharedCheck_230_;
goto v_resetjp_222_;
}
v_resetjp_222_:
{
lean_object* v___x_225_; lean_object* v___x_227_; 
v___x_225_ = lean_array_push(v_entries_217_, v___x_213_);
if (v_isShared_224_ == 0)
{
lean_ctor_set(v___x_223_, 1, v___x_225_);
v___x_227_ = v___x_223_;
goto v_reusejp_226_;
}
else
{
lean_object* v_reuseFailAlloc_229_; 
v_reuseFailAlloc_229_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_229_, 0, v_mvarId_216_);
lean_ctor_set(v_reuseFailAlloc_229_, 1, v___x_225_);
lean_ctor_set(v_reuseFailAlloc_229_, 2, v_ctx_218_);
lean_ctor_set(v_reuseFailAlloc_229_, 3, v_simprocs_219_);
lean_ctor_set(v_reuseFailAlloc_229_, 4, v_usedTheorems_220_);
lean_ctor_set(v_reuseFailAlloc_229_, 5, v_diag_221_);
lean_ctor_set_uint8(v_reuseFailAlloc_229_, sizeof(void*)*6, v_modified_215_);
v___x_227_ = v_reuseFailAlloc_229_;
goto v_reusejp_226_;
}
v_reusejp_226_:
{
lean_object* v___x_228_; 
v___x_228_ = lean_st_ref_put(v___y_168_, v___x_227_);
v_a_175_ = v___y_191_;
goto v___jp_174_;
}
}
}
else
{
uint8_t v_tag_231_; 
lean_dec(v___y_191_);
lean_dec_ref(v___x_187_);
lean_dec(v___y_185_);
lean_dec_ref_known(v___x_183_, 1);
v_tag_231_ = 1;
struct lean_results_1 _res = {v___y_210_, v_tag_231_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v___x_187_);
lean_dec(v___y_185_);
lean_dec_ref_known(v___x_183_, 1);
struct lean_results_1 _res = {v___y_191_, v___y_192_};
return _res;
}
}
else
{
uint8_t v_tag_234_; 
lean_dec_ref_known(v___x_183_, 1);
lean_dec_ref(v_b_167_);
v_tag_234_ = 1;
struct lean_results_1 _res = {v___y_185_, v_tag_234_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_183_, 1);
v_a_175_ = v_b_167_;
goto v___jp_174_;
}
}
v___jp_174_:
{
size_t v___x_176_; size_t v___x_177_; 
v___x_176_ = ((size_t)1ULL);
v___x_177_ = lean_usize_add(v_i_166_, v___x_176_);
v_i_166_ = v___x_177_;
v_b_167_ = v_a_175_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__3___boxed(lean_object* v_a_235_, lean_object* v_as_236_, lean_object* v_sz_237_, lean_object* v_i_238_, lean_object* v_b_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_){
_start:
{
size_t v_sz_boxed_246_; size_t v_i_boxed_247_; lean_object* v_res_248_; 
v_sz_boxed_246_ = lean_unbox_usize(v_sz_237_);
lean_dec(v_sz_237_);
v_i_boxed_247_ = lean_unbox_usize(v_i_238_);
lean_dec(v_i_238_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__3(v_a_235_, v_as_236_, v_sz_boxed_246_, v_i_boxed_247_, v_b_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_);
v_res_248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_248_, 0, _res.v0);
}
lean_dec(v___y_244_);
lean_dec_ref(v___y_243_);
lean_dec(v___y_242_);
lean_dec_ref(v___y_241_);
lean_dec(v___y_240_);
lean_dec_ref(v_as_236_);
lean_dec_ref(v_a_235_);
return v_res_248_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries(lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_){
_start:
{
lean_object* v___f_256_; lean_object* v___x_257_; lean_object* v_mvarId_258_; lean_object* v___y_259_; uint8_t v___y_260_; 
v___f_256_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries___closed__0));
v___x_257_ = lean_st_ref_get(v_a_250_);
v_mvarId_258_ = lean_ctor_get(v___x_257_, 0);
lean_inc(v_mvarId_258_);
lean_dec(v___x_257_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__0___redArg(v_mvarId_258_, v___f_256_, v_a_250_, v_a_251_, v_a_252_, v_a_253_, v_a_254_);
v___y_259_ = _res.v0;
v___y_260_ = _res.v1;
}
if (v___y_260_ == 0)
{
lean_object* v___x_261_; lean_object* v_mvarId_262_; lean_object* v___y_263_; uint8_t v___y_264_; 
v___x_261_ = lean_st_ref_get(v_a_250_);
v_mvarId_262_ = lean_ctor_get(v___x_261_, 0);
lean_inc(v_mvarId_262_);
lean_dec(v___x_261_);
{
struct lean_results_1 _res = l_Lean_MVarId_getNondepPropHyps(v_mvarId_262_, v_a_251_, v_a_252_, v_a_253_, v_a_254_);
v___y_263_ = _res.v0;
v___y_264_ = _res.v1;
}
if (v___y_264_ == 0)
{
lean_object* v___x_265_; lean_object* v_ctx_266_; lean_object* v_simpTheorems_267_; size_t v_sz_268_; size_t v___x_269_; lean_object* v___y_270_; uint8_t v___y_271_; 
v___x_265_ = lean_st_ref_get(v_a_250_);
v_ctx_266_ = lean_ctor_get(v___x_265_, 2);
lean_inc_ref(v_ctx_266_);
lean_dec(v___x_265_);
v_simpTheorems_267_ = lean_ctor_get(v_ctx_266_, 6);
lean_inc_ref(v_simpTheorems_267_);
lean_dec_ref(v_ctx_266_);
v_sz_268_ = lean_array_size(v___y_259_);
v___x_269_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries_spec__3(v___y_263_, v___y_259_, v_sz_268_, v___x_269_, v_simpTheorems_267_, v_a_250_, v_a_251_, v_a_252_, v_a_253_, v_a_254_);
v___y_270_ = _res.v0;
v___y_271_ = _res.v1;
}
lean_dec(v___y_259_);
lean_dec(v___y_263_);
if (v___y_271_ == 0)
{
lean_object* v___x_272_; uint8_t v_tag_273_; 
lean_dec(v___y_270_);
v___x_272_ = lean_box(0);
v_tag_273_ = 0;
struct lean_results_1 _res = {v___x_272_, v_tag_273_};
return _res;
}
else
{
uint8_t v_tag_274_; 
v_tag_274_ = 1;
struct lean_results_1 _res = {v___y_270_, v_tag_274_};
return _res;
}
}
else
{
uint8_t v_tag_275_; 
lean_dec(v___y_259_);
v_tag_275_ = 1;
struct lean_results_1 _res = {v___y_263_, v_tag_275_};
return _res;
}
}
else
{
uint8_t v_tag_276_; 
v_tag_276_ = 1;
struct lean_results_1 _res = {v___y_259_, v_tag_276_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries___boxed(lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_){
_start:
{
lean_object* v_res_283_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries(v_a_277_, v_a_278_, v_a_279_, v_a_280_, v_a_281_);
v_res_283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_283_, 0, _res.v0);
}
lean_dec(v_a_281_);
lean_dec_ref(v_a_280_);
lean_dec(v_a_279_);
lean_dec_ref(v_a_278_);
lean_dec(v_a_277_);
return v_res_283_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_getSimpTheorems___redArg(lean_object* v_a_284_){
_start:
{
lean_object* v___x_286_; lean_object* v_ctx_287_; lean_object* v_simpTheorems_288_; uint8_t v_tag_289_; 
v___x_286_ = lean_st_ref_get(v_a_284_);
v_ctx_287_ = lean_ctor_get(v___x_286_, 2);
lean_inc_ref(v_ctx_287_);
lean_dec(v___x_286_);
v_simpTheorems_288_ = lean_ctor_get(v_ctx_287_, 6);
lean_inc_ref(v_simpTheorems_288_);
lean_dec_ref(v_ctx_287_);
v_tag_289_ = 0;
struct lean_results_1 _res = {v_simpTheorems_288_, v_tag_289_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_getSimpTheorems___redArg___boxed(lean_object* v_a_290_, lean_object* v_a_291_){
_start:
{
lean_object* v_res_292_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_getSimpTheorems___redArg(v_a_290_);
v_res_292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_292_, 0, _res.v0);
}
lean_dec(v_a_290_);
return v_res_292_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_getSimpTheorems(lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_){
_start:
{
lean_object* v___x_299_; lean_object* v_ctx_300_; lean_object* v_simpTheorems_301_; uint8_t v_tag_302_; 
v___x_299_ = lean_st_ref_get(v_a_293_);
v_ctx_300_ = lean_ctor_get(v___x_299_, 2);
lean_inc_ref(v_ctx_300_);
lean_dec(v___x_299_);
v_simpTheorems_301_ = lean_ctor_get(v_ctx_300_, 6);
lean_inc_ref(v_simpTheorems_301_);
lean_dec_ref(v_ctx_300_);
v_tag_302_ = 0;
struct lean_results_1 _res = {v_simpTheorems_301_, v_tag_302_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_getSimpTheorems___boxed(lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_){
_start:
{
lean_object* v_res_309_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_getSimpTheorems(v_a_303_, v_a_304_, v_a_305_, v_a_306_, v_a_307_);
v_res_309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_309_, 0, _res.v0);
}
lean_dec(v_a_307_);
lean_dec_ref(v_a_306_);
lean_dec(v_a_305_);
lean_dec_ref(v_a_304_);
lean_dec(v_a_303_);
return v_res_309_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__0___redArg(lean_object* v___y_310_){
_start:
{
lean_object* v___x_312_; lean_object* v_ngen_313_; lean_object* v_namePrefix_314_; lean_object* v_idx_315_; lean_object* v___x_317_; uint8_t v_isShared_318_; uint8_t v_isSharedCheck_345_; 
v___x_312_ = lean_st_ref_get(v___y_310_);
v_ngen_313_ = lean_ctor_get(v___x_312_, 2);
lean_inc_ref(v_ngen_313_);
lean_dec(v___x_312_);
v_namePrefix_314_ = lean_ctor_get(v_ngen_313_, 0);
v_idx_315_ = lean_ctor_get(v_ngen_313_, 1);
v_isSharedCheck_345_ = !lean_is_exclusive(v_ngen_313_);
if (v_isSharedCheck_345_ == 0)
{
v___x_317_ = v_ngen_313_;
v_isShared_318_ = v_isSharedCheck_345_;
goto v_resetjp_316_;
}
else
{
lean_inc(v_idx_315_);
lean_inc(v_namePrefix_314_);
lean_dec(v_ngen_313_);
v___x_317_ = lean_box(0);
v_isShared_318_ = v_isSharedCheck_345_;
goto v_resetjp_316_;
}
v_resetjp_316_:
{
lean_object* v_r_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_323_; 
lean_inc(v_idx_315_);
lean_inc(v_namePrefix_314_);
v_r_319_ = l_Lean_Name_num___override(v_namePrefix_314_, v_idx_315_);
v___x_320_ = lean_unsigned_to_nat(1u);
v___x_321_ = lean_nat_add(v_idx_315_, v___x_320_);
lean_dec(v_idx_315_);
if (v_isShared_318_ == 0)
{
lean_ctor_set(v___x_317_, 1, v___x_321_);
v___x_323_ = v___x_317_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_344_; 
v_reuseFailAlloc_344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_344_, 0, v_namePrefix_314_);
lean_ctor_set(v_reuseFailAlloc_344_, 1, v___x_321_);
v___x_323_ = v_reuseFailAlloc_344_;
goto v_reusejp_322_;
}
v_reusejp_322_:
{
lean_object* v___x_324_; lean_object* v_env_325_; lean_object* v_nextMacroScope_326_; lean_object* v_auxDeclNGen_327_; lean_object* v_traceState_328_; lean_object* v_cache_329_; lean_object* v_recordedDeps_330_; lean_object* v_messages_331_; lean_object* v_infoState_332_; lean_object* v_snapshotTasks_333_; lean_object* v___x_335_; uint8_t v_isShared_336_; uint8_t v_isSharedCheck_342_; 
v___x_324_ = lean_st_ref_take(v___y_310_);
v_env_325_ = lean_ctor_get(v___x_324_, 0);
v_nextMacroScope_326_ = lean_ctor_get(v___x_324_, 1);
v_auxDeclNGen_327_ = lean_ctor_get(v___x_324_, 3);
v_traceState_328_ = lean_ctor_get(v___x_324_, 4);
v_cache_329_ = lean_ctor_get(v___x_324_, 5);
v_recordedDeps_330_ = lean_ctor_get(v___x_324_, 6);
v_messages_331_ = lean_ctor_get(v___x_324_, 7);
v_infoState_332_ = lean_ctor_get(v___x_324_, 8);
v_snapshotTasks_333_ = lean_ctor_get(v___x_324_, 9);
v_isSharedCheck_342_ = !lean_is_exclusive(v___x_324_);
if (v_isSharedCheck_342_ == 0)
{
lean_object* v_unused_343_; 
v_unused_343_ = lean_ctor_get(v___x_324_, 2);
lean_dec(v_unused_343_);
v___x_335_ = v___x_324_;
v_isShared_336_ = v_isSharedCheck_342_;
goto v_resetjp_334_;
}
else
{
lean_inc(v_snapshotTasks_333_);
lean_inc(v_infoState_332_);
lean_inc(v_messages_331_);
lean_inc(v_recordedDeps_330_);
lean_inc(v_cache_329_);
lean_inc(v_traceState_328_);
lean_inc(v_auxDeclNGen_327_);
lean_inc(v_nextMacroScope_326_);
lean_inc(v_env_325_);
lean_dec(v___x_324_);
v___x_335_ = lean_box(0);
v_isShared_336_ = v_isSharedCheck_342_;
goto v_resetjp_334_;
}
v_resetjp_334_:
{
lean_object* v___x_338_; 
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 2, v___x_323_);
v___x_338_ = v___x_335_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v_env_325_);
lean_ctor_set(v_reuseFailAlloc_341_, 1, v_nextMacroScope_326_);
lean_ctor_set(v_reuseFailAlloc_341_, 2, v___x_323_);
lean_ctor_set(v_reuseFailAlloc_341_, 3, v_auxDeclNGen_327_);
lean_ctor_set(v_reuseFailAlloc_341_, 4, v_traceState_328_);
lean_ctor_set(v_reuseFailAlloc_341_, 5, v_cache_329_);
lean_ctor_set(v_reuseFailAlloc_341_, 6, v_recordedDeps_330_);
lean_ctor_set(v_reuseFailAlloc_341_, 7, v_messages_331_);
lean_ctor_set(v_reuseFailAlloc_341_, 8, v_infoState_332_);
lean_ctor_set(v_reuseFailAlloc_341_, 9, v_snapshotTasks_333_);
v___x_338_ = v_reuseFailAlloc_341_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
lean_object* v___x_339_; uint8_t v_tag_340_; 
v___x_339_ = lean_st_ref_put(v___y_310_, v___x_338_);
v_tag_340_ = 0;
struct lean_results_1 _res = {v_r_319_, v_tag_340_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__0___redArg___boxed(lean_object* v___y_346_, lean_object* v___y_347_){
_start:
{
lean_object* v_res_348_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__0___redArg(v___y_346_);
v_res_348_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_348_, 0, _res.v0);
}
lean_dec(v___y_346_);
return v_res_348_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__0(lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_){
_start:
{
return l_Lean_mkFreshId___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__0___redArg(v___y_353_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__0___boxed(lean_object* v___y_357_, lean_object* v___y_358_, lean_object* v___y_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_){
_start:
{
lean_object* v_res_363_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__0(v___y_357_, v___y_358_, v___y_359_, v___y_360_, v___y_361_);
v_res_363_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_363_, 0, _res.v0);
}
lean_dec(v___y_361_);
lean_dec_ref(v___y_360_);
lean_dec(v___y_359_);
lean_dec_ref(v___y_358_);
lean_dec(v___y_357_);
return v_res_363_;
}
}
static lean_object* _init_l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_365_ = ((lean_object*)(l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__0));
v___x_366_ = l_Lean_stringToMessageData(v___x_365_);
return v___x_366_;
}
}
static lean_object* _init_l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_368_; lean_object* v___x_369_; 
v___x_368_ = ((lean_object*)(l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__2));
v___x_369_ = l_Lean_stringToMessageData(v___x_368_);
return v___x_369_;
}
}
static lean_object* _init_l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__5(void){
_start:
{
lean_object* v___x_371_; lean_object* v___x_372_; 
v___x_371_ = ((lean_object*)(l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__4));
v___x_372_ = l_Lean_stringToMessageData(v___x_371_);
return v___x_372_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg(lean_object* v_x_373_){
_start:
{
switch(lean_ptr_tag(v_x_373_))
{
case 0:
{
lean_object* v_declName_375_; uint8_t v_post_376_; uint8_t v_inv_377_; uint8_t v___x_378_; lean_object* v_r_379_; 
v_declName_375_ = lean_ctor_get(v_x_373_, 0);
lean_inc(v_declName_375_);
v_post_376_ = lean_ctor_get_uint8(v_x_373_, sizeof(void*)*1);
v_inv_377_ = lean_ctor_get_uint8(v_x_373_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v_x_373_, 1);
v___x_378_ = 0;
v_r_379_ = l_Lean_MessageData_ofConstName(v_declName_375_, v___x_378_);
if (v_post_376_ == 0)
{
if (v_inv_377_ == 0)
{
lean_object* v___x_380_; lean_object* v___x_381_; uint8_t v_tag_382_; 
v___x_380_ = lean_obj_once(&l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__1, &l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__1_once, _init_l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__1);
v___x_381_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_381_, 0, v___x_380_);
lean_ctor_set(v___x_381_, 1, v_r_379_);
v_tag_382_ = 0;
struct lean_results_1 _res = {v___x_381_, v_tag_382_};
return _res;
}
else
{
lean_object* v___x_383_; lean_object* v___x_384_; uint8_t v_tag_385_; 
v___x_383_ = lean_obj_once(&l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__3, &l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__3_once, _init_l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__3);
v___x_384_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_384_, 0, v___x_383_);
lean_ctor_set(v___x_384_, 1, v_r_379_);
v_tag_385_ = 0;
struct lean_results_1 _res = {v___x_384_, v_tag_385_};
return _res;
}
}
else
{
if (v_inv_377_ == 0)
{
uint8_t v_tag_386_; 
v_tag_386_ = 0;
struct lean_results_1 _res = {v_r_379_, v_tag_386_};
return _res;
}
else
{
lean_object* v___x_387_; lean_object* v___x_388_; uint8_t v_tag_389_; 
v___x_387_ = lean_obj_once(&l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__5, &l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__5_once, _init_l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___closed__5);
v___x_388_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_388_, 0, v___x_387_);
lean_ctor_set(v___x_388_, 1, v_r_379_);
v_tag_389_ = 0;
struct lean_results_1 _res = {v___x_388_, v_tag_389_};
return _res;
}
}
}
case 1:
{
lean_object* v_fvarId_390_; lean_object* v___x_391_; lean_object* v___x_392_; uint8_t v_tag_393_; 
v_fvarId_390_ = lean_ctor_get(v_x_373_, 0);
lean_inc(v_fvarId_390_);
lean_dec_ref_known(v_x_373_, 1);
v___x_391_ = l_Lean_mkFVar(v_fvarId_390_);
v___x_392_ = l_Lean_MessageData_ofExpr(v___x_391_);
v_tag_393_ = 0;
struct lean_results_1 _res = {v___x_392_, v_tag_393_};
return _res;
}
case 2:
{
lean_object* v_ref_394_; lean_object* v___x_395_; uint8_t v_tag_396_; 
v_ref_394_ = lean_ctor_get(v_x_373_, 1);
lean_inc(v_ref_394_);
lean_dec_ref_known(v_x_373_, 2);
v___x_395_ = l_Lean_MessageData_ofSyntax(v_ref_394_);
v_tag_396_ = 0;
struct lean_results_1 _res = {v___x_395_, v_tag_396_};
return _res;
}
case 3:
{
lean_object* v_name_397_; lean_object* v___x_398_; uint8_t v_tag_399_; 
v_name_397_ = lean_ctor_get(v_x_373_, 0);
lean_inc(v_name_397_);
lean_dec_ref_known(v_x_373_, 1);
v___x_398_ = l_Lean_MessageData_ofName(v_name_397_);
v_tag_399_ = 0;
struct lean_results_1 _res = {v___x_398_, v_tag_399_};
return _res;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg___boxed(lean_object* v_x_400_, lean_object* v___y_401_){
_start:
{
lean_object* v_res_402_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg(v_x_400_);
v_res_402_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_402_, 0, _res.v0);
}
return v_res_402_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1(lean_object* v_x_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_){
_start:
{
return l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg(v_x_403_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___boxed(lean_object* v_x_412_, lean_object* v___y_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_){
_start:
{
lean_object* v_res_419_; 
{
struct lean_results_1 _res = l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1(v_x_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_);
v_res_419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_419_, 0, _res.v0);
}
lean_dec(v___y_417_);
lean_dec_ref(v___y_416_);
lean_dec(v___y_415_);
lean_dec_ref(v___y_414_);
lean_dec(v___y_413_);
return v_res_419_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2_spec__2(lean_object* v_msgData_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_){
_start:
{
lean_object* v___x_426_; lean_object* v_env_427_; uint8_t v___x_428_; lean_object* v_env_429_; lean_object* v___x_430_; lean_object* v_toCold_431_; lean_object* v_mctx_432_; lean_object* v_lctx_433_; lean_object* v_options_434_; lean_object* v___x_435_; lean_object* v___x_436_; uint8_t v_tag_437_; 
v___x_426_ = lean_st_ref_get(v___y_424_);
v_env_427_ = lean_ctor_get(v___x_426_, 0);
lean_inc_ref(v_env_427_);
lean_dec(v___x_426_);
v___x_428_ = 0;
v_env_429_ = l_Lean_Environment_setRecordingDeps(v_env_427_, v___x_428_);
v___x_430_ = lean_st_ref_get(v___y_422_);
v_toCold_431_ = lean_ctor_get(v___y_423_, 0);
v_mctx_432_ = lean_ctor_get(v___x_430_, 0);
lean_inc_ref(v_mctx_432_);
lean_dec(v___x_430_);
v_lctx_433_ = lean_ctor_get(v___y_421_, 2);
v_options_434_ = lean_ctor_get(v_toCold_431_, 2);
lean_inc_ref(v_options_434_);
lean_inc_ref(v_lctx_433_);
v___x_435_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_435_, 0, v_env_429_);
lean_ctor_set(v___x_435_, 1, v_mctx_432_);
lean_ctor_set(v___x_435_, 2, v_lctx_433_);
lean_ctor_set(v___x_435_, 3, v_options_434_);
v___x_436_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_436_, 0, v___x_435_);
lean_ctor_set(v___x_436_, 1, v_msgData_420_);
v_tag_437_ = 0;
struct lean_results_1 _res = {v___x_436_, v_tag_437_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2_spec__2___boxed(lean_object* v_msgData_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_){
_start:
{
lean_object* v_res_444_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2_spec__2(v_msgData_438_, v___y_439_, v___y_440_, v___y_441_, v___y_442_);
v_res_444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_444_, 0, _res.v0);
}
lean_dec(v___y_442_);
lean_dec_ref(v___y_441_);
lean_dec(v___y_440_);
lean_dec_ref(v___y_439_);
return v_res_444_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___redArg(lean_object* v_cls_448_, lean_object* v_msg_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_){
_start:
{
lean_object* v_ref_455_; lean_object* v___y_456_; uint8_t v___y_457_; lean_object* v___x_458_; lean_object* v_traceState_459_; lean_object* v_env_460_; lean_object* v_nextMacroScope_461_; lean_object* v_ngen_462_; lean_object* v_auxDeclNGen_463_; lean_object* v_cache_464_; lean_object* v_recordedDeps_465_; lean_object* v_messages_466_; lean_object* v_infoState_467_; lean_object* v_snapshotTasks_468_; lean_object* v___x_470_; uint8_t v_isShared_471_; uint8_t v_isSharedCheck_496_; 
v_ref_455_ = lean_ctor_get(v___y_452_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2_spec__2(v_msg_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_);
v___y_456_ = _res.v0;
v___y_457_ = _res.v1;
}
v___x_458_ = lean_st_ref_take(v___y_453_);
v_traceState_459_ = lean_ctor_get(v___x_458_, 4);
v_env_460_ = lean_ctor_get(v___x_458_, 0);
v_nextMacroScope_461_ = lean_ctor_get(v___x_458_, 1);
v_ngen_462_ = lean_ctor_get(v___x_458_, 2);
v_auxDeclNGen_463_ = lean_ctor_get(v___x_458_, 3);
v_cache_464_ = lean_ctor_get(v___x_458_, 5);
v_recordedDeps_465_ = lean_ctor_get(v___x_458_, 6);
v_messages_466_ = lean_ctor_get(v___x_458_, 7);
v_infoState_467_ = lean_ctor_get(v___x_458_, 8);
v_snapshotTasks_468_ = lean_ctor_get(v___x_458_, 9);
v_isSharedCheck_496_ = !lean_is_exclusive(v___x_458_);
if (v_isSharedCheck_496_ == 0)
{
v___x_470_ = v___x_458_;
v_isShared_471_ = v_isSharedCheck_496_;
goto v_resetjp_469_;
}
else
{
lean_inc(v_snapshotTasks_468_);
lean_inc(v_infoState_467_);
lean_inc(v_messages_466_);
lean_inc(v_recordedDeps_465_);
lean_inc(v_cache_464_);
lean_inc(v_traceState_459_);
lean_inc(v_auxDeclNGen_463_);
lean_inc(v_ngen_462_);
lean_inc(v_nextMacroScope_461_);
lean_inc(v_env_460_);
lean_dec(v___x_458_);
v___x_470_ = lean_box(0);
v_isShared_471_ = v_isSharedCheck_496_;
goto v_resetjp_469_;
}
v_resetjp_469_:
{
uint64_t v_tid_472_; lean_object* v_traces_473_; lean_object* v___x_475_; uint8_t v_isShared_476_; uint8_t v_isSharedCheck_495_; 
v_tid_472_ = lean_ctor_get_uint64(v_traceState_459_, sizeof(void*)*1);
v_traces_473_ = lean_ctor_get(v_traceState_459_, 0);
v_isSharedCheck_495_ = !lean_is_exclusive(v_traceState_459_);
if (v_isSharedCheck_495_ == 0)
{
v___x_475_ = v_traceState_459_;
v_isShared_476_ = v_isSharedCheck_495_;
goto v_resetjp_474_;
}
else
{
lean_inc(v_traces_473_);
lean_dec(v_traceState_459_);
v___x_475_ = lean_box(0);
v_isShared_476_ = v_isSharedCheck_495_;
goto v_resetjp_474_;
}
v_resetjp_474_:
{
lean_object* v___x_477_; lean_object* v___x_478_; double v___x_479_; uint8_t v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_488_; 
v___x_477_ = lean_box(0);
v___x_478_ = lean_box(0);
v___x_479_ = lean_float_of_bits(0ULL);
v___x_480_ = 0;
v___x_481_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___redArg___closed__0));
v___x_482_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_482_, 0, v_cls_448_);
lean_ctor_set(v___x_482_, 1, v___x_478_);
lean_ctor_set(v___x_482_, 2, v___x_481_);
lean_ctor_set_float(v___x_482_, sizeof(void*)*3, v___x_479_);
lean_ctor_set_float(v___x_482_, sizeof(void*)*3 + 8, v___x_479_);
lean_ctor_set_uint8(v___x_482_, sizeof(void*)*3 + 16, v___x_480_);
v___x_483_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___redArg___closed__1));
v___x_484_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_484_, 0, v___x_482_);
lean_ctor_set(v___x_484_, 1, v___y_456_);
lean_ctor_set(v___x_484_, 2, v___x_483_);
lean_inc(v_ref_455_);
v___x_485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_485_, 0, v_ref_455_);
lean_ctor_set(v___x_485_, 1, v___x_484_);
v___x_486_ = l_Lean_PersistentArray_push___redArg(v_traces_473_, v___x_485_);
if (v_isShared_476_ == 0)
{
lean_ctor_set(v___x_475_, 0, v___x_486_);
v___x_488_ = v___x_475_;
goto v_reusejp_487_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v___x_486_);
lean_ctor_set_uint64(v_reuseFailAlloc_494_, sizeof(void*)*1, v_tid_472_);
v___x_488_ = v_reuseFailAlloc_494_;
goto v_reusejp_487_;
}
v_reusejp_487_:
{
lean_object* v___x_490_; 
if (v_isShared_471_ == 0)
{
lean_ctor_set(v___x_470_, 4, v___x_488_);
v___x_490_ = v___x_470_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v_env_460_);
lean_ctor_set(v_reuseFailAlloc_493_, 1, v_nextMacroScope_461_);
lean_ctor_set(v_reuseFailAlloc_493_, 2, v_ngen_462_);
lean_ctor_set(v_reuseFailAlloc_493_, 3, v_auxDeclNGen_463_);
lean_ctor_set(v_reuseFailAlloc_493_, 4, v___x_488_);
lean_ctor_set(v_reuseFailAlloc_493_, 5, v_cache_464_);
lean_ctor_set(v_reuseFailAlloc_493_, 6, v_recordedDeps_465_);
lean_ctor_set(v_reuseFailAlloc_493_, 7, v_messages_466_);
lean_ctor_set(v_reuseFailAlloc_493_, 8, v_infoState_467_);
lean_ctor_set(v_reuseFailAlloc_493_, 9, v_snapshotTasks_468_);
v___x_490_ = v_reuseFailAlloc_493_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
lean_object* v___x_491_; uint8_t v_tag_492_; 
v___x_491_ = lean_st_ref_put(v___y_453_, v___x_490_);
v_tag_492_ = 0;
struct lean_results_1 _res = {v___x_477_, v_tag_492_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___redArg___boxed(lean_object* v_cls_497_, lean_object* v_msg_498_, lean_object* v___y_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_){
_start:
{
lean_object* v_res_504_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___redArg(v_cls_497_, v_msg_498_, v___y_499_, v___y_500_, v___y_501_, v___y_502_);
v_res_504_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_504_, 0, _res.v0);
}
lean_dec(v___y_502_);
lean_dec_ref(v___y_501_);
lean_dec(v___y_500_);
lean_dec_ref(v___y_499_);
return v_res_504_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___lam__0(lean_object* v_fvarId_505_, lean_object* v_fst_506_, lean_object* v_snd_507_, lean_object* v___x_508_, uint8_t v___x_509_, lean_object* v___x_510_, lean_object* v_a_511_, lean_object* v___x_512_, lean_object* v_userName_513_, lean_object* v_origType_514_, lean_object* v_____r_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_, lean_object* v___y_520_){
_start:
{
lean_object* v___x_522_; lean_object* v_ctx_523_; lean_object* v_simpTheorems_524_; lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___y_527_; uint8_t v___y_528_; 
v___x_522_ = lean_st_ref_get(v___y_516_);
v_ctx_523_ = lean_ctor_get(v___x_522_, 2);
lean_inc_ref(v_ctx_523_);
lean_dec(v___x_522_);
v_simpTheorems_524_ = lean_ctor_get(v_ctx_523_, 6);
lean_inc_ref(v_simpTheorems_524_);
lean_dec_ref(v_ctx_523_);
lean_inc(v_fvarId_505_);
v___x_525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_525_, 0, v_fvarId_505_);
v___x_526_ = l_Lean_Meta_SimpTheoremsArray_eraseTheorem(v_simpTheorems_524_, v___x_525_);
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__0___redArg(v___y_520_);
v___y_527_ = _res.v0;
v___y_528_ = _res.v1;
}
if (v___y_528_ == 0)
{
lean_object* v___y_529_; uint8_t v___y_530_; 
lean_inc_ref(v_snd_507_);
lean_inc_ref(v_fst_506_);
{
struct lean_results_1 _res = l_Lean_Meta_mkExpectedTypeHint(v_fst_506_, v_snd_507_, v___y_517_, v___y_518_, v___y_519_, v___y_520_);
v___y_529_ = _res.v0;
v___y_530_ = _res.v1;
}
if (v___y_530_ == 0)
{
lean_object* v_indexConfig_531_; lean_object* v___x_532_; lean_object* v___y_533_; uint8_t v___y_534_; 
v_indexConfig_531_ = lean_ctor_get(v___x_508_, 5);
v___x_532_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_532_, 0, v___y_527_);
lean_inc_ref(v_indexConfig_531_);
lean_inc_ref(v___x_532_);
{
struct lean_results_1 _res = l_Lean_Meta_SimpTheoremsArray_addTheorem(v___x_526_, v___x_532_, v___y_529_, v_indexConfig_531_, v___y_517_, v___y_518_, v___y_519_, v___y_520_);
v___y_533_ = _res.v0;
v___y_534_ = _res.v1;
}
if (v___y_534_ == 0)
{
lean_object* v___x_535_; lean_object* v_mvarId_536_; lean_object* v_entries_537_; lean_object* v_simprocs_538_; lean_object* v_usedTheorems_539_; lean_object* v_diag_540_; lean_object* v___x_542_; uint8_t v_isShared_543_; uint8_t v_isSharedCheck_558_; 
v___x_535_ = lean_st_ref_take(v___y_516_);
v_mvarId_536_ = lean_ctor_get(v___x_535_, 0);
v_entries_537_ = lean_ctor_get(v___x_535_, 1);
v_simprocs_538_ = lean_ctor_get(v___x_535_, 3);
v_usedTheorems_539_ = lean_ctor_get(v___x_535_, 4);
v_diag_540_ = lean_ctor_get(v___x_535_, 5);
v_isSharedCheck_558_ = !lean_is_exclusive(v___x_535_);
if (v_isSharedCheck_558_ == 0)
{
lean_object* v_unused_559_; 
v_unused_559_ = lean_ctor_get(v___x_535_, 2);
lean_dec(v_unused_559_);
v___x_542_ = v___x_535_;
v_isShared_543_ = v_isSharedCheck_558_;
goto v_resetjp_541_;
}
else
{
lean_inc(v_diag_540_);
lean_inc(v_usedTheorems_539_);
lean_inc(v_simprocs_538_);
lean_inc(v_entries_537_);
lean_inc(v_mvarId_536_);
lean_dec(v___x_535_);
v___x_542_ = lean_box(0);
v_isShared_543_ = v_isSharedCheck_558_;
goto v_resetjp_541_;
}
v_resetjp_541_:
{
lean_object* v___y_545_; lean_object* v___x_553_; uint8_t v___x_554_; 
v___x_553_ = lean_array_get_size(v_entries_537_);
v___x_554_ = lean_nat_dec_lt(v_a_511_, v___x_553_);
if (v___x_554_ == 0)
{
lean_dec_ref_known(v___x_532_, 1);
lean_dec_ref(v_origType_514_);
lean_dec(v_userName_513_);
lean_dec_ref(v_snd_507_);
lean_dec_ref(v_fst_506_);
lean_dec(v_fvarId_505_);
v___y_545_ = v_entries_537_;
goto v___jp_544_;
}
else
{
lean_object* v_xs_x27_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v_xs_x27_555_ = lean_array_fset(v_entries_537_, v_a_511_, v___x_512_);
v___x_556_ = lean_alloc_ctor(0, 6, 0);
lean_ctor_set(v___x_556_, 0, v_fvarId_505_);
lean_ctor_set(v___x_556_, 1, v_userName_513_);
lean_ctor_set(v___x_556_, 2, v___x_532_);
lean_ctor_set(v___x_556_, 3, v_origType_514_);
lean_ctor_set(v___x_556_, 4, v_snd_507_);
lean_ctor_set(v___x_556_, 5, v_fst_506_);
v___x_557_ = lean_array_fset(v_xs_x27_555_, v_a_511_, v___x_556_);
v___y_545_ = v___x_557_;
goto v___jp_544_;
}
v___jp_544_:
{
lean_object* v___x_546_; lean_object* v___x_548_; 
v___x_546_ = l_Lean_Meta_Simp_Context_setSimpTheorems(v___x_508_, v___y_533_);
if (v_isShared_543_ == 0)
{
lean_ctor_set(v___x_542_, 2, v___x_546_);
lean_ctor_set(v___x_542_, 1, v___y_545_);
v___x_548_ = v___x_542_;
goto v_reusejp_547_;
}
else
{
lean_object* v_reuseFailAlloc_552_; 
v_reuseFailAlloc_552_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_552_, 0, v_mvarId_536_);
lean_ctor_set(v_reuseFailAlloc_552_, 1, v___y_545_);
lean_ctor_set(v_reuseFailAlloc_552_, 2, v___x_546_);
lean_ctor_set(v_reuseFailAlloc_552_, 3, v_simprocs_538_);
lean_ctor_set(v_reuseFailAlloc_552_, 4, v_usedTheorems_539_);
lean_ctor_set(v_reuseFailAlloc_552_, 5, v_diag_540_);
v___x_548_ = v_reuseFailAlloc_552_;
goto v_reusejp_547_;
}
v_reusejp_547_:
{
lean_object* v___x_549_; lean_object* v___x_550_; uint8_t v_tag_551_; 
lean_ctor_set_uint8(v___x_548_, sizeof(void*)*6, v___x_509_);
v___x_549_ = lean_st_ref_put(v___y_516_, v___x_548_);
v___x_550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_550_, 0, v___x_510_);
v_tag_551_ = 0;
struct lean_results_1 _res = {v___x_550_, v_tag_551_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_560_; 
lean_dec_ref_known(v___x_532_, 1);
lean_dec_ref(v_origType_514_);
lean_dec(v_userName_513_);
lean_dec_ref(v___x_510_);
lean_dec_ref(v___x_508_);
lean_dec_ref(v_snd_507_);
lean_dec_ref(v_fst_506_);
lean_dec(v_fvarId_505_);
v_tag_560_ = 1;
struct lean_results_1 _res = {v___y_533_, v_tag_560_};
return _res;
}
}
else
{
uint8_t v_tag_561_; 
lean_dec(v___y_527_);
lean_dec_ref(v___x_526_);
lean_dec_ref(v_origType_514_);
lean_dec(v_userName_513_);
lean_dec_ref(v___x_510_);
lean_dec_ref(v___x_508_);
lean_dec_ref(v_snd_507_);
lean_dec_ref(v_fst_506_);
lean_dec(v_fvarId_505_);
v_tag_561_ = 1;
struct lean_results_1 _res = {v___y_529_, v_tag_561_};
return _res;
}
}
else
{
uint8_t v_tag_562_; 
lean_dec_ref(v___x_526_);
lean_dec_ref(v_origType_514_);
lean_dec(v_userName_513_);
lean_dec_ref(v___x_510_);
lean_dec_ref(v___x_508_);
lean_dec_ref(v_snd_507_);
lean_dec_ref(v_fst_506_);
lean_dec(v_fvarId_505_);
v_tag_562_ = 1;
struct lean_results_1 _res = {v___y_527_, v_tag_562_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_fvarId_563_ = _args[0];
lean_object* v_fst_564_ = _args[1];
lean_object* v_snd_565_ = _args[2];
lean_object* v___x_566_ = _args[3];
lean_object* v___x_567_ = _args[4];
lean_object* v___x_568_ = _args[5];
lean_object* v_a_569_ = _args[6];
lean_object* v___x_570_ = _args[7];
lean_object* v_userName_571_ = _args[8];
lean_object* v_origType_572_ = _args[9];
lean_object* v_____r_573_ = _args[10];
lean_object* v___y_574_ = _args[11];
lean_object* v___y_575_ = _args[12];
lean_object* v___y_576_ = _args[13];
lean_object* v___y_577_ = _args[14];
lean_object* v___y_578_ = _args[15];
lean_object* v___y_579_ = _args[16];
_start:
{
uint8_t v___x_23156__boxed_580_; lean_object* v_res_581_; 
v___x_23156__boxed_580_ = lean_unbox(v___x_567_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___lam__0(v_fvarId_563_, v_fst_564_, v_snd_565_, v___x_566_, v___x_23156__boxed_580_, v___x_568_, v_a_569_, v___x_570_, v_userName_571_, v_origType_572_, v_____r_573_, v___y_574_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
v_res_581_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_581_, 0, _res.v0);
}
lean_dec(v___y_578_);
lean_dec_ref(v___y_577_);
lean_dec(v___y_576_);
lean_dec_ref(v___y_575_);
lean_dec(v___y_574_);
lean_dec(v_a_569_);
return v_res_581_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__8(void){
_start:
{
lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; 
v___x_597_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__5));
v___x_598_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__7));
v___x_599_ = l_Lean_Name_append(v___x_598_, v___x_597_);
return v___x_599_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__10(void){
_start:
{
lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_601_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__9));
v___x_602_ = l_Lean_stringToMessageData(v___x_601_);
return v___x_602_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__12(void){
_start:
{
lean_object* v___x_604_; lean_object* v___x_605_; 
v___x_604_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__11));
v___x_605_ = l_Lean_stringToMessageData(v___x_604_);
return v___x_605_;
}
}
static lean_object* _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__14(void){
_start:
{
lean_object* v___x_607_; lean_object* v___x_608_; 
v___x_607_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__13));
v___x_608_ = l_Lean_stringToMessageData(v___x_607_);
return v___x_608_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg(lean_object* v_upperBound_609_, lean_object* v___x_610_, lean_object* v___x_611_, lean_object* v_a_612_, lean_object* v_b_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_, lean_object* v___y_618_){
_start:
{
lean_object* v_a_621_; lean_object* v___y_627_; uint8_t v___x_634_; 
v___x_634_ = lean_nat_dec_lt(v_a_612_, v_upperBound_609_);
if (v___x_634_ == 0)
{
uint8_t v_tag_635_; 
lean_dec(v_a_612_);
lean_dec_ref(v___x_611_);
v_tag_635_ = 0;
struct lean_results_1 _res = {v_b_613_, v_tag_635_};
return _res;
}
else
{
lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v_ctx_641_; lean_object* v___x_642_; lean_object* v_ctx_643_; lean_object* v_simpTheorems_644_; lean_object* v_fvarId_645_; lean_object* v_userName_646_; lean_object* v_id_647_; lean_object* v_origType_648_; lean_object* v_type_649_; lean_object* v_proof_650_; lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v_mvarId_655_; lean_object* v_usedTheorems_656_; lean_object* v_diag_657_; lean_object* v___x_658_; uint8_t v___x_659_; lean_object* v___y_660_; uint8_t v___y_661_; 
lean_dec_ref(v_b_613_);
v___x_636_ = lean_box(0);
v___x_637_ = lean_box(0);
v___x_638_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__0));
v___x_639_ = lean_array_fget_borrowed(v___x_610_, v_a_612_);
v___x_640_ = lean_st_ref_get(v___y_614_);
v_ctx_641_ = lean_ctor_get(v___x_640_, 2);
lean_inc_ref(v_ctx_641_);
lean_dec(v___x_640_);
v___x_642_ = lean_st_ref_get(v___y_614_);
v_ctx_643_ = lean_ctor_get(v___x_642_, 2);
lean_inc_ref(v_ctx_643_);
lean_dec(v___x_642_);
v_simpTheorems_644_ = lean_ctor_get(v_ctx_643_, 6);
lean_inc_ref(v_simpTheorems_644_);
lean_dec_ref(v_ctx_643_);
v_fvarId_645_ = lean_ctor_get(v___x_639_, 0);
v_userName_646_ = lean_ctor_get(v___x_639_, 1);
v_id_647_ = lean_ctor_get(v___x_639_, 2);
v_origType_648_ = lean_ctor_get(v___x_639_, 3);
v_type_649_ = lean_ctor_get(v___x_639_, 4);
v_proof_650_ = lean_ctor_get(v___x_639_, 5);
lean_inc_ref(v_id_647_);
v___x_651_ = l_Lean_Meta_SimpTheoremsArray_eraseTheorem(v_simpTheorems_644_, v_id_647_);
v___x_652_ = l_Lean_Meta_Simp_Context_setSimpTheorems(v_ctx_641_, v___x_651_);
v___x_653_ = lean_st_ref_get(v___y_614_);
v___x_654_ = lean_st_ref_get(v___y_614_);
v_mvarId_655_ = lean_ctor_get(v___x_653_, 0);
lean_inc(v_mvarId_655_);
lean_dec(v___x_653_);
v_usedTheorems_656_ = lean_ctor_get(v___x_654_, 4);
lean_inc_ref(v_usedTheorems_656_);
v_diag_657_ = lean_ctor_get(v___x_654_, 5);
lean_inc_ref(v_diag_657_);
lean_dec(v___x_654_);
v___x_658_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_658_, 0, v_usedTheorems_656_);
lean_ctor_set(v___x_658_, 1, v_diag_657_);
v___x_659_ = 0;
lean_inc_ref(v___x_611_);
lean_inc_ref(v___x_652_);
lean_inc_ref(v_type_649_);
lean_inc_ref(v_proof_650_);
{
struct lean_results_1 _res = l_Lean_Meta_simpStep(v_mvarId_655_, v_proof_650_, v_type_649_, v___x_652_, v___x_611_, v___x_637_, v___x_634_, v___x_658_, v___x_659_, v___y_615_, v___y_616_, v___y_617_, v___y_618_);
v___y_660_ = _res.v0;
v___y_661_ = _res.v1;
}
lean_dec_ref_known(v___x_658_, 2);
if (v___y_661_ == 0)
{
lean_object* v_fst_662_; lean_object* v_snd_663_; lean_object* v___x_665_; uint8_t v_isShared_666_; uint8_t v_isSharedCheck_733_; 
v_fst_662_ = lean_ctor_get(v___y_660_, 0);
v_snd_663_ = lean_ctor_get(v___y_660_, 1);
v_isSharedCheck_733_ = !lean_is_exclusive(v___y_660_);
if (v_isSharedCheck_733_ == 0)
{
v___x_665_ = v___y_660_;
v_isShared_666_ = v_isSharedCheck_733_;
goto v_resetjp_664_;
}
else
{
lean_inc(v_snd_663_);
lean_inc(v_fst_662_);
lean_dec(v___y_660_);
v___x_665_ = lean_box(0);
v_isShared_666_ = v_isSharedCheck_733_;
goto v_resetjp_664_;
}
v_resetjp_664_:
{
lean_object* v___x_667_; uint8_t v_modified_668_; lean_object* v_mvarId_669_; lean_object* v_entries_670_; lean_object* v_ctx_671_; lean_object* v_simprocs_672_; lean_object* v___x_674_; uint8_t v_isShared_675_; uint8_t v_isSharedCheck_730_; 
v___x_667_ = lean_st_ref_take(v___y_614_);
v_modified_668_ = lean_ctor_get_uint8(v___x_667_, sizeof(void*)*6);
v_mvarId_669_ = lean_ctor_get(v___x_667_, 0);
v_entries_670_ = lean_ctor_get(v___x_667_, 1);
v_ctx_671_ = lean_ctor_get(v___x_667_, 2);
v_simprocs_672_ = lean_ctor_get(v___x_667_, 3);
v_isSharedCheck_730_ = !lean_is_exclusive(v___x_667_);
if (v_isSharedCheck_730_ == 0)
{
lean_object* v_unused_731_; lean_object* v_unused_732_; 
v_unused_731_ = lean_ctor_get(v___x_667_, 5);
lean_dec(v_unused_731_);
v_unused_732_ = lean_ctor_get(v___x_667_, 4);
lean_dec(v_unused_732_);
v___x_674_ = v___x_667_;
v_isShared_675_ = v_isSharedCheck_730_;
goto v_resetjp_673_;
}
else
{
lean_inc(v_simprocs_672_);
lean_inc(v_ctx_671_);
lean_inc(v_entries_670_);
lean_inc(v_mvarId_669_);
lean_dec(v___x_667_);
v___x_674_ = lean_box(0);
v_isShared_675_ = v_isSharedCheck_730_;
goto v_resetjp_673_;
}
v_resetjp_673_:
{
lean_object* v_usedTheorems_676_; lean_object* v_diag_677_; lean_object* v___x_679_; uint8_t v_isShared_680_; uint8_t v_isSharedCheck_729_; 
v_usedTheorems_676_ = lean_ctor_get(v_snd_663_, 0);
v_diag_677_ = lean_ctor_get(v_snd_663_, 1);
v_isSharedCheck_729_ = !lean_is_exclusive(v_snd_663_);
if (v_isSharedCheck_729_ == 0)
{
v___x_679_ = v_snd_663_;
v_isShared_680_ = v_isSharedCheck_729_;
goto v_resetjp_678_;
}
else
{
lean_inc(v_diag_677_);
lean_inc(v_usedTheorems_676_);
lean_dec(v_snd_663_);
v___x_679_ = lean_box(0);
v_isShared_680_ = v_isSharedCheck_729_;
goto v_resetjp_678_;
}
v_resetjp_678_:
{
lean_object* v___x_682_; 
if (v_isShared_675_ == 0)
{
lean_ctor_set(v___x_674_, 5, v_diag_677_);
lean_ctor_set(v___x_674_, 4, v_usedTheorems_676_);
v___x_682_ = v___x_674_;
goto v_reusejp_681_;
}
else
{
lean_object* v_reuseFailAlloc_728_; 
v_reuseFailAlloc_728_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_728_, 0, v_mvarId_669_);
lean_ctor_set(v_reuseFailAlloc_728_, 1, v_entries_670_);
lean_ctor_set(v_reuseFailAlloc_728_, 2, v_ctx_671_);
lean_ctor_set(v_reuseFailAlloc_728_, 3, v_simprocs_672_);
lean_ctor_set(v_reuseFailAlloc_728_, 4, v_usedTheorems_676_);
lean_ctor_set(v_reuseFailAlloc_728_, 5, v_diag_677_);
lean_ctor_set_uint8(v_reuseFailAlloc_728_, sizeof(void*)*6, v_modified_668_);
v___x_682_ = v_reuseFailAlloc_728_;
goto v_reusejp_681_;
}
v_reusejp_681_:
{
lean_object* v___x_683_; 
v___x_683_ = lean_st_ref_put(v___y_614_, v___x_682_);
if (!lean_is_scalar(v_fst_662_))
{
lean_object* v_val_690_; lean_object* v_fst_691_; lean_object* v_snd_692_; lean_object* v___x_694_; uint8_t v_isShared_695_; uint8_t v_isSharedCheck_727_; 
lean_del_object(v___x_665_);
v_val_690_ = lean_ctor_get(v_fst_662_, 0);
lean_inc(v_val_690_);
lean_dec_ref_known(v_fst_662_, 1);
v_fst_691_ = lean_ctor_get(v_val_690_, 0);
v_snd_692_ = lean_ctor_get(v_val_690_, 1);
v_isSharedCheck_727_ = !lean_is_exclusive(v_val_690_);
if (v_isSharedCheck_727_ == 0)
{
v___x_694_ = v_val_690_;
v_isShared_695_ = v_isSharedCheck_727_;
goto v_resetjp_693_;
}
else
{
lean_inc(v_snd_692_);
lean_inc(v_fst_691_);
lean_dec(v_val_690_);
v___x_694_ = lean_box(0);
v_isShared_695_ = v_isSharedCheck_727_;
goto v_resetjp_693_;
}
v_resetjp_693_:
{
uint8_t v___x_696_; 
v___x_696_ = lean_expr_eqv(v_snd_692_, v_type_649_);
if (v___x_696_ == 0)
{
lean_object* v_toCold_697_; lean_object* v_options_698_; lean_object* v_inheritedTraceOptions_699_; uint8_t v_hasTrace_700_; 
v_toCold_697_ = lean_ctor_get(v___y_617_, 0);
v_options_698_ = lean_ctor_get(v_toCold_697_, 2);
v_inheritedTraceOptions_699_ = lean_ctor_get(v_toCold_697_, 11);
v_hasTrace_700_ = lean_ctor_get_uint8(v_options_698_, sizeof(void*)*1);
if (v_hasTrace_700_ == 0)
{
lean_del_object(v___x_694_);
lean_del_object(v___x_679_);
goto v___jp_701_;
}
else
{
lean_object* v___x_703_; lean_object* v___x_704_; uint8_t v___x_705_; 
v___x_703_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__5));
v___x_704_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__8, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__8_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__8);
v___x_705_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_699_, v_options_698_, v___x_704_);
if (v___x_705_ == 0)
{
lean_del_object(v___x_694_);
lean_del_object(v___x_679_);
goto v___jp_701_;
}
else
{
lean_object* v___y_706_; uint8_t v___y_707_; 
lean_inc_ref(v_id_647_);
{
struct lean_results_1 _res = l_Lean_Meta_ppOrigin___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__1___redArg(v_id_647_);
v___y_706_ = _res.v0;
v___y_707_ = _res.v1;
}
if (v___y_707_ == 0)
{
lean_object* v___x_708_; lean_object* v___x_710_; 
v___x_708_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__10, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__10_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__10);
if (v_isShared_695_ == 0)
{
lean_ctor_set_tag(v___x_694_, 8);
lean_ctor_set(v___x_694_, 1, v___y_706_);
lean_ctor_set(v___x_694_, 0, v___x_708_);
v___x_710_ = v___x_694_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_725_; 
v_reuseFailAlloc_725_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_725_, 0, v___x_708_);
lean_ctor_set(v_reuseFailAlloc_725_, 1, v___y_706_);
v___x_710_ = v_reuseFailAlloc_725_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
lean_object* v___x_711_; lean_object* v___x_713_; 
v___x_711_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__12, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__12_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__12);
if (v_isShared_680_ == 0)
{
lean_ctor_set_tag(v___x_679_, 8);
lean_ctor_set(v___x_679_, 1, v___x_711_);
lean_ctor_set(v___x_679_, 0, v___x_710_);
v___x_713_ = v___x_679_;
goto v_reusejp_712_;
}
else
{
lean_object* v_reuseFailAlloc_724_; 
v_reuseFailAlloc_724_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_724_, 0, v___x_710_);
lean_ctor_set(v_reuseFailAlloc_724_, 1, v___x_711_);
v___x_713_ = v_reuseFailAlloc_724_;
goto v_reusejp_712_;
}
v_reusejp_712_:
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___y_720_; uint8_t v___y_721_; 
lean_inc_ref(v_type_649_);
v___x_714_ = l_Lean_MessageData_ofExpr(v_type_649_);
v___x_715_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_715_, 0, v___x_713_);
lean_ctor_set(v___x_715_, 1, v___x_714_);
v___x_716_ = lean_obj_once(&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__14, &l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__14_once, _init_l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__14);
v___x_717_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_717_, 0, v___x_715_);
lean_ctor_set(v___x_717_, 1, v___x_716_);
lean_inc(v_snd_692_);
v___x_718_ = l_Lean_MessageData_ofExpr(v_snd_692_);
v___x_719_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_719_, 0, v___x_717_);
lean_ctor_set(v___x_719_, 1, v___x_718_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___redArg(v___x_703_, v___x_719_, v___y_615_, v___y_616_, v___y_617_, v___y_618_);
v___y_720_ = _res.v0;
v___y_721_ = _res.v1;
}
if (v___y_721_ == 0)
{
lean_object* v___x_722_; 
lean_inc_ref(v_origType_648_);
lean_inc(v_userName_646_);
lean_inc(v_fvarId_645_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___lam__0(v_fvarId_645_, v_fst_691_, v_snd_692_, v___x_652_, v___x_634_, v___x_638_, v_a_612_, v___x_636_, v_userName_646_, v_origType_648_, v___y_720_, v___y_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_);
v___x_722_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_722_, 0, _res.v0);
}
v___y_627_ = v___x_722_;
goto v___jp_626_;
}
else
{
uint8_t v_tag_723_; 
lean_dec(v_snd_692_);
lean_dec(v_fst_691_);
lean_dec_ref(v___x_652_);
lean_dec(v_a_612_);
lean_dec_ref(v___x_611_);
v_tag_723_ = 1;
struct lean_results_1 _res = {v___y_720_, v_tag_723_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_726_; 
lean_del_object(v___x_694_);
lean_dec(v_snd_692_);
lean_dec(v_fst_691_);
lean_del_object(v___x_679_);
lean_dec_ref(v___x_652_);
lean_dec(v_a_612_);
lean_dec_ref(v___x_611_);
v_tag_726_ = 1;
struct lean_results_1 _res = {v___y_706_, v_tag_726_};
return _res;
}
}
}
v___jp_701_:
{
lean_object* v___x_702_; 
lean_inc_ref(v_origType_648_);
lean_inc(v_userName_646_);
lean_inc(v_fvarId_645_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___lam__0(v_fvarId_645_, v_fst_691_, v_snd_692_, v___x_652_, v___x_634_, v___x_638_, v_a_612_, v___x_636_, v_userName_646_, v_origType_648_, v___x_636_, v___y_614_, v___y_615_, v___y_616_, v___y_617_, v___y_618_);
v___x_702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_702_, 0, _res.v0);
}
v___y_627_ = v___x_702_;
goto v___jp_626_;
}
}
else
{
lean_del_object(v___x_694_);
lean_dec(v_snd_692_);
lean_dec(v_fst_691_);
lean_del_object(v___x_679_);
lean_dec_ref(v___x_652_);
v_a_621_ = v___x_638_;
goto v___jp_620_;
}
}
}
else
{
lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_687_; 
lean_del_object(v___x_679_);
lean_dec_ref(v___x_652_);
lean_dec(v_a_612_);
lean_dec_ref(v___x_611_);
v___x_684_ = lean_box(v___x_634_);
v___x_685_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_685_, 0, v___x_684_);
if (v_isShared_666_ == 0)
{
lean_ctor_set(v___x_665_, 1, v___x_636_);
lean_ctor_set(v___x_665_, 0, v___x_685_);
v___x_687_ = v___x_665_;
goto v_reusejp_686_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v___x_685_);
lean_ctor_set(v_reuseFailAlloc_689_, 1, v___x_636_);
v___x_687_ = v_reuseFailAlloc_689_;
goto v_reusejp_686_;
}
v_reusejp_686_:
{
uint8_t v_tag_688_; 
v_tag_688_ = 0;
struct lean_results_1 _res = {v___x_687_, v_tag_688_};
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
uint8_t v_tag_734_; 
lean_dec_ref(v___x_652_);
lean_dec(v_a_612_);
lean_dec_ref(v___x_611_);
v_tag_734_ = 1;
struct lean_results_1 _res = {v___y_660_, v_tag_734_};
return _res;
}
}
v___jp_620_:
{
lean_object* v___x_622_; lean_object* v___x_623_; 
v___x_622_ = lean_unsigned_to_nat(1u);
v___x_623_ = lean_nat_add(v_a_612_, v___x_622_);
lean_dec(v_a_612_);
v_a_612_ = v___x_623_;
v_b_613_ = v_a_621_;
goto _start;
}
v___jp_626_:
{
if (lean_ptr_tag(v___y_627_) == 0)
{
lean_object* v_a_628_; 
v_a_628_ = lean_ctor_get(v___y_627_, 0);
lean_inc(v_a_628_);
lean_dec_ref_known(v___y_627_, 1);
if (lean_obj_tag(v_a_628_) == 0)
{
lean_object* v_a_629_; uint8_t v_tag_630_; 
lean_dec(v_a_612_);
lean_dec_ref(v___x_611_);
v_a_629_ = lean_ctor_get(v_a_628_, 0);
lean_inc(v_a_629_);
lean_dec_ref_known(v_a_628_, 1);
v_tag_630_ = 0;
struct lean_results_1 _res = {v_a_629_, v_tag_630_};
return _res;
}
else
{
lean_object* v_a_631_; 
v_a_631_ = lean_ctor_get(v_a_628_, 0);
lean_inc(v_a_631_);
lean_dec_ref_known(v_a_628_, 1);
v_a_621_ = v_a_631_;
goto v___jp_620_;
}
}
else
{
lean_object* v_a_632_; uint8_t v_tag_633_; 
lean_dec(v_a_612_);
lean_dec_ref(v___x_611_);
v_a_632_ = lean_ctor_get(v___y_627_, 0);
lean_inc(v_a_632_);
lean_dec_ref_known(v___y_627_, 1);
v_tag_633_ = 1;
struct lean_results_1 _res = {v_a_632_, v_tag_633_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___boxed(lean_object* v_upperBound_735_, lean_object* v___x_736_, lean_object* v___x_737_, lean_object* v_a_738_, lean_object* v_b_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_){
_start:
{
lean_object* v_res_746_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg(v_upperBound_735_, v___x_736_, v___x_737_, v_a_738_, v_b_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_);
v_res_746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_746_, 0, _res.v0);
}
lean_dec(v___y_744_);
lean_dec_ref(v___y_743_);
lean_dec(v___y_742_);
lean_dec_ref(v___y_741_);
lean_dec(v___y_740_);
lean_dec_ref(v___x_736_);
lean_dec(v_upperBound_735_);
return v_res_746_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop(lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_){
_start:
{
lean_object* v___x_753_; lean_object* v_mvarId_754_; lean_object* v_entries_755_; lean_object* v_ctx_756_; lean_object* v_simprocs_757_; lean_object* v_usedTheorems_758_; lean_object* v_diag_759_; lean_object* v___x_761_; uint8_t v_isShared_762_; uint8_t v_isSharedCheck_852_; 
v___x_753_ = lean_st_ref_take(v_a_747_);
v_mvarId_754_ = lean_ctor_get(v___x_753_, 0);
v_entries_755_ = lean_ctor_get(v___x_753_, 1);
v_ctx_756_ = lean_ctor_get(v___x_753_, 2);
v_simprocs_757_ = lean_ctor_get(v___x_753_, 3);
v_usedTheorems_758_ = lean_ctor_get(v___x_753_, 4);
v_diag_759_ = lean_ctor_get(v___x_753_, 5);
v_isSharedCheck_852_ = !lean_is_exclusive(v___x_753_);
if (v_isSharedCheck_852_ == 0)
{
v___x_761_ = v___x_753_;
v_isShared_762_ = v_isSharedCheck_852_;
goto v_resetjp_760_;
}
else
{
lean_inc(v_diag_759_);
lean_inc(v_usedTheorems_758_);
lean_inc(v_simprocs_757_);
lean_inc(v_ctx_756_);
lean_inc(v_entries_755_);
lean_inc(v_mvarId_754_);
lean_dec(v___x_753_);
v___x_761_ = lean_box(0);
v_isShared_762_ = v_isSharedCheck_852_;
goto v_resetjp_760_;
}
v_resetjp_760_:
{
uint8_t v___x_763_; lean_object* v___y_765_; lean_object* v___y_766_; lean_object* v___y_767_; lean_object* v___y_768_; lean_object* v___y_769_; lean_object* v___x_777_; 
v___x_763_ = 0;
if (v_isShared_762_ == 0)
{
v___x_777_ = v___x_761_;
goto v_reusejp_776_;
}
else
{
lean_object* v_reuseFailAlloc_851_; 
v_reuseFailAlloc_851_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_851_, 0, v_mvarId_754_);
lean_ctor_set(v_reuseFailAlloc_851_, 1, v_entries_755_);
lean_ctor_set(v_reuseFailAlloc_851_, 2, v_ctx_756_);
lean_ctor_set(v_reuseFailAlloc_851_, 3, v_simprocs_757_);
lean_ctor_set(v_reuseFailAlloc_851_, 4, v_usedTheorems_758_);
lean_ctor_set(v_reuseFailAlloc_851_, 5, v_diag_759_);
v___x_777_ = v_reuseFailAlloc_851_;
goto v_reusejp_776_;
}
v___jp_764_:
{
lean_object* v___x_770_; uint8_t v_modified_771_; 
v___x_770_ = lean_st_ref_get(v___y_765_);
v_modified_771_ = lean_ctor_get_uint8(v___x_770_, sizeof(void*)*6);
lean_dec(v___x_770_);
if (v_modified_771_ == 0)
{
uint8_t v_tag_772_; lean_object* v___x_773_; 
v_tag_772_ = 0;
v___x_773_ = lean_box(v___x_763_);
struct lean_results_1 _res = {v___x_773_, v_tag_772_};
return _res;
}
else
{
v_a_747_ = v___y_765_;
v_a_748_ = v___y_766_;
v_a_749_ = v___y_767_;
v_a_750_ = v___y_768_;
v_a_751_ = v___y_769_;
goto _start;
}
}
v_reusejp_776_:
{
lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v_simprocs_780_; lean_object* v___x_781_; lean_object* v_entries_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___y_787_; uint8_t v___y_788_; 
lean_ctor_set_uint8(v___x_777_, sizeof(void*)*6, v___x_763_);
v___x_778_ = lean_st_ref_put(v_a_747_, v___x_777_);
v___x_779_ = lean_st_ref_get(v_a_747_);
v_simprocs_780_ = lean_ctor_get(v___x_779_, 3);
lean_inc_ref_n(v_simprocs_780_, 2);
lean_dec(v___x_779_);
v___x_781_ = lean_st_ref_get(v_a_747_);
v_entries_782_ = lean_ctor_get(v___x_781_, 1);
lean_inc_ref(v_entries_782_);
lean_dec(v___x_781_);
v___x_783_ = lean_array_get_size(v_entries_782_);
v___x_784_ = lean_unsigned_to_nat(0u);
v___x_785_ = lean_box(0);
v___x_786_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg(v___x_783_, v_entries_782_, v_simprocs_780_, v___x_784_, v___x_786_, v_a_747_, v_a_748_, v_a_749_, v_a_750_, v_a_751_);
v___y_787_ = _res.v0;
v___y_788_ = _res.v1;
}
lean_dec_ref(v_entries_782_);
if (v___y_788_ == 0)
{
lean_object* v_fst_789_; lean_object* v___x_791_; uint8_t v_isShared_792_; uint8_t v_isSharedCheck_848_; 
v_fst_789_ = lean_ctor_get(v___y_787_, 0);
v_isSharedCheck_848_ = !lean_is_exclusive(v___y_787_);
if (v_isSharedCheck_848_ == 0)
{
lean_object* v_unused_849_; 
v_unused_849_ = lean_ctor_get(v___y_787_, 1);
lean_dec(v_unused_849_);
v___x_791_ = v___y_787_;
v_isShared_792_ = v_isSharedCheck_848_;
goto v_resetjp_790_;
}
else
{
lean_inc(v_fst_789_);
lean_dec(v___y_787_);
v___x_791_ = lean_box(0);
v_isShared_792_ = v_isSharedCheck_848_;
goto v_resetjp_790_;
}
v_resetjp_790_:
{
if (!lean_is_scalar(v_fst_789_))
{
lean_object* v_val_846_; uint8_t v_tag_847_; 
lean_del_object(v___x_791_);
lean_dec_ref(v_simprocs_780_);
v_val_846_ = lean_ctor_get(v_fst_789_, 0);
lean_inc(v_val_846_);
lean_dec_ref_known(v_fst_789_, 1);
v_tag_847_ = 0;
struct lean_results_1 _res = {v_val_846_, v_tag_847_};
return _res;
}
else
{
lean_object* v___x_793_; lean_object* v_mvarId_794_; lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v_ctx_797_; lean_object* v_usedTheorems_798_; lean_object* v_diag_799_; uint8_t v___x_800_; lean_object* v___x_802_; 
v___x_793_ = lean_st_ref_get(v_a_747_);
v_mvarId_794_ = lean_ctor_get(v___x_793_, 0);
lean_inc(v_mvarId_794_);
lean_dec(v___x_793_);
v___x_795_ = lean_st_ref_get(v_a_747_);
v___x_796_ = lean_st_ref_get(v_a_747_);
v_ctx_797_ = lean_ctor_get(v___x_795_, 2);
lean_inc_ref(v_ctx_797_);
lean_dec(v___x_795_);
v_usedTheorems_798_ = lean_ctor_get(v___x_796_, 4);
lean_inc_ref(v_usedTheorems_798_);
v_diag_799_ = lean_ctor_get(v___x_796_, 5);
lean_inc_ref(v_diag_799_);
lean_dec(v___x_796_);
v___x_800_ = 1;
if (v_isShared_792_ == 0)
{
lean_ctor_set(v___x_791_, 1, v_diag_799_);
lean_ctor_set(v___x_791_, 0, v_usedTheorems_798_);
v___x_802_ = v___x_791_;
goto v_reusejp_801_;
}
else
{
lean_object* v_reuseFailAlloc_845_; 
v_reuseFailAlloc_845_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_845_, 0, v_usedTheorems_798_);
lean_ctor_set(v_reuseFailAlloc_845_, 1, v_diag_799_);
v___x_802_ = v_reuseFailAlloc_845_;
goto v_reusejp_801_;
}
v_reusejp_801_:
{
lean_object* v___y_803_; uint8_t v___y_804_; 
lean_inc(v_mvarId_794_);
{
struct lean_results_1 _res = l_Lean_Meta_simpTarget(v_mvarId_794_, v_ctx_797_, v_simprocs_780_, v___x_785_, v___x_800_, v___x_802_, v___x_763_, v_a_748_, v_a_749_, v_a_750_, v_a_751_);
v___y_803_ = _res.v0;
v___y_804_ = _res.v1;
}
if (v___y_804_ == 0)
{
lean_object* v_fst_805_; lean_object* v_snd_806_; lean_object* v___x_807_; uint8_t v_modified_808_; lean_object* v_mvarId_809_; lean_object* v_entries_810_; lean_object* v_ctx_811_; lean_object* v_simprocs_812_; lean_object* v___x_814_; uint8_t v_isShared_815_; uint8_t v_isSharedCheck_841_; 
v_fst_805_ = lean_ctor_get(v___y_803_, 0);
lean_inc(v_fst_805_);
v_snd_806_ = lean_ctor_get(v___y_803_, 1);
lean_inc(v_snd_806_);
lean_dec(v___y_803_);
v___x_807_ = lean_st_ref_take(v_a_747_);
v_modified_808_ = lean_ctor_get_uint8(v___x_807_, sizeof(void*)*6);
v_mvarId_809_ = lean_ctor_get(v___x_807_, 0);
v_entries_810_ = lean_ctor_get(v___x_807_, 1);
v_ctx_811_ = lean_ctor_get(v___x_807_, 2);
v_simprocs_812_ = lean_ctor_get(v___x_807_, 3);
v_isSharedCheck_841_ = !lean_is_exclusive(v___x_807_);
if (v_isSharedCheck_841_ == 0)
{
lean_object* v_unused_842_; lean_object* v_unused_843_; 
v_unused_842_ = lean_ctor_get(v___x_807_, 5);
lean_dec(v_unused_842_);
v_unused_843_ = lean_ctor_get(v___x_807_, 4);
lean_dec(v_unused_843_);
v___x_814_ = v___x_807_;
v_isShared_815_ = v_isSharedCheck_841_;
goto v_resetjp_813_;
}
else
{
lean_inc(v_simprocs_812_);
lean_inc(v_ctx_811_);
lean_inc(v_entries_810_);
lean_inc(v_mvarId_809_);
lean_dec(v___x_807_);
v___x_814_ = lean_box(0);
v_isShared_815_ = v_isSharedCheck_841_;
goto v_resetjp_813_;
}
v_resetjp_813_:
{
lean_object* v_usedTheorems_816_; lean_object* v_diag_817_; lean_object* v___x_819_; 
v_usedTheorems_816_ = lean_ctor_get(v_snd_806_, 0);
lean_inc_ref(v_usedTheorems_816_);
v_diag_817_ = lean_ctor_get(v_snd_806_, 1);
lean_inc_ref(v_diag_817_);
lean_dec(v_snd_806_);
if (v_isShared_815_ == 0)
{
lean_ctor_set(v___x_814_, 5, v_diag_817_);
lean_ctor_set(v___x_814_, 4, v_usedTheorems_816_);
v___x_819_ = v___x_814_;
goto v_reusejp_818_;
}
else
{
lean_object* v_reuseFailAlloc_840_; 
v_reuseFailAlloc_840_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_840_, 0, v_mvarId_809_);
lean_ctor_set(v_reuseFailAlloc_840_, 1, v_entries_810_);
lean_ctor_set(v_reuseFailAlloc_840_, 2, v_ctx_811_);
lean_ctor_set(v_reuseFailAlloc_840_, 3, v_simprocs_812_);
lean_ctor_set(v_reuseFailAlloc_840_, 4, v_usedTheorems_816_);
lean_ctor_set(v_reuseFailAlloc_840_, 5, v_diag_817_);
lean_ctor_set_uint8(v_reuseFailAlloc_840_, sizeof(void*)*6, v_modified_808_);
v___x_819_ = v_reuseFailAlloc_840_;
goto v_reusejp_818_;
}
v_reusejp_818_:
{
lean_object* v___x_820_; 
v___x_820_ = lean_st_ref_put(v_a_747_, v___x_819_);
if (!lean_is_scalar(v_fst_805_))
{
lean_object* v_val_823_; uint8_t v___x_824_; 
v_val_823_ = lean_ctor_get(v_fst_805_, 0);
lean_inc(v_val_823_);
lean_dec_ref_known(v_fst_805_, 1);
v___x_824_ = l_Lean_instBEqMVarId_beq(v_mvarId_794_, v_val_823_);
lean_dec(v_mvarId_794_);
if (v___x_824_ == 0)
{
lean_object* v___x_825_; lean_object* v_entries_826_; lean_object* v_ctx_827_; lean_object* v_simprocs_828_; lean_object* v_usedTheorems_829_; lean_object* v_diag_830_; lean_object* v___x_832_; uint8_t v_isShared_833_; uint8_t v_isSharedCheck_838_; 
v___x_825_ = lean_st_ref_take(v_a_747_);
v_entries_826_ = lean_ctor_get(v___x_825_, 1);
v_ctx_827_ = lean_ctor_get(v___x_825_, 2);
v_simprocs_828_ = lean_ctor_get(v___x_825_, 3);
v_usedTheorems_829_ = lean_ctor_get(v___x_825_, 4);
v_diag_830_ = lean_ctor_get(v___x_825_, 5);
v_isSharedCheck_838_ = !lean_is_exclusive(v___x_825_);
if (v_isSharedCheck_838_ == 0)
{
lean_object* v_unused_839_; 
v_unused_839_ = lean_ctor_get(v___x_825_, 0);
lean_dec(v_unused_839_);
v___x_832_ = v___x_825_;
v_isShared_833_ = v_isSharedCheck_838_;
goto v_resetjp_831_;
}
else
{
lean_inc(v_diag_830_);
lean_inc(v_usedTheorems_829_);
lean_inc(v_simprocs_828_);
lean_inc(v_ctx_827_);
lean_inc(v_entries_826_);
lean_dec(v___x_825_);
v___x_832_ = lean_box(0);
v_isShared_833_ = v_isSharedCheck_838_;
goto v_resetjp_831_;
}
v_resetjp_831_:
{
lean_object* v___x_835_; 
if (v_isShared_833_ == 0)
{
lean_ctor_set(v___x_832_, 0, v_val_823_);
v___x_835_ = v___x_832_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v_val_823_);
lean_ctor_set(v_reuseFailAlloc_837_, 1, v_entries_826_);
lean_ctor_set(v_reuseFailAlloc_837_, 2, v_ctx_827_);
lean_ctor_set(v_reuseFailAlloc_837_, 3, v_simprocs_828_);
lean_ctor_set(v_reuseFailAlloc_837_, 4, v_usedTheorems_829_);
lean_ctor_set(v_reuseFailAlloc_837_, 5, v_diag_830_);
v___x_835_ = v_reuseFailAlloc_837_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
lean_object* v___x_836_; 
lean_ctor_set_uint8(v___x_835_, sizeof(void*)*6, v___x_800_);
v___x_836_ = lean_st_ref_put(v_a_747_, v___x_835_);
v___y_765_ = v_a_747_;
v___y_766_ = v_a_748_;
v___y_767_ = v_a_749_;
v___y_768_ = v_a_750_;
v___y_769_ = v_a_751_;
goto v___jp_764_;
}
}
}
else
{
lean_dec(v_val_823_);
v___y_765_ = v_a_747_;
v___y_766_ = v_a_748_;
v___y_767_ = v_a_749_;
v___y_768_ = v_a_750_;
v___y_769_ = v_a_751_;
goto v___jp_764_;
}
}
else
{
uint8_t v_tag_821_; lean_object* v___x_822_; 
lean_dec(v_mvarId_794_);
v_tag_821_ = 0;
v___x_822_ = lean_box(v___x_800_);
struct lean_results_1 _res = {v___x_822_, v_tag_821_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_844_; 
lean_dec(v_mvarId_794_);
v_tag_844_ = 1;
struct lean_results_1 _res = {v___y_803_, v_tag_844_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_850_; 
lean_dec_ref(v_simprocs_780_);
v_tag_850_ = 1;
struct lean_results_1 _res = {v___y_787_, v_tag_850_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop___boxed(lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_){
_start:
{
lean_object* v_res_859_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop(v_a_853_, v_a_854_, v_a_855_, v_a_856_, v_a_857_);
v_res_859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_859_, 0, _res.v0);
}
lean_dec(v_a_857_);
lean_dec_ref(v_a_856_);
lean_dec(v_a_855_);
lean_dec_ref(v_a_854_);
lean_dec(v_a_853_);
return v_res_859_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2(lean_object* v_cls_860_, lean_object* v_msg_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___redArg(v_cls_860_, v_msg_861_, v___y_863_, v___y_864_, v___y_865_, v___y_866_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2___boxed(lean_object* v_cls_870_, lean_object* v_msg_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_){
_start:
{
lean_object* v_res_878_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2(v_cls_870_, v_msg_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_);
v_res_878_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_878_, 0, _res.v0);
}
lean_dec(v___y_876_);
lean_dec_ref(v___y_875_);
lean_dec(v___y_874_);
lean_dec_ref(v___y_873_);
lean_dec(v___y_872_);
return v_res_878_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3(lean_object* v_upperBound_879_, lean_object* v___x_880_, lean_object* v___x_881_, lean_object* v_inst_882_, lean_object* v_R_883_, lean_object* v_a_884_, lean_object* v_b_885_, lean_object* v_c_886_, lean_object* v___y_887_, lean_object* v___y_888_, lean_object* v___y_889_, lean_object* v___y_890_, lean_object* v___y_891_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg(v_upperBound_879_, v___x_880_, v___x_881_, v_a_884_, v_b_885_, v___y_887_, v___y_888_, v___y_889_, v___y_890_, v___y_891_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___boxed(lean_object* v_upperBound_895_, lean_object* v___x_896_, lean_object* v___x_897_, lean_object* v_inst_898_, lean_object* v_R_899_, lean_object* v_a_900_, lean_object* v_b_901_, lean_object* v_c_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_){
_start:
{
lean_object* v_res_909_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3(v_upperBound_895_, v___x_896_, v___x_897_, v_inst_898_, v_R_899_, v_a_900_, v_b_901_, v_c_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_, v___y_907_);
v_res_909_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_909_, 0, _res.v0);
}
lean_dec(v___y_907_);
lean_dec_ref(v___y_906_);
lean_dec(v___y_905_);
lean_dec_ref(v___y_904_);
lean_dec(v___y_903_);
lean_dec_ref(v___x_896_);
lean_dec(v_upperBound_895_);
return v_res_909_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_SimpAll_main_spec__0___redArg(lean_object* v_as_910_, size_t v_sz_911_, size_t v_i_912_, lean_object* v_b_913_){
_start:
{
lean_object* v_a_916_; uint8_t v___x_921_; 
v___x_921_ = lean_usize_dec_lt(v_i_912_, v_sz_911_);
if (v___x_921_ == 0)
{
uint8_t v_tag_922_; 
v_tag_922_ = 0;
struct lean_results_1 _res = {v_b_913_, v_tag_922_};
return _res;
}
else
{
lean_object* v_snd_923_; lean_object* v_fst_924_; lean_object* v___x_926_; uint8_t v_isShared_927_; uint8_t v_isSharedCheck_961_; 
v_snd_923_ = lean_ctor_get(v_b_913_, 1);
v_fst_924_ = lean_ctor_get(v_b_913_, 0);
v_isSharedCheck_961_ = !lean_is_exclusive(v_b_913_);
if (v_isSharedCheck_961_ == 0)
{
v___x_926_ = v_b_913_;
v_isShared_927_ = v_isSharedCheck_961_;
goto v_resetjp_925_;
}
else
{
lean_inc(v_snd_923_);
lean_inc(v_fst_924_);
lean_dec(v_b_913_);
v___x_926_ = lean_box(0);
v_isShared_927_ = v_isSharedCheck_961_;
goto v_resetjp_925_;
}
v_resetjp_925_:
{
lean_object* v_fst_928_; lean_object* v_snd_929_; lean_object* v___x_931_; uint8_t v_isShared_932_; uint8_t v_isSharedCheck_960_; 
v_fst_928_ = lean_ctor_get(v_snd_923_, 0);
v_snd_929_ = lean_ctor_get(v_snd_923_, 1);
v_isSharedCheck_960_ = !lean_is_exclusive(v_snd_923_);
if (v_isSharedCheck_960_ == 0)
{
v___x_931_ = v_snd_923_;
v_isShared_932_ = v_isSharedCheck_960_;
goto v_resetjp_930_;
}
else
{
lean_inc(v_snd_929_);
lean_inc(v_fst_928_);
lean_dec(v_snd_923_);
v___x_931_ = lean_box(0);
v_isShared_932_ = v_isSharedCheck_960_;
goto v_resetjp_930_;
}
v_resetjp_930_:
{
lean_object* v_a_933_; lean_object* v_fvarId_934_; lean_object* v_userName_935_; lean_object* v_origType_936_; lean_object* v_type_937_; lean_object* v_proof_938_; uint8_t v___x_952_; 
v_a_933_ = lean_array_uget_borrowed(v_as_910_, v_i_912_);
v_fvarId_934_ = lean_ctor_get(v_a_933_, 0);
v_userName_935_ = lean_ctor_get(v_a_933_, 1);
v_origType_936_ = lean_ctor_get(v_a_933_, 3);
v_type_937_ = lean_ctor_get(v_a_933_, 4);
v_proof_938_ = lean_ctor_get(v_a_933_, 5);
v___x_952_ = l_Lean_Expr_isTrue(v_type_937_);
if (v___x_952_ == 0)
{
uint8_t v___x_953_; 
v___x_953_ = lean_unbox(v_snd_929_);
if (v___x_953_ == 0)
{
uint8_t v___x_954_; 
v___x_954_ = lean_expr_eqv(v_type_937_, v_origType_936_);
if (v___x_954_ == 0)
{
lean_dec(v_snd_929_);
goto v___jp_939_;
}
else
{
lean_object* v___x_955_; lean_object* v___x_956_; 
lean_del_object(v___x_931_);
lean_del_object(v___x_926_);
v___x_955_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_955_, 0, v_fst_928_);
lean_ctor_set(v___x_955_, 1, v_snd_929_);
v___x_956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_956_, 0, v_fst_924_);
lean_ctor_set(v___x_956_, 1, v___x_955_);
v_a_916_ = v___x_956_;
goto v___jp_915_;
}
}
else
{
lean_dec(v_snd_929_);
goto v___jp_939_;
}
}
else
{
lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; 
lean_del_object(v___x_931_);
lean_del_object(v___x_926_);
lean_inc(v_fvarId_934_);
v___x_957_ = lean_array_push(v_fst_928_, v_fvarId_934_);
v___x_958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_958_, 0, v___x_957_);
lean_ctor_set(v___x_958_, 1, v_snd_929_);
v___x_959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_959_, 0, v_fst_924_);
lean_ctor_set(v___x_959_, 1, v___x_958_);
v_a_916_ = v___x_959_;
goto v___jp_915_;
}
v___jp_939_:
{
lean_object* v___x_940_; uint8_t v___x_941_; uint8_t v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_947_; 
lean_inc(v_fvarId_934_);
v___x_940_ = lean_array_push(v_fst_928_, v_fvarId_934_);
v___x_941_ = 0;
v___x_942_ = 0;
lean_inc_ref(v_proof_938_);
lean_inc_ref(v_type_937_);
lean_inc(v_userName_935_);
v___x_943_ = lean_alloc_ctor(0, 3, 2);
lean_ctor_set(v___x_943_, 0, v_userName_935_);
lean_ctor_set(v___x_943_, 1, v_type_937_);
lean_ctor_set(v___x_943_, 2, v_proof_938_);
lean_ctor_set_uint8(v___x_943_, sizeof(void*)*3, v___x_941_);
lean_ctor_set_uint8(v___x_943_, sizeof(void*)*3 + 1, v___x_942_);
v___x_944_ = lean_array_push(v_fst_924_, v___x_943_);
v___x_945_ = lean_box(v___x_921_);
if (v_isShared_932_ == 0)
{
lean_ctor_set(v___x_931_, 1, v___x_945_);
lean_ctor_set(v___x_931_, 0, v___x_940_);
v___x_947_ = v___x_931_;
goto v_reusejp_946_;
}
else
{
lean_object* v_reuseFailAlloc_951_; 
v_reuseFailAlloc_951_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_951_, 0, v___x_940_);
lean_ctor_set(v_reuseFailAlloc_951_, 1, v___x_945_);
v___x_947_ = v_reuseFailAlloc_951_;
goto v_reusejp_946_;
}
v_reusejp_946_:
{
lean_object* v___x_949_; 
if (v_isShared_927_ == 0)
{
lean_ctor_set(v___x_926_, 1, v___x_947_);
lean_ctor_set(v___x_926_, 0, v___x_944_);
v___x_949_ = v___x_926_;
goto v_reusejp_948_;
}
else
{
lean_object* v_reuseFailAlloc_950_; 
v_reuseFailAlloc_950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_950_, 0, v___x_944_);
lean_ctor_set(v_reuseFailAlloc_950_, 1, v___x_947_);
v___x_949_ = v_reuseFailAlloc_950_;
goto v_reusejp_948_;
}
v_reusejp_948_:
{
v_a_916_ = v___x_949_;
goto v___jp_915_;
}
}
}
}
}
}
v___jp_915_:
{
size_t v___x_917_; size_t v___x_918_; 
v___x_917_ = ((size_t)1ULL);
v___x_918_ = lean_usize_add(v_i_912_, v___x_917_);
v_i_912_ = v___x_918_;
v_b_913_ = v_a_916_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_SimpAll_main_spec__0___redArg___boxed(lean_object* v_as_962_, lean_object* v_sz_963_, lean_object* v_i_964_, lean_object* v_b_965_, lean_object* v___y_966_){
_start:
{
size_t v_sz_boxed_967_; size_t v_i_boxed_968_; lean_object* v_res_969_; 
v_sz_boxed_967_ = lean_unbox_usize(v_sz_963_);
lean_dec(v_sz_963_);
v_i_boxed_968_ = lean_unbox_usize(v_i_964_);
lean_dec(v_i_964_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_SimpAll_main_spec__0___redArg(v_as_962_, v_sz_boxed_967_, v_i_boxed_968_, v_b_965_);
v_res_969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_969_, 0, _res.v0);
}
lean_dec_ref(v_as_962_);
return v_res_969_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SimpAll_main(lean_object* v_a_972_, lean_object* v_a_973_, lean_object* v_a_974_, lean_object* v_a_975_, lean_object* v_a_976_){
_start:
{
lean_object* v___y_978_; uint8_t v___y_979_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_initEntries(v_a_972_, v_a_973_, v_a_974_, v_a_975_, v_a_976_);
v___y_978_ = _res.v0;
v___y_979_ = _res.v1;
}
if (v___y_979_ == 0)
{
lean_object* v___y_980_; uint8_t v___y_981_; 
lean_dec(v___y_978_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop(v_a_972_, v_a_973_, v_a_974_, v_a_975_, v_a_976_);
v___y_980_ = _res.v0;
v___y_981_ = _res.v1;
}
if (v___y_981_ == 0)
{
uint8_t v___x_982_; 
v___x_982_ = lean_unbox(v___y_980_);
if (v___x_982_ == 0)
{
lean_object* v___x_983_; lean_object* v_mvarId_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v_entries_987_; lean_object* v___x_988_; lean_object* v___x_989_; size_t v_sz_990_; size_t v___x_991_; lean_object* v___y_992_; uint8_t v___y_993_; 
v___x_983_ = lean_st_ref_get(v_a_972_);
v_mvarId_984_ = lean_ctor_get(v___x_983_, 0);
lean_inc(v_mvarId_984_);
lean_dec(v___x_983_);
v___x_985_ = ((lean_object*)(l_Lean_Meta_SimpAll_main___closed__0));
v___x_986_ = lean_st_ref_get(v_a_972_);
v_entries_987_ = lean_ctor_get(v___x_986_, 1);
lean_inc_ref(v_entries_987_);
lean_dec(v___x_986_);
v___x_988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_988_, 0, v___x_985_);
lean_ctor_set(v___x_988_, 1, v___y_980_);
v___x_989_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_989_, 0, v___x_985_);
lean_ctor_set(v___x_989_, 1, v___x_988_);
v_sz_990_ = lean_array_size(v_entries_987_);
v___x_991_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_SimpAll_main_spec__0___redArg(v_entries_987_, v_sz_990_, v___x_991_, v___x_989_);
v___y_992_ = _res.v0;
v___y_993_ = _res.v1;
}
lean_dec_ref(v_entries_987_);
if (v___y_993_ == 0)
{
lean_object* v_snd_994_; lean_object* v_fst_995_; lean_object* v_fst_996_; lean_object* v___y_997_; uint8_t v___y_998_; 
v_snd_994_ = lean_ctor_get(v___y_992_, 1);
lean_inc(v_snd_994_);
v_fst_995_ = lean_ctor_get(v___y_992_, 0);
lean_inc(v_fst_995_);
lean_dec(v___y_992_);
v_fst_996_ = lean_ctor_get(v_snd_994_, 0);
lean_inc(v_fst_996_);
lean_dec(v_snd_994_);
{
struct lean_results_1 _res = l_Lean_MVarId_assertHypotheses(v_mvarId_984_, v_fst_995_, v_a_973_, v_a_974_, v_a_975_, v_a_976_);
v___y_997_ = _res.v0;
v___y_998_ = _res.v1;
}
if (v___y_998_ == 0)
{
lean_object* v_snd_999_; lean_object* v___y_1000_; uint8_t v___y_1001_; 
v_snd_999_ = lean_ctor_get(v___y_997_, 1);
lean_inc(v_snd_999_);
lean_dec(v___y_997_);
{
struct lean_results_1 _res = l_Lean_MVarId_tryClearMany(v_snd_999_, v_fst_996_, v_a_973_, v_a_974_, v_a_975_, v_a_976_);
v___y_1000_ = _res.v0;
v___y_1001_ = _res.v1;
}
lean_dec(v_fst_996_);
if (v___y_1001_ == 0)
{
lean_object* v___x_1002_; uint8_t v_tag_1003_; 
v___x_1002_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1002_, 0, v___y_1000_);
v_tag_1003_ = 0;
struct lean_results_1 _res = {v___x_1002_, v_tag_1003_};
return _res;
}
else
{
uint8_t v_tag_1004_; 
v_tag_1004_ = 1;
struct lean_results_1 _res = {v___y_1000_, v_tag_1004_};
return _res;
}
}
else
{
uint8_t v_tag_1005_; 
lean_dec(v_fst_996_);
v_tag_1005_ = 1;
struct lean_results_1 _res = {v___y_997_, v_tag_1005_};
return _res;
}
}
else
{
uint8_t v_tag_1006_; 
lean_dec(v_mvarId_984_);
v_tag_1006_ = 1;
struct lean_results_1 _res = {v___y_992_, v_tag_1006_};
return _res;
}
}
else
{
lean_object* v___x_1007_; uint8_t v_tag_1008_; 
lean_dec(v___y_980_);
v___x_1007_ = lean_box(0);
v_tag_1008_ = 0;
struct lean_results_1 _res = {v___x_1007_, v_tag_1008_};
return _res;
}
}
else
{
uint8_t v_tag_1009_; 
v_tag_1009_ = 1;
struct lean_results_1 _res = {v___y_980_, v_tag_1009_};
return _res;
}
}
else
{
uint8_t v_tag_1010_; 
v_tag_1010_ = 1;
struct lean_results_1 _res = {v___y_978_, v_tag_1010_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SimpAll_main___boxed(lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_){
_start:
{
lean_object* v_res_1017_; 
{
struct lean_results_1 _res = l_Lean_Meta_SimpAll_main(v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_);
v_res_1017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1017_, 0, _res.v0);
}
lean_dec(v_a_1015_);
lean_dec_ref(v_a_1014_);
lean_dec(v_a_1013_);
lean_dec_ref(v_a_1012_);
lean_dec(v_a_1011_);
return v_res_1017_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_SimpAll_main_spec__0(lean_object* v_as_1018_, size_t v_sz_1019_, size_t v_i_1020_, lean_object* v_b_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_SimpAll_main_spec__0___redArg(v_as_1018_, v_sz_1019_, v_i_1020_, v_b_1021_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_SimpAll_main_spec__0___boxed(lean_object* v_as_1030_, lean_object* v_sz_1031_, lean_object* v_i_1032_, lean_object* v_b_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_){
_start:
{
size_t v_sz_boxed_1040_; size_t v_i_boxed_1041_; lean_object* v_res_1042_; 
v_sz_boxed_1040_ = lean_unbox_usize(v_sz_1031_);
lean_dec(v_sz_1031_);
v_i_boxed_1041_ = lean_unbox_usize(v_i_1032_);
lean_dec(v_i_1032_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_SimpAll_main_spec__0(v_as_1030_, v_sz_boxed_1040_, v_i_boxed_1041_, v_b_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_);
v_res_1042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1042_, 0, _res.v0);
}
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
lean_dec(v___y_1036_);
lean_dec_ref(v___y_1035_);
lean_dec(v___y_1034_);
lean_dec_ref(v_as_1030_);
return v_res_1042_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_simpAll_spec__1___redArg(lean_object* v_mvarId_1043_, lean_object* v_x_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_){
_start:
{
lean_object* v___y_1050_; uint8_t v___y_1051_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1043_, v_x_1044_, v___y_1045_, v___y_1046_, v___y_1047_, v___y_1048_);
v___y_1050_ = _res.v0;
v___y_1051_ = _res.v1;
}
if (v___y_1051_ == 0)
{
uint8_t v_tag_1052_; 
v_tag_1052_ = 0;
struct lean_results_1 _res = {v___y_1050_, v_tag_1052_};
return _res;
}
else
{
uint8_t v_tag_1053_; 
v_tag_1053_ = 1;
struct lean_results_1 _res = {v___y_1050_, v_tag_1053_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_simpAll_spec__1___redArg___boxed(lean_object* v_mvarId_1054_, lean_object* v_x_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_){
_start:
{
lean_object* v_res_1061_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_simpAll_spec__1___redArg(v_mvarId_1054_, v_x_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_);
v_res_1061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1061_, 0, _res.v0);
}
lean_dec(v___y_1059_);
lean_dec_ref(v___y_1058_);
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
return v_res_1061_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_simpAll_spec__1(lean_object* v_00_u03b1_1062_, lean_object* v_mvarId_1063_, lean_object* v_x_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_simpAll_spec__1___redArg(v_mvarId_1063_, v_x_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_simpAll_spec__1___boxed(lean_object* v_00_u03b1_1072_, lean_object* v_mvarId_1073_, lean_object* v_x_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_){
_start:
{
lean_object* v_res_1080_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_simpAll_spec__1(v_00_u03b1_1072_, v_mvarId_1073_, v_x_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_);
v_res_1080_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1080_, 0, _res.v0);
}
lean_dec(v___y_1078_);
lean_dec_ref(v___y_1077_);
lean_dec(v___y_1076_);
lean_dec_ref(v___y_1075_);
return v_res_1080_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_simpAll_spec__0___redArg(lean_object* v_msg_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_){
_start:
{
lean_object* v_ref_1087_; lean_object* v___y_1088_; uint8_t v___y_1089_; lean_object* v___x_1090_; uint8_t v_tag_1091_; 
v_ref_1087_ = lean_ctor_get(v___y_1084_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__2_spec__2(v_msg_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_);
v___y_1088_ = _res.v0;
v___y_1089_ = _res.v1;
}
lean_inc(v_ref_1087_);
v___x_1090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1090_, 0, v_ref_1087_);
lean_ctor_set(v___x_1090_, 1, v___y_1088_);
v_tag_1091_ = 1;
struct lean_results_1 _res = {v___x_1090_, v_tag_1091_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_simpAll_spec__0___redArg___boxed(lean_object* v_msg_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_){
_start:
{
lean_object* v_res_1098_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_simpAll_spec__0___redArg(v_msg_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_);
v_res_1098_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1098_, 0, _res.v0);
}
lean_dec(v___y_1096_);
lean_dec_ref(v___y_1095_);
lean_dec(v___y_1094_);
lean_dec_ref(v___y_1093_);
return v_res_1098_;
}
}
static lean_object* _init_l_Lean_Meta_simpAll___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1100_; lean_object* v___x_1101_; 
v___x_1100_ = ((lean_object*)(l_Lean_Meta_simpAll___lam__0___closed__0));
v___x_1101_ = l_Lean_stringToMessageData(v___x_1100_);
return v___x_1101_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_simpAll___lam__0(lean_object* v___x_1102_, lean_object* v_ctx_1103_, lean_object* v_mvarId_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
lean_object* v___x_1110_; lean_object* v___y_1111_; uint8_t v___y_1112_; 
v___x_1110_ = lean_st_mk_ref(v___x_1102_);
{
struct lean_results_1 _res = l_Lean_Meta_SimpAll_main(v___x_1110_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_);
v___y_1111_ = _res.v0;
v___y_1112_ = _res.v1;
}
if (v___y_1112_ == 0)
{
lean_object* v___x_1113_; 
v___x_1113_ = lean_st_ref_get(v___x_1110_);
lean_dec(v___x_1110_);
if (lean_obj_tag(v___y_1111_) == 1)
{
lean_object* v_config_1120_; uint8_t v_failIfUnchanged_1121_; 
v_config_1120_ = lean_ctor_get(v_ctx_1103_, 0);
v_failIfUnchanged_1121_ = lean_ctor_get_uint8(v_config_1120_, sizeof(void*)*3 + 13);
if (v_failIfUnchanged_1121_ == 0)
{
goto v___jp_1114_;
}
else
{
lean_object* v_val_1122_; uint8_t v___x_1123_; 
v_val_1122_ = lean_ctor_get(v___y_1111_, 0);
v___x_1123_ = l_Lean_instBEqMVarId_beq(v_mvarId_1104_, v_val_1122_);
if (v___x_1123_ == 0)
{
goto v___jp_1114_;
}
else
{
lean_object* v___x_1124_; lean_object* v___y_1125_; uint8_t v___y_1126_; uint8_t v_tag_1127_; 
lean_dec_ref_known(v___y_1111_, 1);
lean_dec(v___x_1113_);
v___x_1124_ = lean_obj_once(&l_Lean_Meta_simpAll___lam__0___closed__1, &l_Lean_Meta_simpAll___lam__0___closed__1_once, _init_l_Lean_Meta_simpAll___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_simpAll_spec__0___redArg(v___x_1124_, v___y_1105_, v___y_1106_, v___y_1107_, v___y_1108_);
v___y_1125_ = _res.v0;
v___y_1126_ = _res.v1;
}
v_tag_1127_ = 1;
struct lean_results_1 _res = {v___y_1125_, v_tag_1127_};
return _res;
}
}
}
else
{
goto v___jp_1114_;
}
v___jp_1114_:
{
lean_object* v_usedTheorems_1115_; lean_object* v_diag_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; uint8_t v_tag_1119_; 
v_usedTheorems_1115_ = lean_ctor_get(v___x_1113_, 4);
lean_inc_ref(v_usedTheorems_1115_);
v_diag_1116_ = lean_ctor_get(v___x_1113_, 5);
lean_inc_ref(v_diag_1116_);
lean_dec(v___x_1113_);
v___x_1117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1117_, 0, v_usedTheorems_1115_);
lean_ctor_set(v___x_1117_, 1, v_diag_1116_);
v___x_1118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1118_, 0, v___y_1111_);
lean_ctor_set(v___x_1118_, 1, v___x_1117_);
v_tag_1119_ = 0;
struct lean_results_1 _res = {v___x_1118_, v_tag_1119_};
return _res;
}
}
else
{
uint8_t v_tag_1128_; 
lean_dec(v___x_1110_);
v_tag_1128_ = 1;
struct lean_results_1 _res = {v___y_1111_, v_tag_1128_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpAll___lam__0___boxed(lean_object* v___x_1129_, lean_object* v_ctx_1130_, lean_object* v_mvarId_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_){
_start:
{
lean_object* v_res_1137_; 
{
struct lean_results_1 _res = l_Lean_Meta_simpAll___lam__0(v___x_1129_, v_ctx_1130_, v_mvarId_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_);
v_res_1137_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1137_, 0, _res.v0);
}
lean_dec(v___y_1135_);
lean_dec_ref(v___y_1134_);
lean_dec(v___y_1133_);
lean_dec_ref(v___y_1132_);
lean_dec(v_mvarId_1131_);
lean_dec_ref(v_ctx_1130_);
return v_res_1137_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_simpAll(lean_object* v_mvarId_1140_, lean_object* v_ctx_1141_, lean_object* v_simprocs_1142_, lean_object* v_stats_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_){
_start:
{
lean_object* v_usedTheorems_1149_; lean_object* v_diag_1150_; uint8_t v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___f_1154_; 
v_usedTheorems_1149_ = lean_ctor_get(v_stats_1143_, 0);
v_diag_1150_ = lean_ctor_get(v_stats_1143_, 1);
v___x_1151_ = 0;
v___x_1152_ = ((lean_object*)(l_Lean_Meta_simpAll___closed__0));
lean_inc_ref(v_diag_1150_);
lean_inc_ref(v_usedTheorems_1149_);
lean_inc_ref(v_ctx_1141_);
lean_inc_n(v_mvarId_1140_, 2);
v___x_1153_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_1153_, 0, v_mvarId_1140_);
lean_ctor_set(v___x_1153_, 1, v___x_1152_);
lean_ctor_set(v___x_1153_, 2, v_ctx_1141_);
lean_ctor_set(v___x_1153_, 3, v_simprocs_1142_);
lean_ctor_set(v___x_1153_, 4, v_usedTheorems_1149_);
lean_ctor_set(v___x_1153_, 5, v_diag_1150_);
lean_ctor_set_uint8(v___x_1153_, sizeof(void*)*6, v___x_1151_);
v___f_1154_ = lean_alloc_closure((void*)(l_Lean_Meta_simpAll___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1154_, 0, v___x_1153_);
lean_closure_set(v___f_1154_, 1, v_ctx_1141_);
lean_closure_set(v___f_1154_, 2, v_mvarId_1140_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_simpAll_spec__1___redArg(v_mvarId_1140_, v___f_1154_, v_a_1144_, v_a_1145_, v_a_1146_, v_a_1147_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_simpAll___boxed(lean_object* v_mvarId_1157_, lean_object* v_ctx_1158_, lean_object* v_simprocs_1159_, lean_object* v_stats_1160_, lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_){
_start:
{
lean_object* v_res_1166_; 
{
struct lean_results_1 _res = l_Lean_Meta_simpAll(v_mvarId_1157_, v_ctx_1158_, v_simprocs_1159_, v_stats_1160_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_);
v_res_1166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1166_, 0, _res.v0);
}
lean_dec(v_a_1164_);
lean_dec_ref(v_a_1163_);
lean_dec(v_a_1162_);
lean_dec_ref(v_a_1161_);
lean_dec_ref(v_stats_1160_);
return v_res_1166_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_simpAll_spec__0(lean_object* v_00_u03b1_1167_, lean_object* v_msg_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_simpAll_spec__0___redArg(v_msg_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_simpAll_spec__0___boxed(lean_object* v_00_u03b1_1176_, lean_object* v_msg_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_){
_start:
{
lean_object* v_res_1183_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_simpAll_spec__0(v_00_u03b1_1176_, v_msg_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_);
v_res_1183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1183_, 0, _res.v0);
}
lean_dec(v___y_1181_);
lean_dec_ref(v___y_1180_);
lean_dec(v___y_1179_);
lean_dec_ref(v___y_1178_);
return v_res_1183_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1253_; uint8_t v___x_1254_; lean_object* v___x_1255_; 
v___x_1253_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_SimpAll_loop_spec__3___redArg___closed__5));
v___x_1254_ = 0;
v___x_1255_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn___closed__27_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_1253_, v___x_1254_, v___x_1255_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2____boxed(lean_object* v_a_1258_){
_start:
{
lean_object* v_res_1259_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2_();
v_res_1259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1259_, 0, _res.v0);
}
return v_res_1259_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_SimpAll(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_SimpAll_instInhabitedEntry_default = _init_l_Lean_Meta_SimpAll_instInhabitedEntry_default();
lean_mark_persistent(l_Lean_Meta_SimpAll_instInhabitedEntry_default);
l_Lean_Meta_SimpAll_instInhabitedEntry = _init_l_Lean_Meta_SimpAll_instInhabitedEntry();
lean_mark_persistent(l_Lean_Meta_SimpAll_instInhabitedEntry);
res = l___private_Lean_Meta_Tactic_Simp_SimpAll_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Simp_SimpAll_816399212____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Simp_SimpAll(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Simp_Main(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Simp_SimpAll(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Simp_Main(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_SimpAll(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Simp_SimpAll(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Simp_SimpAll(builtin);
}
#ifdef __cplusplus
}
#endif
