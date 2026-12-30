// Lean compiler output
// Module: Lean.Meta.Tactic.SolveByElim
// Imports: public import Init.Data.Sum public import Lean.LabelAttribute public import Lean.Meta.Tactic.Backtrack public import Lean.Meta.Tactic.Constructor public import Lean.Meta.Tactic.Repeat public import Lean.Meta.Tactic.Symm public import Lean.Elab.Term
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
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Term_TermElabM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_Expr_mvar___override(lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Term_LocalNameIndex_empty;
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_inferInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_MVarId_apply(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_mono_nanos_now();
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
extern lean_object* l_Lean_trace_profiler;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_append___redArg(lean_object*, lean_object*);
double lean_float_sub(double, double);
uint8_t lean_float_decLt(double, double);
extern lean_object* l_Lean_trace_profiler_useHeartbeats;
extern lean_object* l_Lean_trace_profiler_threshold;
lean_object* lean_io_get_num_heartbeats();
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Iterator_ofList___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Iterator_head___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
size_t lean_usize_of_nat(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_Backtrack_backtrack(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_synthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 l_Lean_Meta_intro1Core(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Expr_applySymm(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_constructor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_exfalso(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_elabTerm(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Expr_occurs(lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_mkConstWithFreshMVarLevels(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_Syntax_getId(lean_object*);
struct lean_results_1 l_Lean_labelled(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__0_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__0_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__0_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__1_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__1_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__1_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__2_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "solveByElim"};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__2_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__2_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__3_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__0_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__3_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__3_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__1_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__3_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__3_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__2_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(211, 179, 43, 63, 49, 24, 32, 221)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__3_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__3_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__4_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__4_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__4_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__5_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__4_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__5_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__5_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__6_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__6_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__6_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__7_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__5_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__6_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__7_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__7_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__8_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__7_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__0_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__8_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__8_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__9_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__8_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__1_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(195, 68, 87, 56, 63, 220, 109, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__9_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__9_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__10_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "SolveByElim"};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__10_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__10_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__11_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__9_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__10_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(160, 124, 130, 51, 187, 220, 69, 235)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__11_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__11_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__12_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__11_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(217, 20, 184, 114, 46, 152, 175, 216)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__12_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__12_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__13_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__12_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__6_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(188, 70, 43, 38, 54, 221, 118, 88)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__13_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__13_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__14_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__13_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__0_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(192, 139, 182, 61, 70, 53, 35, 134)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__14_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__14_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__15_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__14_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__10_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(95, 96, 167, 3, 193, 174, 170, 84)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__15_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__15_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__16_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__16_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__16_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__17_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__15_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__16_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(126, 99, 190, 156, 65, 10, 108, 224)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__17_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__17_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__18_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__18_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__18_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__19_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__17_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__18_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(159, 198, 193, 11, 27, 150, 253, 151)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__19_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__19_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__20_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__19_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__6_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(82, 168, 148, 157, 214, 227, 227, 54)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__20_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__20_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__21_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__20_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__0_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(198, 34, 196, 227, 75, 22, 166, 56)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__21_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__21_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__22_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__21_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__1_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(91, 42, 156, 241, 147, 248, 49, 222)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__22_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__22_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__23_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__22_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__10_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(24, 159, 244, 240, 243, 215, 3, 224)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__23_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__23_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__24_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__23_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)(((size_t)(1979843508) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(137, 117, 78, 143, 26, 177, 227, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__24_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__24_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__25_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__25_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__25_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__26_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__24_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__25_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(26, 86, 236, 87, 154, 213, 60, 227)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__26_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__26_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__27_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__27_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__27_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__28_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__26_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__27_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(102, 78, 242, 178, 10, 32, 62, 13)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__28_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__28_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__29_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__28_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(167, 116, 242, 130, 86, 112, 31, 67)}};
static const lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__29_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__29_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2____boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_SolveByElim_applyTactics_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_SolveByElim_applyTactics_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_Meta_SolveByElim_applyTactics_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_Meta_SolveByElim_applyTactics_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_Meta_SolveByElim_applyTactics_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_Meta_SolveByElim_applyTactics_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "trying to apply: "};
static const lean_object* l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__3(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2_spec__4(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__4(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__4___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "<exception thrown while producing trace node message>"};
static const lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2___closed__0 = (const lean_object*)&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__4(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__5(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__1___closed__0_value;
static const lean_ctor_object l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__1___closed__1 = (const lean_object*)&l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__2___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyTactics___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyTactics___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyTactics(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyTactics___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyFirst(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyFirst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_instCoeBacktrackConfig___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_instCoeBacktrackConfig___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_SolveByElim_SolveByElimConfig_instCoeBacktrackConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_SolveByElim_SolveByElimConfig_instCoeBacktrackConfig___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_instCoeBacktrackConfig___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_SolveByElimConfig_instCoeBacktrackConfig___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_instCoeBacktrackConfig = (const lean_object*)&l_Lean_Meta_SolveByElim_SolveByElimConfig_instCoeBacktrackConfig___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_accept___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_accept___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_accept(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_mainGoalProc___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_mainGoalProc___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_mainGoalProc(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_intros___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_intros___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_SolveByElim_SolveByElimConfig_intros___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_SolveByElim_SolveByElimConfig_intros___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_intros___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_SolveByElimConfig_intros___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_intros(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__3___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__3(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_withDischarge___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_withDischarge___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_withDischarge(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_introsAfter___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_introsAfter___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_SolveByElim_SolveByElimConfig_introsAfter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_SolveByElim_SolveByElimConfig_introsAfter___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_introsAfter___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_SolveByElimConfig_introsAfter___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_introsAfter(lean_object*);
static const lean_ctor_object l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(2, 1, 0, 1, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter(lean_object*);
static const lean_ctor_object l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "failed"};
static const lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testSolutions_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testSolutions_spec__0___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_testSolutions___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_testSolutions___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_testSolutions(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_processOptions(lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_SolveByElim_elabContextLemmas_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_SolveByElim_elabContextLemmas_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_elabContextLemmas___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_elabContextLemmas___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_SolveByElim_elabContextLemmas___lam__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_elabContextLemmas___lam__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_elabContextLemmas___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_elabContextLemmas___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_SolveByElim_elabContextLemmas___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_SolveByElim_elabContextLemmas___lam__1___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_SolveByElim_elabContextLemmas___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_elabContextLemmas___closed__0_value;
static const lean_array_object l_Lean_Meta_SolveByElim_elabContextLemmas___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_SolveByElim_elabContextLemmas___closed__1 = (const lean_object*)&l_Lean_Meta_SolveByElim_elabContextLemmas___closed__1_value;
static const lean_ctor_object l_Lean_Meta_SolveByElim_elabContextLemmas___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*8 + 16, .m_other = 8, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_SolveByElim_elabContextLemmas___closed__0_value),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_SolveByElim_elabContextLemmas___closed__1_value),LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 1, 0, 0, 0, 0),LEAN_SCALAR_PTR_LITERAL(1, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Meta_SolveByElim_elabContextLemmas___closed__2 = (const lean_object*)&l_Lean_Meta_SolveByElim_elabContextLemmas___closed__2_value;
static lean_once_cell_t l_Lean_Meta_SolveByElim_elabContextLemmas___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SolveByElim_elabContextLemmas___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_elabContextLemmas(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_elabContextLemmas___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyLemmas(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyLemmas___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyFirstLemma(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyFirstLemma___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0___closed__0 = (const lean_object*)&l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "`repeat1'` made no progress"};
static const lean_object* l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0___closed__0 = (const lean_object*)&l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_SolveByElim_solveByElim___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 32, .m_data = "⏮️ starting over using `exfalso`"};
static const lean_object* l_Lean_Meta_SolveByElim_solveByElim___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_solveByElim___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_SolveByElim_solveByElim___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SolveByElim_solveByElim___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_solveByElim___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_solveByElim___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_SolveByElim_solveByElim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_SolveByElim_solveByElim___lam__0___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_SolveByElim_solveByElim___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_solveByElim___closed__0_value;
static lean_once_cell_t l_Lean_Meta_SolveByElim_solveByElim___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SolveByElim_solveByElim___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_solveByElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_solveByElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_filterMapM_loop___at___00Lean_Meta_SolveByElim_saturateSymm_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterMapM_loop___at___00Lean_Meta_SolveByElim_saturateSymm_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_saturateSymm(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_saturateSymm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2_spec__5___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0___closed__0 = (const lean_object*)&l_Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_applyRules___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_applyRules___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_applyRules(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_applyRules___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_mkAssumptionSet_elab_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_mkAssumptionSet_elab_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_mkAssumptionSet___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_elem___at___00List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_mkAssumptionSet___lam__1(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__3___redArg(size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__5(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapTR_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__4___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__4___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__2(lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 80, .m_capacity = 80, .m_length = 79, .m_data = "It doesn't make sense to remove local hypotheses when using `only` without `*`."};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__0 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__0_value;
static lean_once_cell_t l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__1;
static const lean_string_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rfl"};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__2 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__2_value;
static lean_once_cell_t l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__3;
static const lean_ctor_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__2_value),LEAN_SCALAR_PTR_LITERAL(77, 42, 253, 71, 61, 132, 173, 240)}};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__4 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__4_value;
static const lean_ctor_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__4_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__5 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__5_value;
static const lean_ctor_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__5_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__6 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__6_value;
static const lean_string_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "trivial"};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__7 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__7_value;
static lean_once_cell_t l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__8;
static const lean_ctor_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__7_value),LEAN_SCALAR_PTR_LITERAL(16, 215, 57, 166, 49, 41, 228, 20)}};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__9 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__9_value;
static const lean_ctor_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__10 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__10_value;
static const lean_ctor_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__10_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__11 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__11_value;
static const lean_string_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrFun"};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__12 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__12_value;
static lean_once_cell_t l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__13;
static const lean_ctor_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__12_value),LEAN_SCALAR_PTR_LITERAL(63, 110, 174, 29, 249, 91, 125, 152)}};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__14 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__14_value;
static const lean_ctor_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__14_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__15 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__15_value;
static const lean_ctor_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__15_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__16 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__16_value;
static const lean_string_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "congrArg"};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__17 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__17_value;
static lean_once_cell_t l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__18;
static const lean_ctor_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__17_value),LEAN_SCALAR_PTR_LITERAL(188, 17, 22, 243, 206, 91, 171, 36)}};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__19 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__19_value;
static const lean_ctor_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__19_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__20 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__20_value;
static const lean_ctor_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__20_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__21 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__21_value;
static const lean_array_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__22 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__22_value;
static const lean_string_object l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "It doesn't make sense to use `*` without `only`."};
static const lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__23 = (const lean_object*)&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__23_value;
static lean_once_cell_t l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__24;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_mkAssumptionSet(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__3(size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_73_; uint8_t v___x_74_; lean_object* v___x_75_; 
v___x_73_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__3_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_));
v___x_74_ = 0;
v___x_75_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__29_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_73_, v___x_74_, v___x_75_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2____boxed(lean_object* v_a_78_){
_start:
{
lean_object* v_res_79_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_();
v_res_79_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_79_, 0, _res.v0);
}
return v_res_79_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_80_ = lean_unsigned_to_nat(32u);
v___x_81_ = lean_mk_empty_array_with_capacity(v___x_80_);
v___x_82_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_82_, 0, v___x_81_);
return v___x_82_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg___closed__1(void){
_start:
{
size_t v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_83_ = ((size_t)5ULL);
v___x_84_ = lean_unsigned_to_nat(0u);
v___x_85_ = lean_unsigned_to_nat(32u);
v___x_86_ = lean_mk_empty_array_with_capacity(v___x_85_);
v___x_87_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg___closed__0, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg___closed__0_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg___closed__0);
v___x_88_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_88_, 0, v___x_87_);
lean_ctor_set(v___x_88_, 1, v___x_86_);
lean_ctor_set(v___x_88_, 2, v___x_84_);
lean_ctor_set(v___x_88_, 3, v___x_84_);
lean_ctor_set_usize(v___x_88_, 4, v___x_83_);
return v___x_88_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg(lean_object* v___y_89_){
_start:
{
lean_object* v___x_91_; lean_object* v_traceState_92_; lean_object* v_traces_93_; lean_object* v___x_94_; lean_object* v_traceState_95_; lean_object* v_env_96_; lean_object* v_nextMacroScope_97_; lean_object* v_ngen_98_; lean_object* v_auxDeclNGen_99_; lean_object* v_cache_100_; lean_object* v_recordedDeps_101_; lean_object* v_messages_102_; lean_object* v_infoState_103_; lean_object* v_snapshotTasks_104_; lean_object* v___x_106_; uint8_t v_isShared_107_; uint8_t v_isSharedCheck_123_; 
v___x_91_ = lean_st_ref_get(v___y_89_);
v_traceState_92_ = lean_ctor_get(v___x_91_, 4);
lean_inc_ref(v_traceState_92_);
lean_dec(v___x_91_);
v_traces_93_ = lean_ctor_get(v_traceState_92_, 0);
lean_inc_ref(v_traces_93_);
lean_dec_ref(v_traceState_92_);
v___x_94_ = lean_st_ref_take(v___y_89_);
v_traceState_95_ = lean_ctor_get(v___x_94_, 4);
v_env_96_ = lean_ctor_get(v___x_94_, 0);
v_nextMacroScope_97_ = lean_ctor_get(v___x_94_, 1);
v_ngen_98_ = lean_ctor_get(v___x_94_, 2);
v_auxDeclNGen_99_ = lean_ctor_get(v___x_94_, 3);
v_cache_100_ = lean_ctor_get(v___x_94_, 5);
v_recordedDeps_101_ = lean_ctor_get(v___x_94_, 6);
v_messages_102_ = lean_ctor_get(v___x_94_, 7);
v_infoState_103_ = lean_ctor_get(v___x_94_, 8);
v_snapshotTasks_104_ = lean_ctor_get(v___x_94_, 9);
v_isSharedCheck_123_ = !lean_is_exclusive(v___x_94_);
if (v_isSharedCheck_123_ == 0)
{
v___x_106_ = v___x_94_;
v_isShared_107_ = v_isSharedCheck_123_;
goto v_resetjp_105_;
}
else
{
lean_inc(v_snapshotTasks_104_);
lean_inc(v_infoState_103_);
lean_inc(v_messages_102_);
lean_inc(v_recordedDeps_101_);
lean_inc(v_cache_100_);
lean_inc(v_traceState_95_);
lean_inc(v_auxDeclNGen_99_);
lean_inc(v_ngen_98_);
lean_inc(v_nextMacroScope_97_);
lean_inc(v_env_96_);
lean_dec(v___x_94_);
v___x_106_ = lean_box(0);
v_isShared_107_ = v_isSharedCheck_123_;
goto v_resetjp_105_;
}
v_resetjp_105_:
{
uint64_t v_tid_108_; lean_object* v___x_110_; uint8_t v_isShared_111_; uint8_t v_isSharedCheck_121_; 
v_tid_108_ = lean_ctor_get_uint64(v_traceState_95_, sizeof(void*)*1);
v_isSharedCheck_121_ = !lean_is_exclusive(v_traceState_95_);
if (v_isSharedCheck_121_ == 0)
{
lean_object* v_unused_122_; 
v_unused_122_ = lean_ctor_get(v_traceState_95_, 0);
lean_dec(v_unused_122_);
v___x_110_ = v_traceState_95_;
v_isShared_111_ = v_isSharedCheck_121_;
goto v_resetjp_109_;
}
else
{
lean_dec(v_traceState_95_);
v___x_110_ = lean_box(0);
v_isShared_111_ = v_isSharedCheck_121_;
goto v_resetjp_109_;
}
v_resetjp_109_:
{
lean_object* v___x_112_; lean_object* v___x_114_; 
v___x_112_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg___closed__1, &l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg___closed__1);
if (v_isShared_111_ == 0)
{
lean_ctor_set(v___x_110_, 0, v___x_112_);
v___x_114_ = v___x_110_;
goto v_reusejp_113_;
}
else
{
lean_object* v_reuseFailAlloc_120_; 
v_reuseFailAlloc_120_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_120_, 0, v___x_112_);
lean_ctor_set_uint64(v_reuseFailAlloc_120_, sizeof(void*)*1, v_tid_108_);
v___x_114_ = v_reuseFailAlloc_120_;
goto v_reusejp_113_;
}
v_reusejp_113_:
{
lean_object* v___x_116_; 
if (v_isShared_107_ == 0)
{
lean_ctor_set(v___x_106_, 4, v___x_114_);
v___x_116_ = v___x_106_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_119_; 
v_reuseFailAlloc_119_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_119_, 0, v_env_96_);
lean_ctor_set(v_reuseFailAlloc_119_, 1, v_nextMacroScope_97_);
lean_ctor_set(v_reuseFailAlloc_119_, 2, v_ngen_98_);
lean_ctor_set(v_reuseFailAlloc_119_, 3, v_auxDeclNGen_99_);
lean_ctor_set(v_reuseFailAlloc_119_, 4, v___x_114_);
lean_ctor_set(v_reuseFailAlloc_119_, 5, v_cache_100_);
lean_ctor_set(v_reuseFailAlloc_119_, 6, v_recordedDeps_101_);
lean_ctor_set(v_reuseFailAlloc_119_, 7, v_messages_102_);
lean_ctor_set(v_reuseFailAlloc_119_, 8, v_infoState_103_);
lean_ctor_set(v_reuseFailAlloc_119_, 9, v_snapshotTasks_104_);
v___x_116_ = v_reuseFailAlloc_119_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
lean_object* v___x_117_; uint8_t v_tag_118_; 
v___x_117_ = lean_st_ref_put(v___y_89_, v___x_116_);
v_tag_118_ = 0;
struct lean_results_1 _res = {v_traces_93_, v_tag_118_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg___boxed(lean_object* v___y_124_, lean_object* v___y_125_){
_start:
{
lean_object* v_res_126_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg(v___y_124_);
v_res_126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_126_, 0, _res.v0);
}
lean_dec(v___y_124_);
return v_res_126_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0(lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_){
_start:
{
return l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg(v___y_130_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___boxed(lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_){
_start:
{
lean_object* v_res_139_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0(v___y_134_, v___y_135_, v___y_136_, v___y_137_);
v_res_139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_139_, 0, _res.v0);
}
lean_dec(v___y_137_);
lean_dec_ref(v___y_136_);
lean_dec(v___y_135_);
lean_dec_ref(v___y_134_);
return v_res_139_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Meta_SolveByElim_applyTactics_spec__1(lean_object* v_opts_140_, lean_object* v_opt_141_){
_start:
{
lean_object* v_name_142_; lean_object* v_defValue_143_; lean_object* v_map_144_; lean_object* v___x_145_; 
v_name_142_ = lean_ctor_get(v_opt_141_, 0);
v_defValue_143_ = lean_ctor_get(v_opt_141_, 1);
v_map_144_ = lean_ctor_get(v_opts_140_, 0);
v___x_145_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_144_, v_name_142_);
if (!lean_is_scalar(v___x_145_))
{
lean_object* v_val_147_; 
v_val_147_ = lean_ctor_get(v___x_145_, 0);
lean_inc(v_val_147_);
lean_dec_ref_known(v___x_145_, 1);
if (lean_obj_tag(v_val_147_) == 1)
{
uint8_t v_v_148_; 
v_v_148_ = lean_ctor_get_uint8(v_val_147_, 0);
lean_dec_ref_known(v_val_147_, 0);
return v_v_148_;
}
else
{
uint8_t v___x_149_; 
lean_dec(v_val_147_);
v___x_149_ = lean_unbox(v_defValue_143_);
return v___x_149_;
}
}
else
{
uint8_t v___x_146_; 
v___x_146_ = lean_unbox(v_defValue_143_);
return v___x_146_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Meta_SolveByElim_applyTactics_spec__1___boxed(lean_object* v_opts_150_, lean_object* v_opt_151_){
_start:
{
uint8_t v_res_152_; lean_object* v_r_153_; 
v_res_152_ = l_Lean_Option_get___at___00Lean_Meta_SolveByElim_applyTactics_spec__1(v_opts_150_, v_opt_151_);
lean_dec_ref(v_opt_151_);
lean_dec_ref(v_opts_150_);
v_r_153_ = lean_box(v_res_152_);
return v_r_153_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_Meta_SolveByElim_applyTactics_spec__6___redArg(lean_object* v_x_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_){
_start:
{
lean_object* v___y_160_; uint8_t v___y_161_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_156_, v___y_158_);
v___y_160_ = _res.v0;
v___y_161_ = _res.v1;
}
if (v___y_161_ == 0)
{
lean_object* v___x_162_; 
lean_inc(v___y_158_);
lean_inc_ref(v___y_157_);
lean_inc(v___y_156_);
lean_inc_ref(v___y_155_);
v___x_162_ = lean_apply_5(v_x_154_, v___y_155_, v___y_156_, v___y_157_, v___y_158_, lean_box(0));
if (lean_ptr_tag(v___x_162_) == 0)
{
lean_object* v_a_163_; lean_object* v___x_165_; uint8_t v_isShared_166_; uint8_t v_isSharedCheck_171_; 
lean_dec(v___y_160_);
v_a_163_ = lean_ctor_get(v___x_162_, 0);
v_isSharedCheck_171_ = !lean_is_exclusive(v___x_162_);
if (v_isSharedCheck_171_ == 0)
{
v___x_165_ = v___x_162_;
v_isShared_166_ = v_isSharedCheck_171_;
goto v_resetjp_164_;
}
else
{
lean_inc(v_a_163_);
lean_dec(v___x_162_);
v___x_165_ = lean_box(0);
v_isShared_166_ = v_isSharedCheck_171_;
goto v_resetjp_164_;
}
v_resetjp_164_:
{
lean_object* v___x_168_; 
if (v_isShared_166_ == 0)
{
lean_ctor_set_tag(v___x_165_, 1);
v___x_168_ = v___x_165_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v_a_163_);
v___x_168_ = v_reuseFailAlloc_170_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
uint8_t v_tag_169_; 
v_tag_169_ = 0;
struct lean_results_1 _res = {v___x_168_, v_tag_169_};
return _res;
}
}
}
else
{
lean_object* v_a_172_; uint8_t v___x_173_; 
v_a_172_ = lean_ctor_get(v___x_162_, 0);
lean_inc(v_a_172_);
lean_dec_ref_known(v___x_162_, 1);
v___x_173_ = l_Lean_Exception_isInterrupt(v_a_172_);
if (v___x_173_ == 0)
{
uint8_t v___x_174_; 
lean_inc(v_a_172_);
v___x_174_ = l_Lean_Exception_isRuntime(v_a_172_);
if (v___x_174_ == 0)
{
lean_object* v___y_175_; uint8_t v___y_176_; 
lean_dec(v_a_172_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_160_, v___y_156_, v___y_158_);
v___y_175_ = _res.v0;
v___y_176_ = _res.v1;
}
if (v___y_176_ == 0)
{
lean_object* v___x_177_; uint8_t v_tag_178_; 
lean_dec(v___y_175_);
v___x_177_ = lean_box(0);
v_tag_178_ = 0;
struct lean_results_1 _res = {v___x_177_, v_tag_178_};
return _res;
}
else
{
uint8_t v_tag_179_; 
v_tag_179_ = 1;
struct lean_results_1 _res = {v___y_175_, v_tag_179_};
return _res;
}
}
else
{
uint8_t v_tag_180_; 
lean_dec(v___y_160_);
v_tag_180_ = 1;
struct lean_results_1 _res = {v_a_172_, v_tag_180_};
return _res;
}
}
else
{
uint8_t v_tag_181_; 
lean_dec(v___y_160_);
v_tag_181_ = 1;
struct lean_results_1 _res = {v_a_172_, v_tag_181_};
return _res;
}
}
}
else
{
uint8_t v_tag_182_; 
lean_dec_ref(v_x_154_);
v_tag_182_ = 1;
struct lean_results_1 _res = {v___y_160_, v_tag_182_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_Meta_SolveByElim_applyTactics_spec__6___redArg___boxed(lean_object* v_x_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_){
_start:
{
lean_object* v_res_189_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_Meta_SolveByElim_applyTactics_spec__6___redArg(v_x_183_, v___y_184_, v___y_185_, v___y_186_, v___y_187_);
v_res_189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_189_, 0, _res.v0);
}
lean_dec(v___y_187_);
lean_dec_ref(v___y_186_);
lean_dec(v___y_185_);
lean_dec_ref(v___y_184_);
return v_res_189_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_observing_x3f___at___00Lean_Meta_SolveByElim_applyTactics_spec__6(lean_object* v_00_u03b1_190_, lean_object* v_x_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_){
_start:
{
return l_Lean_observing_x3f___at___00Lean_Meta_SolveByElim_applyTactics_spec__6___redArg(v_x_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_);
}
}
LEAN_EXPORT lean_object* l_Lean_observing_x3f___at___00Lean_Meta_SolveByElim_applyTactics_spec__6___boxed(lean_object* v_00_u03b1_199_, lean_object* v_x_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_){
_start:
{
lean_object* v_res_206_; 
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_Meta_SolveByElim_applyTactics_spec__6(v_00_u03b1_199_, v_x_200_, v___y_201_, v___y_202_, v___y_203_, v___y_204_);
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
lean_dec(v___y_204_);
lean_dec_ref(v___y_203_);
lean_dec(v___y_202_);
lean_dec_ref(v___y_201_);
return v_res_206_;
}
}
static lean_object* _init_l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_208_; lean_object* v___x_209_; 
v___x_208_ = ((lean_object*)(l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0___closed__0));
v___x_209_ = l_Lean_stringToMessageData(v___x_208_);
return v___x_209_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0(lean_object* v_e_210_, lean_object* v_x_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_){
_start:
{
lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; uint8_t v_tag_220_; 
v___x_217_ = lean_obj_once(&l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0___closed__1, &l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0___closed__1);
v___x_218_ = l_Lean_MessageData_ofExpr(v_e_210_);
v___x_219_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_219_, 0, v___x_217_);
lean_ctor_set(v___x_219_, 1, v___x_218_);
v_tag_220_ = 0;
struct lean_results_1 _res = {v___x_219_, v_tag_220_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0___boxed(lean_object* v_e_221_, lean_object* v_x_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_){
_start:
{
lean_object* v_res_228_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0(v_e_221_, v_x_222_, v___y_223_, v___y_224_, v___y_225_, v___y_226_);
v_res_228_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_228_, 0, _res.v0);
}
lean_dec(v___y_226_);
lean_dec_ref(v___y_225_);
lean_dec(v___y_224_);
lean_dec_ref(v___y_223_);
lean_dec_ref(v_x_222_);
return v_res_228_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__3(uint8_t v___x_229_, uint8_t v___x_230_, lean_object* v_x_231_, lean_object* v_x_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_){
_start:
{
if (!lean_is_scalar(v_x_231_))
{
lean_object* v_head_239_; lean_object* v_tail_240_; lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_259_; 
v_head_239_ = lean_ctor_get(v_x_231_, 0);
v_tail_240_ = lean_ctor_get(v_x_231_, 1);
v_isSharedCheck_259_ = !lean_is_exclusive(v_x_231_);
if (v_isSharedCheck_259_ == 0)
{
v___x_242_ = v_x_231_;
v_isShared_243_ = v_isSharedCheck_259_;
goto v_resetjp_241_;
}
else
{
lean_inc(v_tail_240_);
lean_inc(v_head_239_);
lean_dec(v_x_231_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_259_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
uint8_t v_a_245_; lean_object* v___y_253_; uint8_t v___y_254_; 
lean_inc(v_head_239_);
{
struct lean_results_1 _res = l_Lean_MVarId_inferInstance(v_head_239_, v___y_233_, v___y_234_, v___y_235_, v___y_236_);
v___y_253_ = _res.v0;
v___y_254_ = _res.v1;
}
if (v___y_254_ == 0)
{
lean_dec(v___y_253_);
v_a_245_ = v___x_229_;
goto v___jp_244_;
}
else
{
uint8_t v___x_255_; 
v___x_255_ = l_Lean_Exception_isInterrupt(v___y_253_);
if (v___x_255_ == 0)
{
uint8_t v___x_256_; 
lean_inc(v___y_253_);
v___x_256_ = l_Lean_Exception_isRuntime(v___y_253_);
if (v___x_256_ == 0)
{
lean_dec(v___y_253_);
v_a_245_ = v___x_230_;
goto v___jp_244_;
}
else
{
uint8_t v_tag_257_; 
lean_del_object(v___x_242_);
lean_dec(v_tail_240_);
lean_dec(v_head_239_);
lean_dec(v_x_232_);
v_tag_257_ = 1;
struct lean_results_1 _res = {v___y_253_, v_tag_257_};
return _res;
}
}
else
{
uint8_t v_tag_258_; 
lean_del_object(v___x_242_);
lean_dec(v_tail_240_);
lean_dec(v_head_239_);
lean_dec(v_x_232_);
v_tag_258_ = 1;
struct lean_results_1 _res = {v___y_253_, v_tag_258_};
return _res;
}
}
v___jp_244_:
{
if (v_a_245_ == 0)
{
lean_del_object(v___x_242_);
lean_dec(v_head_239_);
v_x_231_ = v_tail_240_;
goto _start;
}
else
{
lean_object* v___x_249_; 
if (v_isShared_243_ == 0)
{
lean_ctor_set(v___x_242_, 1, v_x_232_);
v___x_249_ = v___x_242_;
goto v_reusejp_248_;
}
else
{
lean_object* v_reuseFailAlloc_252_; 
v_reuseFailAlloc_252_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_252_, 0, v_head_239_);
lean_ctor_set(v_reuseFailAlloc_252_, 1, v_x_232_);
v___x_249_ = v_reuseFailAlloc_252_;
goto v_reusejp_248_;
}
v_reusejp_248_:
{
v_x_231_ = v_tail_240_;
v_x_232_ = v___x_249_;
goto _start;
}
}
}
}
}
else
{
uint8_t v_tag_238_; 
v_tag_238_ = 0;
struct lean_results_1 _res = {v_x_232_, v_tag_238_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__3___boxed(lean_object* v___x_260_, lean_object* v___x_261_, lean_object* v_x_262_, lean_object* v_x_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_){
_start:
{
uint8_t v___x_11998__boxed_269_; uint8_t v___x_11999__boxed_270_; lean_object* v_res_271_; 
v___x_11998__boxed_269_ = lean_unbox(v___x_260_);
v___x_11999__boxed_270_ = lean_unbox(v___x_261_);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__3(v___x_11998__boxed_269_, v___x_11999__boxed_270_, v_x_262_, v_x_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_);
v_res_271_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_271_, 0, _res.v0);
}
lean_dec(v___y_267_);
lean_dec_ref(v___y_266_);
lean_dec(v___y_265_);
lean_dec_ref(v___y_264_);
return v_res_271_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2_spec__5(lean_object* v_msgData_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_){
_start:
{
lean_object* v___x_278_; lean_object* v_env_279_; uint8_t v___x_280_; lean_object* v_env_281_; lean_object* v___x_282_; lean_object* v_toCold_283_; lean_object* v_mctx_284_; lean_object* v_lctx_285_; lean_object* v_options_286_; lean_object* v___x_287_; lean_object* v___x_288_; uint8_t v_tag_289_; 
v___x_278_ = lean_st_ref_get(v___y_276_);
v_env_279_ = lean_ctor_get(v___x_278_, 0);
lean_inc_ref(v_env_279_);
lean_dec(v___x_278_);
v___x_280_ = 0;
v_env_281_ = l_Lean_Environment_setRecordingDeps(v_env_279_, v___x_280_);
v___x_282_ = lean_st_ref_get(v___y_274_);
v_toCold_283_ = lean_ctor_get(v___y_275_, 0);
v_mctx_284_ = lean_ctor_get(v___x_282_, 0);
lean_inc_ref(v_mctx_284_);
lean_dec(v___x_282_);
v_lctx_285_ = lean_ctor_get(v___y_273_, 2);
v_options_286_ = lean_ctor_get(v_toCold_283_, 2);
lean_inc_ref(v_options_286_);
lean_inc_ref(v_lctx_285_);
v___x_287_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_287_, 0, v_env_281_);
lean_ctor_set(v___x_287_, 1, v_mctx_284_);
lean_ctor_set(v___x_287_, 2, v_lctx_285_);
lean_ctor_set(v___x_287_, 3, v_options_286_);
v___x_288_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_288_, 0, v___x_287_);
lean_ctor_set(v___x_288_, 1, v_msgData_272_);
v_tag_289_ = 0;
struct lean_results_1 _res = {v___x_288_, v_tag_289_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2_spec__5___boxed(lean_object* v_msgData_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_){
_start:
{
lean_object* v_res_296_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2_spec__5(v_msgData_290_, v___y_291_, v___y_292_, v___y_293_, v___y_294_);
v_res_296_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_296_, 0, _res.v0);
}
lean_dec(v___y_294_);
lean_dec_ref(v___y_293_);
lean_dec(v___y_292_);
lean_dec_ref(v___y_291_);
return v_res_296_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2_spec__4(size_t v_sz_297_, size_t v_i_298_, lean_object* v_bs_299_){
_start:
{
uint8_t v___x_300_; 
v___x_300_ = lean_usize_dec_lt(v_i_298_, v_sz_297_);
if (v___x_300_ == 0)
{
return v_bs_299_;
}
else
{
lean_object* v_v_301_; lean_object* v_msg_302_; lean_object* v___x_303_; lean_object* v_bs_x27_304_; size_t v___x_305_; size_t v___x_306_; lean_object* v___x_307_; 
v_v_301_ = lean_array_uget_borrowed(v_bs_299_, v_i_298_);
v_msg_302_ = lean_ctor_get(v_v_301_, 1);
lean_inc_ref(v_msg_302_);
v___x_303_ = lean_unsigned_to_nat(0u);
v_bs_x27_304_ = lean_array_uset(v_bs_299_, v_i_298_, v___x_303_);
v___x_305_ = ((size_t)1ULL);
v___x_306_ = lean_usize_add(v_i_298_, v___x_305_);
v___x_307_ = lean_array_uset(v_bs_x27_304_, v_i_298_, v_msg_302_);
v_i_298_ = v___x_306_;
v_bs_299_ = v___x_307_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2_spec__4___boxed(lean_object* v_sz_309_, lean_object* v_i_310_, lean_object* v_bs_311_){
_start:
{
size_t v_sz_boxed_312_; size_t v_i_boxed_313_; lean_object* v_res_314_; 
v_sz_boxed_312_ = lean_unbox_usize(v_sz_309_);
lean_dec(v_sz_309_);
v_i_boxed_313_ = lean_unbox_usize(v_i_310_);
lean_dec(v_i_310_);
v_res_314_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2_spec__4(v_sz_boxed_312_, v_i_boxed_313_, v_bs_311_);
return v_res_314_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2(lean_object* v_oldTraces_315_, lean_object* v_data_316_, lean_object* v_ref_317_, lean_object* v_msg_318_, lean_object* v___y_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_){
_start:
{
lean_object* v_toCold_324_; lean_object* v_currRecDepth_325_; lean_object* v_ref_326_; uint16_t v_optionFlags_327_; uint8_t v_suppressElabErrors_328_; uint8_t v_checkDeprecated_329_; uint8_t v_isRecordingDeps_330_; lean_object* v_ref_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v_traceState_334_; lean_object* v_traces_335_; lean_object* v___x_336_; size_t v_sz_337_; size_t v___x_338_; lean_object* v___x_339_; lean_object* v_msg_340_; lean_object* v___y_341_; uint8_t v___y_342_; lean_object* v___x_343_; lean_object* v_traceState_344_; lean_object* v_env_345_; lean_object* v_nextMacroScope_346_; lean_object* v_ngen_347_; lean_object* v_auxDeclNGen_348_; lean_object* v_cache_349_; lean_object* v_recordedDeps_350_; lean_object* v_messages_351_; lean_object* v_infoState_352_; lean_object* v_snapshotTasks_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_374_; 
v_toCold_324_ = lean_ctor_get(v___y_321_, 0);
v_currRecDepth_325_ = lean_ctor_get(v___y_321_, 1);
v_ref_326_ = lean_ctor_get(v___y_321_, 2);
v_optionFlags_327_ = lean_ctor_get_uint16(v___y_321_, sizeof(void*)*3);
v_suppressElabErrors_328_ = lean_ctor_get_uint8(v___y_321_, sizeof(void*)*3 + 2);
v_checkDeprecated_329_ = lean_ctor_get_uint8(v___y_321_, sizeof(void*)*3 + 3);
v_isRecordingDeps_330_ = lean_ctor_get_uint8(v___y_321_, sizeof(void*)*3 + 4);
v_ref_331_ = l_Lean_replaceRef(v_ref_317_, v_ref_326_);
lean_inc(v_currRecDepth_325_);
lean_inc_ref(v_toCold_324_);
v___x_332_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_332_, 0, v_toCold_324_);
lean_ctor_set(v___x_332_, 1, v_currRecDepth_325_);
lean_ctor_set(v___x_332_, 2, v_ref_331_);
lean_ctor_set_uint16(v___x_332_, sizeof(void*)*3, v_optionFlags_327_);
lean_ctor_set_uint8(v___x_332_, sizeof(void*)*3 + 2, v_suppressElabErrors_328_);
lean_ctor_set_uint8(v___x_332_, sizeof(void*)*3 + 3, v_checkDeprecated_329_);
lean_ctor_set_uint8(v___x_332_, sizeof(void*)*3 + 4, v_isRecordingDeps_330_);
v___x_333_ = lean_st_ref_get(v___y_322_);
v_traceState_334_ = lean_ctor_get(v___x_333_, 4);
lean_inc_ref(v_traceState_334_);
lean_dec(v___x_333_);
v_traces_335_ = lean_ctor_get(v_traceState_334_, 0);
lean_inc_ref(v_traces_335_);
lean_dec_ref(v_traceState_334_);
v___x_336_ = l_Lean_PersistentArray_toArray___redArg(v_traces_335_);
lean_dec_ref(v_traces_335_);
v_sz_337_ = lean_array_size(v___x_336_);
v___x_338_ = ((size_t)0ULL);
v___x_339_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2_spec__4(v_sz_337_, v___x_338_, v___x_336_);
v_msg_340_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v_msg_340_, 0, v_data_316_);
lean_ctor_set(v_msg_340_, 1, v_msg_318_);
lean_ctor_set(v_msg_340_, 2, v___x_339_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2_spec__5(v_msg_340_, v___y_319_, v___y_320_, v___x_332_, v___y_322_);
v___y_341_ = _res.v0;
v___y_342_ = _res.v1;
}
lean_dec_ref_known(v___x_332_, 3);
v___x_343_ = lean_st_ref_take(v___y_322_);
v_traceState_344_ = lean_ctor_get(v___x_343_, 4);
v_env_345_ = lean_ctor_get(v___x_343_, 0);
v_nextMacroScope_346_ = lean_ctor_get(v___x_343_, 1);
v_ngen_347_ = lean_ctor_get(v___x_343_, 2);
v_auxDeclNGen_348_ = lean_ctor_get(v___x_343_, 3);
v_cache_349_ = lean_ctor_get(v___x_343_, 5);
v_recordedDeps_350_ = lean_ctor_get(v___x_343_, 6);
v_messages_351_ = lean_ctor_get(v___x_343_, 7);
v_infoState_352_ = lean_ctor_get(v___x_343_, 8);
v_snapshotTasks_353_ = lean_ctor_get(v___x_343_, 9);
v_isSharedCheck_374_ = !lean_is_exclusive(v___x_343_);
if (v_isSharedCheck_374_ == 0)
{
v___x_355_ = v___x_343_;
v_isShared_356_ = v_isSharedCheck_374_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_snapshotTasks_353_);
lean_inc(v_infoState_352_);
lean_inc(v_messages_351_);
lean_inc(v_recordedDeps_350_);
lean_inc(v_cache_349_);
lean_inc(v_traceState_344_);
lean_inc(v_auxDeclNGen_348_);
lean_inc(v_ngen_347_);
lean_inc(v_nextMacroScope_346_);
lean_inc(v_env_345_);
lean_dec(v___x_343_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_374_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
uint64_t v_tid_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_372_; 
v_tid_357_ = lean_ctor_get_uint64(v_traceState_344_, sizeof(void*)*1);
v_isSharedCheck_372_ = !lean_is_exclusive(v_traceState_344_);
if (v_isSharedCheck_372_ == 0)
{
lean_object* v_unused_373_; 
v_unused_373_ = lean_ctor_get(v_traceState_344_, 0);
lean_dec(v_unused_373_);
v___x_359_ = v_traceState_344_;
v_isShared_360_ = v_isSharedCheck_372_;
goto v_resetjp_358_;
}
else
{
lean_dec(v_traceState_344_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_372_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_365_; 
v___x_361_ = lean_box(0);
v___x_362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_362_, 0, v_ref_317_);
lean_ctor_set(v___x_362_, 1, v___y_341_);
v___x_363_ = l_Lean_PersistentArray_push___redArg(v_oldTraces_315_, v___x_362_);
if (v_isShared_360_ == 0)
{
lean_ctor_set(v___x_359_, 0, v___x_363_);
v___x_365_ = v___x_359_;
goto v_reusejp_364_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v___x_363_);
lean_ctor_set_uint64(v_reuseFailAlloc_371_, sizeof(void*)*1, v_tid_357_);
v___x_365_ = v_reuseFailAlloc_371_;
goto v_reusejp_364_;
}
v_reusejp_364_:
{
lean_object* v___x_367_; 
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 4, v___x_365_);
v___x_367_ = v___x_355_;
goto v_reusejp_366_;
}
else
{
lean_object* v_reuseFailAlloc_370_; 
v_reuseFailAlloc_370_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_370_, 0, v_env_345_);
lean_ctor_set(v_reuseFailAlloc_370_, 1, v_nextMacroScope_346_);
lean_ctor_set(v_reuseFailAlloc_370_, 2, v_ngen_347_);
lean_ctor_set(v_reuseFailAlloc_370_, 3, v_auxDeclNGen_348_);
lean_ctor_set(v_reuseFailAlloc_370_, 4, v___x_365_);
lean_ctor_set(v_reuseFailAlloc_370_, 5, v_cache_349_);
lean_ctor_set(v_reuseFailAlloc_370_, 6, v_recordedDeps_350_);
lean_ctor_set(v_reuseFailAlloc_370_, 7, v_messages_351_);
lean_ctor_set(v_reuseFailAlloc_370_, 8, v_infoState_352_);
lean_ctor_set(v_reuseFailAlloc_370_, 9, v_snapshotTasks_353_);
v___x_367_ = v_reuseFailAlloc_370_;
goto v_reusejp_366_;
}
v_reusejp_366_:
{
lean_object* v___x_368_; uint8_t v_tag_369_; 
v___x_368_ = lean_st_ref_put(v___y_322_, v___x_367_);
v_tag_369_ = 0;
struct lean_results_1 _res = {v___x_361_, v_tag_369_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2___boxed(lean_object* v_oldTraces_375_, lean_object* v_data_376_, lean_object* v_ref_377_, lean_object* v_msg_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_){
_start:
{
lean_object* v_res_384_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2(v_oldTraces_375_, v_data_376_, v_ref_377_, v_msg_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_);
v_res_384_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_384_, 0, _res.v0);
}
lean_dec(v___y_382_);
lean_dec_ref(v___y_381_);
lean_dec(v___y_380_);
lean_dec_ref(v___y_379_);
return v_res_384_;
}
}
LEAN_EXPORT uint8_t l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__4(lean_object* v_e_385_){
_start:
{
if (lean_ptr_tag(v_e_385_) == 0)
{
uint8_t v___x_386_; 
v___x_386_ = 2;
return v___x_386_;
}
else
{
uint8_t v___x_387_; 
v___x_387_ = 0;
return v___x_387_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__4___boxed(lean_object* v_e_388_){
_start:
{
uint8_t v_res_389_; lean_object* v_r_390_; 
v_res_389_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__4(v_e_388_);
lean_dec_ref(v_e_388_);
v_r_390_ = lean_box(v_res_389_);
return v_r_390_;
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__5(lean_object* v_opts_391_, lean_object* v_opt_392_){
_start:
{
lean_object* v_name_393_; lean_object* v_defValue_394_; lean_object* v_map_395_; lean_object* v___x_396_; 
v_name_393_ = lean_ctor_get(v_opt_392_, 0);
v_defValue_394_ = lean_ctor_get(v_opt_392_, 1);
v_map_395_ = lean_ctor_get(v_opts_391_, 0);
v___x_396_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_395_, v_name_393_);
if (!lean_is_scalar(v___x_396_))
{
lean_object* v_val_397_; 
v_val_397_ = lean_ctor_get(v___x_396_, 0);
lean_inc(v_val_397_);
lean_dec_ref_known(v___x_396_, 1);
if (lean_obj_tag(v_val_397_) == 3)
{
lean_object* v_v_398_; 
v_v_398_ = lean_ctor_get(v_val_397_, 0);
lean_inc(v_v_398_);
lean_dec_ref_known(v_val_397_, 1);
return v_v_398_;
}
else
{
lean_dec(v_val_397_);
lean_inc(v_defValue_394_);
return v_defValue_394_;
}
}
else
{
lean_inc(v_defValue_394_);
return v_defValue_394_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__5___boxed(lean_object* v_opts_399_, lean_object* v_opt_400_){
_start:
{
lean_object* v_res_401_; 
v_res_401_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__5(v_opts_399_, v_opt_400_);
lean_dec_ref(v_opt_400_);
lean_dec_ref(v_opts_399_);
return v_res_401_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__3___redArg(lean_object* v_x_402_){
_start:
{
if (lean_ptr_tag(v_x_402_) == 0)
{
lean_object* v_a_404_; uint8_t v_tag_405_; 
v_a_404_ = lean_ctor_get(v_x_402_, 0);
v_tag_405_ = 1;
lean_inc(v_a_404_);
struct lean_results_1 _res = {v_a_404_, v_tag_405_};
return _res;
}
else
{
lean_object* v_a_406_; uint8_t v_tag_407_; 
v_a_406_ = lean_ctor_get(v_x_402_, 0);
v_tag_407_ = 0;
lean_inc(v_a_406_);
struct lean_results_1 _res = {v_a_406_, v_tag_407_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__3___redArg___boxed(lean_object* v_x_408_, lean_object* v___y_409_){
_start:
{
lean_object* v_res_410_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__3___redArg(v_x_408_);
v_res_410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_410_, 0, _res.v0);
}
lean_dec_ref(v_x_408_);
return v_res_410_;
}
}
static lean_object* _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2___closed__1(void){
_start:
{
lean_object* v___x_412_; lean_object* v___x_413_; 
v___x_412_ = ((lean_object*)(l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2___closed__0));
v___x_413_ = l_Lean_stringToMessageData(v___x_412_);
return v___x_413_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2(lean_object* v_cls_414_, uint8_t v_collapsed_415_, lean_object* v_tag_416_, lean_object* v_opts_417_, uint8_t v_clsEnabled_418_, lean_object* v_oldTraces_419_, lean_object* v_msg_420_, lean_object* v_resStartStop_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_){
_start:
{
lean_object* v_fst_427_; lean_object* v_snd_428_; lean_object* v___y_430_; lean_object* v___y_431_; lean_object* v_data_432_; lean_object* v_fst_438_; lean_object* v_snd_439_; lean_object* v___x_440_; uint8_t v___x_441_; lean_object* v___y_443_; lean_object* v_a_444_; uint8_t v___y_459_; double v___y_492_; 
v_fst_427_ = lean_ctor_get(v_resStartStop_421_, 0);
lean_inc(v_fst_427_);
v_snd_428_ = lean_ctor_get(v_resStartStop_421_, 1);
lean_inc(v_snd_428_);
lean_dec_ref(v_resStartStop_421_);
v_fst_438_ = lean_ctor_get(v_snd_428_, 0);
lean_inc(v_fst_438_);
v_snd_439_ = lean_ctor_get(v_snd_428_, 1);
lean_inc(v_snd_439_);
lean_dec(v_snd_428_);
v___x_440_ = l_Lean_trace_profiler;
v___x_441_ = l_Lean_Option_get___at___00Lean_Meta_SolveByElim_applyTactics_spec__1(v_opts_417_, v___x_440_);
if (v___x_441_ == 0)
{
v___y_459_ = v___x_441_;
goto v___jp_458_;
}
else
{
lean_object* v___x_497_; uint8_t v___x_498_; 
v___x_497_ = l_Lean_trace_profiler_useHeartbeats;
v___x_498_ = l_Lean_Option_get___at___00Lean_Meta_SolveByElim_applyTactics_spec__1(v_opts_417_, v___x_497_);
if (v___x_498_ == 0)
{
lean_object* v___x_499_; lean_object* v___x_500_; double v___x_501_; double v___x_502_; double v___x_503_; 
v___x_499_ = l_Lean_trace_profiler_threshold;
v___x_500_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__5(v_opts_417_, v___x_499_);
v___x_501_ = lean_float_of_nat(v___x_500_);
lean_dec(v___x_500_);
v___x_502_ = lean_float_of_bits(4652007308841189376ULL);
v___x_503_ = lean_float_div(v___x_501_, v___x_502_);
v___y_492_ = v___x_503_;
goto v___jp_491_;
}
else
{
lean_object* v___x_504_; lean_object* v___x_505_; double v___x_506_; 
v___x_504_ = l_Lean_trace_profiler_threshold;
v___x_505_ = l_Lean_Option_get___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__5(v_opts_417_, v___x_504_);
v___x_506_ = lean_float_of_nat(v___x_505_);
lean_dec(v___x_505_);
v___y_492_ = v___x_506_;
goto v___jp_491_;
}
}
v___jp_429_:
{
lean_object* v___y_433_; uint8_t v___y_434_; 
lean_inc(v___y_430_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2(v_oldTraces_419_, v_data_432_, v___y_430_, v___y_431_, v___y_422_, v___y_423_, v___y_424_, v___y_425_);
v___y_433_ = _res.v0;
v___y_434_ = _res.v1;
}
if (v___y_434_ == 0)
{
lean_object* v___y_435_; uint8_t v___y_436_; 
lean_dec(v___y_433_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__3___redArg(v_fst_427_);
v___y_435_ = _res.v0;
v___y_436_ = _res.v1;
}
lean_dec(v_fst_427_);
struct lean_results_1 _res = {v___y_435_, v___y_436_};
return _res;
}
else
{
uint8_t v_tag_437_; 
lean_dec(v_fst_427_);
v_tag_437_ = 1;
struct lean_results_1 _res = {v___y_433_, v_tag_437_};
return _res;
}
}
v___jp_442_:
{
uint8_t v_result_445_; lean_object* v___x_446_; lean_object* v___x_447_; double v___x_448_; lean_object* v_data_449_; 
v_result_445_ = l_Lean_Except_toTraceResult___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__4(v_fst_427_);
v___x_446_ = lean_box(v_result_445_);
v___x_447_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_447_, 0, v___x_446_);
v___x_448_ = lean_float_of_bits(0ULL);
lean_inc_ref(v_tag_416_);
lean_inc_ref(v___x_447_);
lean_inc(v_cls_414_);
v_data_449_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_449_, 0, v_cls_414_);
lean_ctor_set(v_data_449_, 1, v___x_447_);
lean_ctor_set(v_data_449_, 2, v_tag_416_);
lean_ctor_set_float(v_data_449_, sizeof(void*)*3, v___x_448_);
lean_ctor_set_float(v_data_449_, sizeof(void*)*3 + 8, v___x_448_);
lean_ctor_set_uint8(v_data_449_, sizeof(void*)*3 + 16, v_collapsed_415_);
if (v___x_441_ == 0)
{
lean_dec_ref_known(v___x_447_, 1);
lean_dec(v_snd_439_);
lean_dec(v_fst_438_);
lean_dec_ref(v_tag_416_);
lean_dec(v_cls_414_);
v___y_430_ = v___y_443_;
v___y_431_ = v_a_444_;
v_data_432_ = v_data_449_;
goto v___jp_429_;
}
else
{
lean_object* v_data_450_; double v___x_451_; double v___x_452_; 
lean_dec_ref_known(v_data_449_, 3);
v_data_450_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v_data_450_, 0, v_cls_414_);
lean_ctor_set(v_data_450_, 1, v___x_447_);
lean_ctor_set(v_data_450_, 2, v_tag_416_);
v___x_451_ = lean_unbox_float(v_fst_438_);
lean_dec(v_fst_438_);
lean_ctor_set_float(v_data_450_, sizeof(void*)*3, v___x_451_);
v___x_452_ = lean_unbox_float(v_snd_439_);
lean_dec(v_snd_439_);
lean_ctor_set_float(v_data_450_, sizeof(void*)*3 + 8, v___x_452_);
lean_ctor_set_uint8(v_data_450_, sizeof(void*)*3 + 16, v_collapsed_415_);
v___y_430_ = v___y_443_;
v___y_431_ = v_a_444_;
v_data_432_ = v_data_450_;
goto v___jp_429_;
}
}
v___jp_453_:
{
lean_object* v_ref_454_; lean_object* v___x_455_; 
v_ref_454_ = lean_ctor_get(v___y_424_, 2);
lean_inc(v___y_425_);
lean_inc_ref(v___y_424_);
lean_inc(v___y_423_);
lean_inc_ref(v___y_422_);
lean_inc(v_fst_427_);
v___x_455_ = lean_apply_6(v_msg_420_, v_fst_427_, v___y_422_, v___y_423_, v___y_424_, v___y_425_, lean_box(0));
if (lean_ptr_tag(v___x_455_) == 0)
{
lean_object* v_a_456_; 
v_a_456_ = lean_ctor_get(v___x_455_, 0);
lean_inc(v_a_456_);
lean_dec_ref_known(v___x_455_, 1);
v___y_443_ = v_ref_454_;
v_a_444_ = v_a_456_;
goto v___jp_442_;
}
else
{
lean_object* v___x_457_; 
lean_dec_ref_known(v___x_455_, 1);
v___x_457_ = lean_obj_once(&l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2___closed__1, &l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2___closed__1_once, _init_l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2___closed__1);
v___y_443_ = v_ref_454_;
v_a_444_ = v___x_457_;
goto v___jp_442_;
}
}
v___jp_458_:
{
if (v_clsEnabled_418_ == 0)
{
if (v___y_459_ == 0)
{
lean_object* v___x_460_; lean_object* v_traceState_461_; lean_object* v_env_462_; lean_object* v_nextMacroScope_463_; lean_object* v_ngen_464_; lean_object* v_auxDeclNGen_465_; lean_object* v_cache_466_; lean_object* v_recordedDeps_467_; lean_object* v_messages_468_; lean_object* v_infoState_469_; lean_object* v_snapshotTasks_470_; lean_object* v___x_472_; uint8_t v_isShared_473_; uint8_t v_isSharedCheck_490_; 
lean_dec(v_snd_439_);
lean_dec(v_fst_438_);
lean_dec_ref(v_msg_420_);
lean_dec_ref(v_tag_416_);
lean_dec(v_cls_414_);
v___x_460_ = lean_st_ref_take(v___y_425_);
v_traceState_461_ = lean_ctor_get(v___x_460_, 4);
v_env_462_ = lean_ctor_get(v___x_460_, 0);
v_nextMacroScope_463_ = lean_ctor_get(v___x_460_, 1);
v_ngen_464_ = lean_ctor_get(v___x_460_, 2);
v_auxDeclNGen_465_ = lean_ctor_get(v___x_460_, 3);
v_cache_466_ = lean_ctor_get(v___x_460_, 5);
v_recordedDeps_467_ = lean_ctor_get(v___x_460_, 6);
v_messages_468_ = lean_ctor_get(v___x_460_, 7);
v_infoState_469_ = lean_ctor_get(v___x_460_, 8);
v_snapshotTasks_470_ = lean_ctor_get(v___x_460_, 9);
v_isSharedCheck_490_ = !lean_is_exclusive(v___x_460_);
if (v_isSharedCheck_490_ == 0)
{
v___x_472_ = v___x_460_;
v_isShared_473_ = v_isSharedCheck_490_;
goto v_resetjp_471_;
}
else
{
lean_inc(v_snapshotTasks_470_);
lean_inc(v_infoState_469_);
lean_inc(v_messages_468_);
lean_inc(v_recordedDeps_467_);
lean_inc(v_cache_466_);
lean_inc(v_traceState_461_);
lean_inc(v_auxDeclNGen_465_);
lean_inc(v_ngen_464_);
lean_inc(v_nextMacroScope_463_);
lean_inc(v_env_462_);
lean_dec(v___x_460_);
v___x_472_ = lean_box(0);
v_isShared_473_ = v_isSharedCheck_490_;
goto v_resetjp_471_;
}
v_resetjp_471_:
{
uint64_t v_tid_474_; lean_object* v_traces_475_; lean_object* v___x_477_; uint8_t v_isShared_478_; uint8_t v_isSharedCheck_489_; 
v_tid_474_ = lean_ctor_get_uint64(v_traceState_461_, sizeof(void*)*1);
v_traces_475_ = lean_ctor_get(v_traceState_461_, 0);
v_isSharedCheck_489_ = !lean_is_exclusive(v_traceState_461_);
if (v_isSharedCheck_489_ == 0)
{
v___x_477_ = v_traceState_461_;
v_isShared_478_ = v_isSharedCheck_489_;
goto v_resetjp_476_;
}
else
{
lean_inc(v_traces_475_);
lean_dec(v_traceState_461_);
v___x_477_ = lean_box(0);
v_isShared_478_ = v_isSharedCheck_489_;
goto v_resetjp_476_;
}
v_resetjp_476_:
{
lean_object* v___x_479_; lean_object* v___x_481_; 
v___x_479_ = l_Lean_PersistentArray_append___redArg(v_oldTraces_419_, v_traces_475_);
lean_dec_ref(v_traces_475_);
if (v_isShared_478_ == 0)
{
lean_ctor_set(v___x_477_, 0, v___x_479_);
v___x_481_ = v___x_477_;
goto v_reusejp_480_;
}
else
{
lean_object* v_reuseFailAlloc_488_; 
v_reuseFailAlloc_488_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_488_, 0, v___x_479_);
lean_ctor_set_uint64(v_reuseFailAlloc_488_, sizeof(void*)*1, v_tid_474_);
v___x_481_ = v_reuseFailAlloc_488_;
goto v_reusejp_480_;
}
v_reusejp_480_:
{
lean_object* v___x_483_; 
if (v_isShared_473_ == 0)
{
lean_ctor_set(v___x_472_, 4, v___x_481_);
v___x_483_ = v___x_472_;
goto v_reusejp_482_;
}
else
{
lean_object* v_reuseFailAlloc_487_; 
v_reuseFailAlloc_487_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_487_, 0, v_env_462_);
lean_ctor_set(v_reuseFailAlloc_487_, 1, v_nextMacroScope_463_);
lean_ctor_set(v_reuseFailAlloc_487_, 2, v_ngen_464_);
lean_ctor_set(v_reuseFailAlloc_487_, 3, v_auxDeclNGen_465_);
lean_ctor_set(v_reuseFailAlloc_487_, 4, v___x_481_);
lean_ctor_set(v_reuseFailAlloc_487_, 5, v_cache_466_);
lean_ctor_set(v_reuseFailAlloc_487_, 6, v_recordedDeps_467_);
lean_ctor_set(v_reuseFailAlloc_487_, 7, v_messages_468_);
lean_ctor_set(v_reuseFailAlloc_487_, 8, v_infoState_469_);
lean_ctor_set(v_reuseFailAlloc_487_, 9, v_snapshotTasks_470_);
v___x_483_ = v_reuseFailAlloc_487_;
goto v_reusejp_482_;
}
v_reusejp_482_:
{
lean_object* v___x_484_; lean_object* v___y_485_; uint8_t v___y_486_; 
v___x_484_ = lean_st_ref_put(v___y_425_, v___x_483_);
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__3___redArg(v_fst_427_);
v___y_485_ = _res.v0;
v___y_486_ = _res.v1;
}
lean_dec(v_fst_427_);
struct lean_results_1 _res = {v___y_485_, v___y_486_};
return _res;
}
}
}
}
}
else
{
goto v___jp_453_;
}
}
else
{
goto v___jp_453_;
}
}
v___jp_491_:
{
double v___x_493_; double v___x_494_; double v___x_495_; uint8_t v___x_496_; 
v___x_493_ = lean_unbox_float(v_snd_439_);
v___x_494_ = lean_unbox_float(v_fst_438_);
v___x_495_ = lean_float_sub(v___x_493_, v___x_494_);
v___x_496_ = lean_float_decLt(v___y_492_, v___x_495_);
v___y_459_ = v___x_496_;
goto v___jp_458_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2___boxed(lean_object* v_cls_507_, lean_object* v_collapsed_508_, lean_object* v_tag_509_, lean_object* v_opts_510_, lean_object* v_clsEnabled_511_, lean_object* v_oldTraces_512_, lean_object* v_msg_513_, lean_object* v_resStartStop_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_){
_start:
{
uint8_t v_collapsed_boxed_520_; uint8_t v_clsEnabled_boxed_521_; lean_object* v_res_522_; 
v_collapsed_boxed_520_ = lean_unbox(v_collapsed_508_);
v_clsEnabled_boxed_521_ = lean_unbox(v_clsEnabled_511_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2(v_cls_507_, v_collapsed_boxed_520_, v_tag_509_, v_opts_510_, v_clsEnabled_boxed_521_, v_oldTraces_512_, v_msg_513_, v_resStartStop_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_);
v_res_522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_522_, 0, _res.v0);
}
lean_dec(v___y_518_);
lean_dec_ref(v___y_517_);
lean_dec(v___y_516_);
lean_dec_ref(v___y_515_);
lean_dec_ref(v_opts_510_);
return v_res_522_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__4(uint8_t v___x_523_, lean_object* v_x_524_, lean_object* v_x_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_){
_start:
{
if (!lean_is_scalar(v_x_524_))
{
lean_object* v_head_532_; lean_object* v_tail_533_; lean_object* v___x_535_; uint8_t v_isShared_536_; uint8_t v_isSharedCheck_552_; 
v_head_532_ = lean_ctor_get(v_x_524_, 0);
v_tail_533_ = lean_ctor_get(v_x_524_, 1);
v_isSharedCheck_552_ = !lean_is_exclusive(v_x_524_);
if (v_isSharedCheck_552_ == 0)
{
v___x_535_ = v_x_524_;
v_isShared_536_ = v_isSharedCheck_552_;
goto v_resetjp_534_;
}
else
{
lean_inc(v_tail_533_);
lean_inc(v_head_532_);
lean_dec(v_x_524_);
v___x_535_ = lean_box(0);
v_isShared_536_ = v_isSharedCheck_552_;
goto v_resetjp_534_;
}
v_resetjp_534_:
{
lean_object* v___y_537_; uint8_t v___y_538_; 
lean_inc(v_head_532_);
{
struct lean_results_1 _res = l_Lean_MVarId_inferInstance(v_head_532_, v___y_526_, v___y_527_, v___y_528_, v___y_529_);
v___y_537_ = _res.v0;
v___y_538_ = _res.v1;
}
if (v___y_538_ == 0)
{
lean_dec(v___y_537_);
lean_del_object(v___x_535_);
lean_dec(v_head_532_);
v_x_524_ = v_tail_533_;
goto _start;
}
else
{
uint8_t v___x_541_; 
v___x_541_ = l_Lean_Exception_isInterrupt(v___y_537_);
if (v___x_541_ == 0)
{
uint8_t v___x_542_; 
lean_inc(v___y_537_);
v___x_542_ = l_Lean_Exception_isRuntime(v___y_537_);
if (v___x_542_ == 0)
{
lean_dec(v___y_537_);
if (v___x_523_ == 0)
{
lean_del_object(v___x_535_);
lean_dec(v_head_532_);
v_x_524_ = v_tail_533_;
goto _start;
}
else
{
lean_object* v___x_546_; 
if (v_isShared_536_ == 0)
{
lean_ctor_set(v___x_535_, 1, v_x_525_);
v___x_546_ = v___x_535_;
goto v_reusejp_545_;
}
else
{
lean_object* v_reuseFailAlloc_549_; 
v_reuseFailAlloc_549_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_549_, 0, v_head_532_);
lean_ctor_set(v_reuseFailAlloc_549_, 1, v_x_525_);
v___x_546_ = v_reuseFailAlloc_549_;
goto v_reusejp_545_;
}
v_reusejp_545_:
{
v_x_524_ = v_tail_533_;
v_x_525_ = v___x_546_;
goto _start;
}
}
}
else
{
uint8_t v_tag_550_; 
lean_del_object(v___x_535_);
lean_dec(v_tail_533_);
lean_dec(v_head_532_);
lean_dec(v_x_525_);
v_tag_550_ = 1;
struct lean_results_1 _res = {v___y_537_, v_tag_550_};
return _res;
}
}
else
{
uint8_t v_tag_551_; 
lean_del_object(v___x_535_);
lean_dec(v_tail_533_);
lean_dec(v_head_532_);
lean_dec(v_x_525_);
v_tag_551_ = 1;
struct lean_results_1 _res = {v___y_537_, v_tag_551_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_531_; 
v_tag_531_ = 0;
struct lean_results_1 _res = {v_x_525_, v_tag_531_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__4___boxed(lean_object* v___x_553_, lean_object* v_x_554_, lean_object* v_x_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_){
_start:
{
uint8_t v___x_12380__boxed_561_; lean_object* v_res_562_; 
v___x_12380__boxed_561_ = lean_unbox(v___x_553_);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__4(v___x_12380__boxed_561_, v_x_554_, v_x_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_);
v_res_562_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_562_, 0, _res.v0);
}
lean_dec(v___y_559_);
lean_dec_ref(v___y_558_);
lean_dec(v___y_557_);
lean_dec_ref(v___y_556_);
return v_res_562_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__5(uint8_t v___x_563_, lean_object* v_x_564_, lean_object* v_x_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_){
_start:
{
if (!lean_is_scalar(v_x_564_))
{
lean_object* v_head_572_; lean_object* v_tail_573_; lean_object* v___x_575_; uint8_t v_isShared_576_; uint8_t v_isSharedCheck_591_; 
v_head_572_ = lean_ctor_get(v_x_564_, 0);
v_tail_573_ = lean_ctor_get(v_x_564_, 1);
v_isSharedCheck_591_ = !lean_is_exclusive(v_x_564_);
if (v_isSharedCheck_591_ == 0)
{
v___x_575_ = v_x_564_;
v_isShared_576_ = v_isSharedCheck_591_;
goto v_resetjp_574_;
}
else
{
lean_inc(v_tail_573_);
lean_inc(v_head_572_);
lean_dec(v_x_564_);
v___x_575_ = lean_box(0);
v_isShared_576_ = v_isSharedCheck_591_;
goto v_resetjp_574_;
}
v_resetjp_574_:
{
lean_object* v___y_583_; uint8_t v___y_584_; 
lean_inc(v_head_572_);
{
struct lean_results_1 _res = l_Lean_MVarId_inferInstance(v_head_572_, v___y_566_, v___y_567_, v___y_568_, v___y_569_);
v___y_583_ = _res.v0;
v___y_584_ = _res.v1;
}
if (v___y_584_ == 0)
{
lean_dec(v___y_583_);
if (v___x_563_ == 0)
{
lean_del_object(v___x_575_);
lean_dec(v_head_572_);
v_x_564_ = v_tail_573_;
goto _start;
}
else
{
goto v___jp_577_;
}
}
else
{
uint8_t v___x_587_; 
v___x_587_ = l_Lean_Exception_isInterrupt(v___y_583_);
if (v___x_587_ == 0)
{
uint8_t v___x_588_; 
lean_inc(v___y_583_);
v___x_588_ = l_Lean_Exception_isRuntime(v___y_583_);
if (v___x_588_ == 0)
{
lean_dec(v___y_583_);
goto v___jp_577_;
}
else
{
uint8_t v_tag_589_; 
lean_del_object(v___x_575_);
lean_dec(v_tail_573_);
lean_dec(v_head_572_);
lean_dec(v_x_565_);
v_tag_589_ = 1;
struct lean_results_1 _res = {v___y_583_, v_tag_589_};
return _res;
}
}
else
{
uint8_t v_tag_590_; 
lean_del_object(v___x_575_);
lean_dec(v_tail_573_);
lean_dec(v_head_572_);
lean_dec(v_x_565_);
v_tag_590_ = 1;
struct lean_results_1 _res = {v___y_583_, v_tag_590_};
return _res;
}
}
v___jp_577_:
{
lean_object* v___x_579_; 
if (v_isShared_576_ == 0)
{
lean_ctor_set(v___x_575_, 1, v_x_565_);
v___x_579_ = v___x_575_;
goto v_reusejp_578_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v_head_572_);
lean_ctor_set(v_reuseFailAlloc_582_, 1, v_x_565_);
v___x_579_ = v_reuseFailAlloc_582_;
goto v_reusejp_578_;
}
v_reusejp_578_:
{
v_x_564_ = v_tail_573_;
v_x_565_ = v___x_579_;
goto _start;
}
}
}
}
else
{
uint8_t v_tag_571_; 
v_tag_571_ = 0;
struct lean_results_1 _res = {v_x_565_, v_tag_571_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__5___boxed(lean_object* v___x_592_, lean_object* v_x_593_, lean_object* v_x_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_){
_start:
{
uint8_t v___x_12457__boxed_600_; lean_object* v_res_601_; 
v___x_12457__boxed_600_ = lean_unbox(v___x_592_);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__5(v___x_12457__boxed_600_, v_x_593_, v_x_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_);
v_res_601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_601_, 0, _res.v0);
}
lean_dec(v___y_598_);
lean_dec_ref(v___y_597_);
lean_dec(v___y_596_);
lean_dec_ref(v___y_595_);
return v_res_601_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__1(uint8_t v_transparency_605_, lean_object* v_g_606_, lean_object* v_e_607_, lean_object* v_cfg_608_, lean_object* v___x_609_, lean_object* v___x_610_, uint8_t v___x_611_, lean_object* v___x_612_, lean_object* v___f_613_, lean_object* v___y_614_, lean_object* v___y_615_, lean_object* v___y_616_, lean_object* v___y_617_){
_start:
{
lean_object* v_toCold_619_; lean_object* v_options_620_; lean_object* v_inheritedTraceOptions_621_; uint8_t v_hasTrace_622_; lean_object* v___y_624_; 
v_toCold_619_ = lean_ctor_get(v___y_616_, 0);
v_options_620_ = lean_ctor_get(v_toCold_619_, 2);
v_inheritedTraceOptions_621_ = lean_ctor_get(v_toCold_619_, 11);
v_hasTrace_622_ = lean_ctor_get_uint8(v_options_620_, sizeof(void*)*1);
if (v_hasTrace_622_ == 0)
{
lean_object* v___x_633_; uint8_t v_transparency_634_; uint8_t v___x_635_; 
lean_dec_ref(v___f_613_);
lean_dec_ref(v___x_612_);
lean_dec(v___x_610_);
v___x_633_ = l_Lean_Meta_Context_config(v___y_614_);
v_transparency_634_ = lean_ctor_get_uint8(v___x_633_, 9);
lean_dec_ref(v___x_633_);
v___x_635_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_634_, v_transparency_605_);
if (v___x_635_ == 0)
{
lean_object* v_keyedConfig_636_; uint8_t v_trackZetaDelta_637_; lean_object* v_zetaDeltaSet_638_; lean_object* v_lctx_639_; lean_object* v_localInstances_640_; lean_object* v_defEqCtx_x3f_641_; lean_object* v_synthPendingDepth_642_; lean_object* v_customCanUnfoldPredicate_x3f_643_; uint8_t v_univApprox_644_; uint8_t v_inTypeClassResolution_645_; uint8_t v_cacheInferType_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; 
v_keyedConfig_636_ = lean_ctor_get(v___y_614_, 0);
v_trackZetaDelta_637_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7);
v_zetaDeltaSet_638_ = lean_ctor_get(v___y_614_, 1);
v_lctx_639_ = lean_ctor_get(v___y_614_, 2);
v_localInstances_640_ = lean_ctor_get(v___y_614_, 3);
v_defEqCtx_x3f_641_ = lean_ctor_get(v___y_614_, 4);
v_synthPendingDepth_642_ = lean_ctor_get(v___y_614_, 5);
v_customCanUnfoldPredicate_x3f_643_ = lean_ctor_get(v___y_614_, 6);
v_univApprox_644_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_645_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7 + 2);
v_cacheInferType_646_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_636_);
v___x_647_ = l_Lean_Meta_ConfigWithKey_setTransparency(v_transparency_605_, v_keyedConfig_636_);
lean_inc(v_customCanUnfoldPredicate_x3f_643_);
lean_inc(v_synthPendingDepth_642_);
lean_inc(v_defEqCtx_x3f_641_);
lean_inc_ref(v_localInstances_640_);
lean_inc_ref(v_lctx_639_);
lean_inc(v_zetaDeltaSet_638_);
v___x_648_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_648_, 0, v___x_647_);
lean_ctor_set(v___x_648_, 1, v_zetaDeltaSet_638_);
lean_ctor_set(v___x_648_, 2, v_lctx_639_);
lean_ctor_set(v___x_648_, 3, v_localInstances_640_);
lean_ctor_set(v___x_648_, 4, v_defEqCtx_x3f_641_);
lean_ctor_set(v___x_648_, 5, v_synthPendingDepth_642_);
lean_ctor_set(v___x_648_, 6, v_customCanUnfoldPredicate_x3f_643_);
lean_ctor_set_uint8(v___x_648_, sizeof(void*)*7, v_trackZetaDelta_637_);
lean_ctor_set_uint8(v___x_648_, sizeof(void*)*7 + 1, v_univApprox_644_);
lean_ctor_set_uint8(v___x_648_, sizeof(void*)*7 + 2, v_inTypeClassResolution_645_);
lean_ctor_set_uint8(v___x_648_, sizeof(void*)*7 + 3, v_cacheInferType_646_);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_g_606_, v_e_607_, v_cfg_608_, v___x_609_, v___x_648_, v___y_615_, v___y_616_, v___y_617_);
v___x_649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_649_, 0, _res.v0);
}
lean_dec_ref_known(v___x_648_, 7);
v___y_624_ = v___x_649_;
goto v___jp_623_;
}
else
{
lean_object* v___x_650_; 
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_g_606_, v_e_607_, v_cfg_608_, v___x_609_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v___x_650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_650_, 0, _res.v0);
}
v___y_624_ = v___x_650_;
goto v___jp_623_;
}
}
else
{
lean_object* v___x_651_; lean_object* v___x_652_; uint8_t v___x_653_; lean_object* v___y_655_; lean_object* v___y_656_; lean_object* v_a_657_; lean_object* v___y_671_; lean_object* v___y_672_; lean_object* v_a_673_; uint8_t v___y_676_; lean_object* v___y_677_; lean_object* v___y_678_; lean_object* v___y_679_; lean_object* v___y_694_; lean_object* v___y_695_; lean_object* v_a_696_; lean_object* v___y_707_; lean_object* v___y_708_; lean_object* v_a_709_; uint8_t v___y_712_; lean_object* v___y_713_; lean_object* v___y_714_; lean_object* v___y_715_; 
v___x_651_ = ((lean_object*)(l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__1___closed__1));
lean_inc(v___x_610_);
v___x_652_ = l_Lean_Name_append(v___x_651_, v___x_610_);
v___x_653_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_621_, v_options_620_, v___x_652_);
lean_dec(v___x_652_);
if (v___x_653_ == 0)
{
lean_object* v___x_772_; uint8_t v___x_773_; lean_object* v___y_775_; 
v___x_772_ = l_Lean_trace_profiler;
v___x_773_ = l_Lean_Option_get___at___00Lean_Meta_SolveByElim_applyTactics_spec__1(v_options_620_, v___x_772_);
if (v___x_773_ == 0)
{
lean_object* v___x_784_; uint8_t v_transparency_785_; uint8_t v___x_786_; 
lean_dec_ref(v___f_613_);
lean_dec_ref(v___x_612_);
lean_dec(v___x_610_);
v___x_784_ = l_Lean_Meta_Context_config(v___y_614_);
v_transparency_785_ = lean_ctor_get_uint8(v___x_784_, 9);
lean_dec_ref(v___x_784_);
v___x_786_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_785_, v_transparency_605_);
if (v___x_786_ == 0)
{
lean_object* v_keyedConfig_787_; uint8_t v_trackZetaDelta_788_; lean_object* v_zetaDeltaSet_789_; lean_object* v_lctx_790_; lean_object* v_localInstances_791_; lean_object* v_defEqCtx_x3f_792_; lean_object* v_synthPendingDepth_793_; lean_object* v_customCanUnfoldPredicate_x3f_794_; uint8_t v_univApprox_795_; uint8_t v_inTypeClassResolution_796_; uint8_t v_cacheInferType_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; 
v_keyedConfig_787_ = lean_ctor_get(v___y_614_, 0);
v_trackZetaDelta_788_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7);
v_zetaDeltaSet_789_ = lean_ctor_get(v___y_614_, 1);
v_lctx_790_ = lean_ctor_get(v___y_614_, 2);
v_localInstances_791_ = lean_ctor_get(v___y_614_, 3);
v_defEqCtx_x3f_792_ = lean_ctor_get(v___y_614_, 4);
v_synthPendingDepth_793_ = lean_ctor_get(v___y_614_, 5);
v_customCanUnfoldPredicate_x3f_794_ = lean_ctor_get(v___y_614_, 6);
v_univApprox_795_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_796_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7 + 2);
v_cacheInferType_797_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_787_);
v___x_798_ = l_Lean_Meta_ConfigWithKey_setTransparency(v_transparency_605_, v_keyedConfig_787_);
lean_inc(v_customCanUnfoldPredicate_x3f_794_);
lean_inc(v_synthPendingDepth_793_);
lean_inc(v_defEqCtx_x3f_792_);
lean_inc_ref(v_localInstances_791_);
lean_inc_ref(v_lctx_790_);
lean_inc(v_zetaDeltaSet_789_);
v___x_799_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_799_, 0, v___x_798_);
lean_ctor_set(v___x_799_, 1, v_zetaDeltaSet_789_);
lean_ctor_set(v___x_799_, 2, v_lctx_790_);
lean_ctor_set(v___x_799_, 3, v_localInstances_791_);
lean_ctor_set(v___x_799_, 4, v_defEqCtx_x3f_792_);
lean_ctor_set(v___x_799_, 5, v_synthPendingDepth_793_);
lean_ctor_set(v___x_799_, 6, v_customCanUnfoldPredicate_x3f_794_);
lean_ctor_set_uint8(v___x_799_, sizeof(void*)*7, v_trackZetaDelta_788_);
lean_ctor_set_uint8(v___x_799_, sizeof(void*)*7 + 1, v_univApprox_795_);
lean_ctor_set_uint8(v___x_799_, sizeof(void*)*7 + 2, v_inTypeClassResolution_796_);
lean_ctor_set_uint8(v___x_799_, sizeof(void*)*7 + 3, v_cacheInferType_797_);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_g_606_, v_e_607_, v_cfg_608_, v___x_609_, v___x_799_, v___y_615_, v___y_616_, v___y_617_);
v___x_800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_800_, 0, _res.v0);
}
lean_dec_ref_known(v___x_799_, 7);
v___y_775_ = v___x_800_;
goto v___jp_774_;
}
else
{
lean_object* v___x_801_; 
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_g_606_, v_e_607_, v_cfg_608_, v___x_609_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v___x_801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_801_, 0, _res.v0);
}
v___y_775_ = v___x_801_;
goto v___jp_774_;
}
}
else
{
goto v___jp_729_;
}
v___jp_774_:
{
if (lean_ptr_tag(v___y_775_) == 0)
{
lean_object* v_a_776_; lean_object* v___x_777_; lean_object* v___y_778_; uint8_t v___y_779_; 
v_a_776_ = lean_ctor_get(v___y_775_, 0);
lean_inc(v_a_776_);
lean_dec_ref_known(v___y_775_, 1);
v___x_777_ = lean_box(0);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__3(v___x_773_, v_hasTrace_622_, v_a_776_, v___x_777_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v___y_778_ = _res.v0;
v___y_779_ = _res.v1;
}
lean_dec_ref(v___y_614_);
if (v___y_779_ == 0)
{
lean_object* v___x_780_; uint8_t v_tag_781_; 
v___x_780_ = l_List_reverse___redArg(v___y_778_);
v_tag_781_ = 0;
struct lean_results_1 _res = {v___x_780_, v_tag_781_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_778_, v___y_779_};
return _res;
}
}
else
{
lean_object* v_a_782_; uint8_t v_tag_783_; 
lean_dec_ref(v___y_614_);
v_a_782_ = lean_ctor_get(v___y_775_, 0);
lean_inc(v_a_782_);
lean_dec_ref_known(v___y_775_, 1);
v_tag_783_ = 1;
struct lean_results_1 _res = {v_a_782_, v_tag_783_};
return _res;
}
}
}
else
{
goto v___jp_729_;
}
v___jp_654_:
{
lean_object* v___x_658_; double v___x_659_; double v___x_660_; double v___x_661_; double v___x_662_; double v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___y_668_; uint8_t v___y_669_; 
v___x_658_ = lean_io_mono_nanos_now();
v___x_659_ = lean_float_of_nat(v___y_655_);
lean_dec(v___y_655_);
v___x_660_ = lean_float_of_bits(4741671816366391296ULL);
v___x_661_ = lean_float_div(v___x_659_, v___x_660_);
v___x_662_ = lean_float_of_nat(v___x_658_);
lean_dec(v___x_658_);
v___x_663_ = lean_float_div(v___x_662_, v___x_660_);
v___x_664_ = lean_box_float(v___x_661_);
v___x_665_ = lean_box_float(v___x_663_);
v___x_666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_666_, 0, v___x_664_);
lean_ctor_set(v___x_666_, 1, v___x_665_);
v___x_667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_667_, 0, v_a_657_);
lean_ctor_set(v___x_667_, 1, v___x_666_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2(v___x_610_, v___x_611_, v___x_612_, v_options_620_, v___x_653_, v___y_656_, v___f_613_, v___x_667_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v___y_668_ = _res.v0;
v___y_669_ = _res.v1;
}
lean_dec_ref(v___y_614_);
struct lean_results_1 _res = {v___y_668_, v___y_669_};
return _res;
}
v___jp_670_:
{
lean_object* v___x_674_; 
v___x_674_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_674_, 0, v_a_673_);
v___y_655_ = v___y_671_;
v___y_656_ = v___y_672_;
v_a_657_ = v___x_674_;
goto v___jp_654_;
}
v___jp_675_:
{
if (lean_ptr_tag(v___y_679_) == 0)
{
lean_object* v_a_680_; lean_object* v___x_682_; uint8_t v_isShared_683_; uint8_t v_isSharedCheck_691_; 
v_a_680_ = lean_ctor_get(v___y_679_, 0);
v_isSharedCheck_691_ = !lean_is_exclusive(v___y_679_);
if (v_isSharedCheck_691_ == 0)
{
v___x_682_ = v___y_679_;
v_isShared_683_ = v_isSharedCheck_691_;
goto v_resetjp_681_;
}
else
{
lean_inc(v_a_680_);
lean_dec(v___y_679_);
v___x_682_ = lean_box(0);
v_isShared_683_ = v_isSharedCheck_691_;
goto v_resetjp_681_;
}
v_resetjp_681_:
{
lean_object* v___x_684_; lean_object* v___y_685_; uint8_t v___y_686_; 
v___x_684_ = lean_box(0);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__3(v___y_676_, v_hasTrace_622_, v_a_680_, v___x_684_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v___y_685_ = _res.v0;
v___y_686_ = _res.v1;
}
if (v___y_686_ == 0)
{
lean_object* v___x_687_; lean_object* v___x_689_; 
v___x_687_ = l_List_reverse___redArg(v___y_685_);
if (v_isShared_683_ == 0)
{
lean_ctor_set_tag(v___x_682_, 1);
lean_ctor_set(v___x_682_, 0, v___x_687_);
v___x_689_ = v___x_682_;
goto v_reusejp_688_;
}
else
{
lean_object* v_reuseFailAlloc_690_; 
v_reuseFailAlloc_690_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_690_, 0, v___x_687_);
v___x_689_ = v_reuseFailAlloc_690_;
goto v_reusejp_688_;
}
v_reusejp_688_:
{
v___y_655_ = v___y_677_;
v___y_656_ = v___y_678_;
v_a_657_ = v___x_689_;
goto v___jp_654_;
}
}
else
{
lean_del_object(v___x_682_);
v___y_671_ = v___y_677_;
v___y_672_ = v___y_678_;
v_a_673_ = v___y_685_;
goto v___jp_670_;
}
}
}
else
{
lean_object* v_a_692_; 
v_a_692_ = lean_ctor_get(v___y_679_, 0);
lean_inc(v_a_692_);
lean_dec_ref_known(v___y_679_, 1);
v___y_671_ = v___y_677_;
v___y_672_ = v___y_678_;
v_a_673_ = v_a_692_;
goto v___jp_670_;
}
}
v___jp_693_:
{
lean_object* v___x_697_; double v___x_698_; double v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___y_704_; uint8_t v___y_705_; 
v___x_697_ = lean_io_get_num_heartbeats();
v___x_698_ = lean_float_of_nat(v___y_695_);
lean_dec(v___y_695_);
v___x_699_ = lean_float_of_nat(v___x_697_);
lean_dec(v___x_697_);
v___x_700_ = lean_box_float(v___x_698_);
v___x_701_ = lean_box_float(v___x_699_);
v___x_702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_702_, 0, v___x_700_);
lean_ctor_set(v___x_702_, 1, v___x_701_);
v___x_703_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_703_, 0, v_a_696_);
lean_ctor_set(v___x_703_, 1, v___x_702_);
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2(v___x_610_, v___x_611_, v___x_612_, v_options_620_, v___x_653_, v___y_694_, v___f_613_, v___x_703_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v___y_704_ = _res.v0;
v___y_705_ = _res.v1;
}
lean_dec_ref(v___y_614_);
struct lean_results_1 _res = {v___y_704_, v___y_705_};
return _res;
}
v___jp_706_:
{
lean_object* v___x_710_; 
v___x_710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_710_, 0, v_a_709_);
v___y_694_ = v___y_708_;
v___y_695_ = v___y_707_;
v_a_696_ = v___x_710_;
goto v___jp_693_;
}
v___jp_711_:
{
if (lean_ptr_tag(v___y_715_) == 0)
{
lean_object* v_a_716_; lean_object* v___x_718_; uint8_t v_isShared_719_; uint8_t v_isSharedCheck_727_; 
v_a_716_ = lean_ctor_get(v___y_715_, 0);
v_isSharedCheck_727_ = !lean_is_exclusive(v___y_715_);
if (v_isSharedCheck_727_ == 0)
{
v___x_718_ = v___y_715_;
v_isShared_719_ = v_isSharedCheck_727_;
goto v_resetjp_717_;
}
else
{
lean_inc(v_a_716_);
lean_dec(v___y_715_);
v___x_718_ = lean_box(0);
v_isShared_719_ = v_isSharedCheck_727_;
goto v_resetjp_717_;
}
v_resetjp_717_:
{
lean_object* v___x_720_; lean_object* v___y_721_; uint8_t v___y_722_; 
v___x_720_ = lean_box(0);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__4(v___y_712_, v_a_716_, v___x_720_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v___y_721_ = _res.v0;
v___y_722_ = _res.v1;
}
if (v___y_722_ == 0)
{
lean_object* v___x_723_; lean_object* v___x_725_; 
v___x_723_ = l_List_reverse___redArg(v___y_721_);
if (v_isShared_719_ == 0)
{
lean_ctor_set_tag(v___x_718_, 1);
lean_ctor_set(v___x_718_, 0, v___x_723_);
v___x_725_ = v___x_718_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_726_; 
v_reuseFailAlloc_726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_726_, 0, v___x_723_);
v___x_725_ = v_reuseFailAlloc_726_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
v___y_694_ = v___y_714_;
v___y_695_ = v___y_713_;
v_a_696_ = v___x_725_;
goto v___jp_693_;
}
}
else
{
lean_del_object(v___x_718_);
v___y_707_ = v___y_713_;
v___y_708_ = v___y_714_;
v_a_709_ = v___y_721_;
goto v___jp_706_;
}
}
}
else
{
lean_object* v_a_728_; 
v_a_728_ = lean_ctor_get(v___y_715_, 0);
lean_inc(v_a_728_);
lean_dec_ref_known(v___y_715_, 1);
v___y_707_ = v___y_713_;
v___y_708_ = v___y_714_;
v_a_709_ = v_a_728_;
goto v___jp_706_;
}
}
v___jp_729_:
{
lean_object* v___y_730_; uint8_t v___y_731_; lean_object* v___x_732_; uint8_t v___x_733_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg(v___y_617_);
v___y_730_ = _res.v0;
v___y_731_ = _res.v1;
}
v___x_732_ = l_Lean_trace_profiler_useHeartbeats;
v___x_733_ = l_Lean_Option_get___at___00Lean_Meta_SolveByElim_applyTactics_spec__1(v_options_620_, v___x_732_);
if (v___x_733_ == 0)
{
lean_object* v___x_734_; lean_object* v___x_735_; uint8_t v_transparency_736_; uint8_t v___x_737_; 
v___x_734_ = lean_io_mono_nanos_now();
v___x_735_ = l_Lean_Meta_Context_config(v___y_614_);
v_transparency_736_ = lean_ctor_get_uint8(v___x_735_, 9);
lean_dec_ref(v___x_735_);
v___x_737_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_736_, v_transparency_605_);
if (v___x_737_ == 0)
{
lean_object* v_keyedConfig_738_; uint8_t v_trackZetaDelta_739_; lean_object* v_zetaDeltaSet_740_; lean_object* v_lctx_741_; lean_object* v_localInstances_742_; lean_object* v_defEqCtx_x3f_743_; lean_object* v_synthPendingDepth_744_; lean_object* v_customCanUnfoldPredicate_x3f_745_; uint8_t v_univApprox_746_; uint8_t v_inTypeClassResolution_747_; uint8_t v_cacheInferType_748_; lean_object* v___x_749_; lean_object* v___x_750_; lean_object* v___x_751_; 
v_keyedConfig_738_ = lean_ctor_get(v___y_614_, 0);
v_trackZetaDelta_739_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7);
v_zetaDeltaSet_740_ = lean_ctor_get(v___y_614_, 1);
v_lctx_741_ = lean_ctor_get(v___y_614_, 2);
v_localInstances_742_ = lean_ctor_get(v___y_614_, 3);
v_defEqCtx_x3f_743_ = lean_ctor_get(v___y_614_, 4);
v_synthPendingDepth_744_ = lean_ctor_get(v___y_614_, 5);
v_customCanUnfoldPredicate_x3f_745_ = lean_ctor_get(v___y_614_, 6);
v_univApprox_746_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_747_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7 + 2);
v_cacheInferType_748_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_738_);
v___x_749_ = l_Lean_Meta_ConfigWithKey_setTransparency(v_transparency_605_, v_keyedConfig_738_);
lean_inc(v_customCanUnfoldPredicate_x3f_745_);
lean_inc(v_synthPendingDepth_744_);
lean_inc(v_defEqCtx_x3f_743_);
lean_inc_ref(v_localInstances_742_);
lean_inc_ref(v_lctx_741_);
lean_inc(v_zetaDeltaSet_740_);
v___x_750_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_750_, 0, v___x_749_);
lean_ctor_set(v___x_750_, 1, v_zetaDeltaSet_740_);
lean_ctor_set(v___x_750_, 2, v_lctx_741_);
lean_ctor_set(v___x_750_, 3, v_localInstances_742_);
lean_ctor_set(v___x_750_, 4, v_defEqCtx_x3f_743_);
lean_ctor_set(v___x_750_, 5, v_synthPendingDepth_744_);
lean_ctor_set(v___x_750_, 6, v_customCanUnfoldPredicate_x3f_745_);
lean_ctor_set_uint8(v___x_750_, sizeof(void*)*7, v_trackZetaDelta_739_);
lean_ctor_set_uint8(v___x_750_, sizeof(void*)*7 + 1, v_univApprox_746_);
lean_ctor_set_uint8(v___x_750_, sizeof(void*)*7 + 2, v_inTypeClassResolution_747_);
lean_ctor_set_uint8(v___x_750_, sizeof(void*)*7 + 3, v_cacheInferType_748_);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_g_606_, v_e_607_, v_cfg_608_, v___x_609_, v___x_750_, v___y_615_, v___y_616_, v___y_617_);
v___x_751_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_751_, 0, _res.v0);
}
lean_dec_ref_known(v___x_750_, 7);
v___y_676_ = v___x_733_;
v___y_677_ = v___x_734_;
v___y_678_ = v___y_730_;
v___y_679_ = v___x_751_;
goto v___jp_675_;
}
else
{
lean_object* v___x_752_; 
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_g_606_, v_e_607_, v_cfg_608_, v___x_609_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v___x_752_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_752_, 0, _res.v0);
}
v___y_676_ = v___x_733_;
v___y_677_ = v___x_734_;
v___y_678_ = v___y_730_;
v___y_679_ = v___x_752_;
goto v___jp_675_;
}
}
else
{
lean_object* v___x_753_; lean_object* v___x_754_; uint8_t v_transparency_755_; uint8_t v___x_756_; 
v___x_753_ = lean_io_get_num_heartbeats();
v___x_754_ = l_Lean_Meta_Context_config(v___y_614_);
v_transparency_755_ = lean_ctor_get_uint8(v___x_754_, 9);
lean_dec_ref(v___x_754_);
v___x_756_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_755_, v_transparency_605_);
if (v___x_756_ == 0)
{
lean_object* v_keyedConfig_757_; uint8_t v_trackZetaDelta_758_; lean_object* v_zetaDeltaSet_759_; lean_object* v_lctx_760_; lean_object* v_localInstances_761_; lean_object* v_defEqCtx_x3f_762_; lean_object* v_synthPendingDepth_763_; lean_object* v_customCanUnfoldPredicate_x3f_764_; uint8_t v_univApprox_765_; uint8_t v_inTypeClassResolution_766_; uint8_t v_cacheInferType_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; 
v_keyedConfig_757_ = lean_ctor_get(v___y_614_, 0);
v_trackZetaDelta_758_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7);
v_zetaDeltaSet_759_ = lean_ctor_get(v___y_614_, 1);
v_lctx_760_ = lean_ctor_get(v___y_614_, 2);
v_localInstances_761_ = lean_ctor_get(v___y_614_, 3);
v_defEqCtx_x3f_762_ = lean_ctor_get(v___y_614_, 4);
v_synthPendingDepth_763_ = lean_ctor_get(v___y_614_, 5);
v_customCanUnfoldPredicate_x3f_764_ = lean_ctor_get(v___y_614_, 6);
v_univApprox_765_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_766_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7 + 2);
v_cacheInferType_767_ = lean_ctor_get_uint8(v___y_614_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_757_);
v___x_768_ = l_Lean_Meta_ConfigWithKey_setTransparency(v_transparency_605_, v_keyedConfig_757_);
lean_inc(v_customCanUnfoldPredicate_x3f_764_);
lean_inc(v_synthPendingDepth_763_);
lean_inc(v_defEqCtx_x3f_762_);
lean_inc_ref(v_localInstances_761_);
lean_inc_ref(v_lctx_760_);
lean_inc(v_zetaDeltaSet_759_);
v___x_769_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_769_, 0, v___x_768_);
lean_ctor_set(v___x_769_, 1, v_zetaDeltaSet_759_);
lean_ctor_set(v___x_769_, 2, v_lctx_760_);
lean_ctor_set(v___x_769_, 3, v_localInstances_761_);
lean_ctor_set(v___x_769_, 4, v_defEqCtx_x3f_762_);
lean_ctor_set(v___x_769_, 5, v_synthPendingDepth_763_);
lean_ctor_set(v___x_769_, 6, v_customCanUnfoldPredicate_x3f_764_);
lean_ctor_set_uint8(v___x_769_, sizeof(void*)*7, v_trackZetaDelta_758_);
lean_ctor_set_uint8(v___x_769_, sizeof(void*)*7 + 1, v_univApprox_765_);
lean_ctor_set_uint8(v___x_769_, sizeof(void*)*7 + 2, v_inTypeClassResolution_766_);
lean_ctor_set_uint8(v___x_769_, sizeof(void*)*7 + 3, v_cacheInferType_767_);
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_g_606_, v_e_607_, v_cfg_608_, v___x_609_, v___x_769_, v___y_615_, v___y_616_, v___y_617_);
v___x_770_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_770_, 0, _res.v0);
}
lean_dec_ref_known(v___x_769_, 7);
v___y_712_ = v___x_733_;
v___y_713_ = v___x_753_;
v___y_714_ = v___y_730_;
v___y_715_ = v___x_770_;
goto v___jp_711_;
}
else
{
lean_object* v___x_771_; 
{
struct lean_results_1 _res = l_Lean_MVarId_apply(v_g_606_, v_e_607_, v_cfg_608_, v___x_609_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v___x_771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_771_, 0, _res.v0);
}
v___y_712_ = v___x_733_;
v___y_713_ = v___x_753_;
v___y_714_ = v___y_730_;
v___y_715_ = v___x_771_;
goto v___jp_711_;
}
}
}
}
v___jp_623_:
{
if (lean_ptr_tag(v___y_624_) == 0)
{
lean_object* v_a_625_; lean_object* v___x_626_; lean_object* v___y_627_; uint8_t v___y_628_; 
v_a_625_ = lean_ctor_get(v___y_624_, 0);
lean_inc(v_a_625_);
lean_dec_ref_known(v___y_624_, 1);
v___x_626_ = lean_box(0);
{
struct lean_results_1 _res = l_List_filterAuxM___at___00Lean_Meta_SolveByElim_applyTactics_spec__5(v_hasTrace_622_, v_a_625_, v___x_626_, v___y_614_, v___y_615_, v___y_616_, v___y_617_);
v___y_627_ = _res.v0;
v___y_628_ = _res.v1;
}
lean_dec_ref(v___y_614_);
if (v___y_628_ == 0)
{
lean_object* v___x_629_; uint8_t v_tag_630_; 
v___x_629_ = l_List_reverse___redArg(v___y_627_);
v_tag_630_ = 0;
struct lean_results_1 _res = {v___x_629_, v_tag_630_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_627_, v___y_628_};
return _res;
}
}
else
{
lean_object* v_a_631_; uint8_t v_tag_632_; 
lean_dec_ref(v___y_614_);
v_a_631_ = lean_ctor_get(v___y_624_, 0);
lean_inc(v_a_631_);
lean_dec_ref_known(v___y_624_, 1);
v_tag_632_ = 1;
struct lean_results_1 _res = {v_a_631_, v_tag_632_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__1___boxed(lean_object* v_transparency_802_, lean_object* v_g_803_, lean_object* v_e_804_, lean_object* v_cfg_805_, lean_object* v___x_806_, lean_object* v___x_807_, lean_object* v___x_808_, lean_object* v___x_809_, lean_object* v___f_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_){
_start:
{
uint8_t v_transparency_boxed_816_; uint8_t v___x_12549__boxed_817_; lean_object* v_res_818_; 
v_transparency_boxed_816_ = lean_unbox(v_transparency_802_);
v___x_12549__boxed_817_ = lean_unbox(v___x_808_);
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__1(v_transparency_boxed_816_, v_g_803_, v_e_804_, v_cfg_805_, v___x_806_, v___x_807_, v___x_12549__boxed_817_, v___x_809_, v___f_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_);
v_res_818_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_818_, 0, _res.v0);
}
lean_dec(v___y_814_);
lean_dec_ref(v___y_813_);
lean_dec(v___y_812_);
return v_res_818_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__2(uint8_t v_transparency_820_, lean_object* v_g_821_, lean_object* v_cfg_822_, lean_object* v_e_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_){
_start:
{
lean_object* v___f_829_; lean_object* v___x_830_; lean_object* v___x_831_; uint8_t v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___f_836_; 
lean_inc_ref(v_e_823_);
v___f_829_ = lean_alloc_closure((void*)(l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__0___boxed), 7, 1);
lean_closure_set(v___f_829_, 0, v_e_823_);
v___x_830_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__3_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_));
v___x_831_ = lean_box(0);
v___x_832_ = 1;
v___x_833_ = ((lean_object*)(l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__2___closed__0));
v___x_834_ = lean_box(v_transparency_820_);
v___x_835_ = lean_box(v___x_832_);
v___f_836_ = lean_alloc_closure((void*)(l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__1___boxed), 14, 9);
lean_closure_set(v___f_836_, 0, v___x_834_);
lean_closure_set(v___f_836_, 1, v_g_821_);
lean_closure_set(v___f_836_, 2, v_e_823_);
lean_closure_set(v___f_836_, 3, v_cfg_822_);
lean_closure_set(v___f_836_, 4, v___x_831_);
lean_closure_set(v___f_836_, 5, v___x_830_);
lean_closure_set(v___f_836_, 6, v___x_835_);
lean_closure_set(v___f_836_, 7, v___x_833_);
lean_closure_set(v___f_836_, 8, v___f_829_);
return l_Lean_observing_x3f___at___00Lean_Meta_SolveByElim_applyTactics_spec__6___redArg(v___f_836_, v___y_824_, v___y_825_, v___y_826_, v___y_827_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__2___boxed(lean_object* v_transparency_839_, lean_object* v_g_840_, lean_object* v_cfg_841_, lean_object* v_e_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_){
_start:
{
uint8_t v_transparency_boxed_848_; lean_object* v_res_849_; 
v_transparency_boxed_848_ = lean_unbox(v_transparency_839_);
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__2(v_transparency_boxed_848_, v_g_840_, v_cfg_841_, v_e_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_);
v_res_849_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_849_, 0, _res.v0);
}
lean_dec(v___y_846_);
lean_dec_ref(v___y_845_);
lean_dec(v___y_844_);
lean_dec_ref(v___y_843_);
return v_res_849_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyTactics___redArg(lean_object* v_cfg_850_, uint8_t v_transparency_851_, lean_object* v_lemmas_852_, lean_object* v_g_853_, lean_object* v_a_854_, lean_object* v_a_855_){
_start:
{
lean_object* v___x_857_; lean_object* v___f_858_; lean_object* v___y_859_; uint8_t v___y_860_; 
v___x_857_ = lean_box(v_transparency_851_);
v___f_858_ = lean_alloc_closure((void*)(l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__2___boxed), 9, 3);
lean_closure_set(v___f_858_, 0, v___x_857_);
lean_closure_set(v___f_858_, 1, v_g_853_);
lean_closure_set(v___f_858_, 2, v_cfg_850_);
{
struct lean_results_1 _res = l_Lean_Meta_Iterator_ofList___redArg(v_lemmas_852_, v_a_854_, v_a_855_);
v___y_859_ = _res.v0;
v___y_860_ = _res.v1;
}
if (v___y_860_ == 0)
{
lean_object* v___x_861_; uint8_t v_tag_862_; 
v___x_861_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Iterator_0__Lean_Meta_Iterator_filterMapM___next___boxed), 9, 4);
lean_closure_set(v___x_861_, 0, lean_box(0));
lean_closure_set(v___x_861_, 1, lean_box(0));
lean_closure_set(v___x_861_, 2, v___f_858_);
lean_closure_set(v___x_861_, 3, v___y_859_);
v_tag_862_ = 0;
struct lean_results_1 _res = {v___x_861_, v_tag_862_};
return _res;
}
else
{
uint8_t v_tag_863_; 
lean_dec_ref(v___f_858_);
v_tag_863_ = 1;
struct lean_results_1 _res = {v___y_859_, v_tag_863_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyTactics___redArg___boxed(lean_object* v_cfg_864_, lean_object* v_transparency_865_, lean_object* v_lemmas_866_, lean_object* v_g_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_){
_start:
{
uint8_t v_transparency_boxed_871_; lean_object* v_res_872_; 
v_transparency_boxed_871_ = lean_unbox(v_transparency_865_);
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_applyTactics___redArg(v_cfg_864_, v_transparency_boxed_871_, v_lemmas_866_, v_g_867_, v_a_868_, v_a_869_);
v_res_872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_872_, 0, _res.v0);
}
lean_dec(v_a_869_);
lean_dec(v_a_868_);
return v_res_872_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyTactics(lean_object* v_cfg_873_, uint8_t v_transparency_874_, lean_object* v_lemmas_875_, lean_object* v_g_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_){
_start:
{
return l_Lean_Meta_SolveByElim_applyTactics___redArg(v_cfg_873_, v_transparency_874_, v_lemmas_875_, v_g_876_, v_a_878_, v_a_880_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyTactics___boxed(lean_object* v_cfg_884_, lean_object* v_transparency_885_, lean_object* v_lemmas_886_, lean_object* v_g_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_, lean_object* v_a_891_, lean_object* v_a_892_){
_start:
{
uint8_t v_transparency_boxed_893_; lean_object* v_res_894_; 
v_transparency_boxed_893_ = lean_unbox(v_transparency_885_);
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_applyTactics(v_cfg_884_, v_transparency_boxed_893_, v_lemmas_886_, v_g_887_, v_a_888_, v_a_889_, v_a_890_, v_a_891_);
v_res_894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_894_, 0, _res.v0);
}
lean_dec(v_a_891_);
lean_dec_ref(v_a_890_);
lean_dec(v_a_889_);
lean_dec_ref(v_a_888_);
return v_res_894_;
}
}
LEAN_EXPORT struct lean_results_1 l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__3(lean_object* v_00_u03b1_895_, lean_object* v_x_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_){
_start:
{
return l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__3___redArg(v_x_896_);
}
}
LEAN_EXPORT lean_object* l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__3___boxed(lean_object* v_00_u03b1_904_, lean_object* v_x_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_){
_start:
{
lean_object* v_res_911_; 
{
struct lean_results_1 _res = l_MonadExcept_ofExcept___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__3(v_00_u03b1_904_, v_x_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_);
v_res_911_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_911_, 0, _res.v0);
}
lean_dec(v___y_909_);
lean_dec_ref(v___y_908_);
lean_dec(v___y_907_);
lean_dec_ref(v___y_906_);
lean_dec_ref(v_x_905_);
return v_res_911_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyFirst(lean_object* v_cfg_912_, uint8_t v_transparency_913_, lean_object* v_lemmas_914_, lean_object* v_g_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_){
_start:
{
lean_object* v___y_921_; uint8_t v___y_922_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_applyTactics___redArg(v_cfg_912_, v_transparency_913_, v_lemmas_914_, v_g_915_, v_a_917_, v_a_919_);
v___y_921_ = _res.v0;
v___y_922_ = _res.v1;
}
if (v___y_922_ == 0)
{
return l_Lean_Meta_Iterator_head___redArg(v___y_921_, v_a_916_, v_a_917_, v_a_918_, v_a_919_);
}
else
{
uint8_t v_tag_925_; 
v_tag_925_ = 1;
struct lean_results_1 _res = {v___y_921_, v_tag_925_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyFirst___boxed(lean_object* v_cfg_926_, lean_object* v_transparency_927_, lean_object* v_lemmas_928_, lean_object* v_g_929_, lean_object* v_a_930_, lean_object* v_a_931_, lean_object* v_a_932_, lean_object* v_a_933_, lean_object* v_a_934_){
_start:
{
uint8_t v_transparency_boxed_935_; lean_object* v_res_936_; 
v_transparency_boxed_935_ = lean_unbox(v_transparency_927_);
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_applyFirst(v_cfg_926_, v_transparency_boxed_935_, v_lemmas_928_, v_g_929_, v_a_930_, v_a_931_, v_a_932_, v_a_933_);
v_res_936_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_936_, 0, _res.v0);
}
lean_dec(v_a_933_);
lean_dec_ref(v_a_932_);
lean_dec(v_a_931_);
lean_dec_ref(v_a_930_);
return v_res_936_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_instCoeBacktrackConfig___lam__0(lean_object* v_x_937_){
_start:
{
lean_object* v_toApplyRulesConfig_938_; lean_object* v_toBacktrackConfig_939_; 
v_toApplyRulesConfig_938_ = lean_ctor_get(v_x_937_, 0);
v_toBacktrackConfig_939_ = lean_ctor_get(v_toApplyRulesConfig_938_, 0);
lean_inc_ref(v_toBacktrackConfig_939_);
return v_toBacktrackConfig_939_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_instCoeBacktrackConfig___lam__0___boxed(lean_object* v_x_940_){
_start:
{
lean_object* v_res_941_; 
v_res_941_ = l_Lean_Meta_SolveByElim_SolveByElimConfig_instCoeBacktrackConfig___lam__0(v_x_940_);
lean_dec_ref(v_x_940_);
return v_res_941_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_accept___lam__0(lean_object* v_test_944_, lean_object* v_discharge_945_, lean_object* v_g_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_){
_start:
{
lean_object* v___x_952_; 
lean_inc(v___y_950_);
lean_inc_ref(v___y_949_);
lean_inc(v___y_948_);
lean_inc_ref(v___y_947_);
lean_inc(v_g_946_);
v___x_952_ = lean_apply_6(v_test_944_, v_g_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_, lean_box(0));
if (lean_ptr_tag(v___x_952_) == 0)
{
lean_object* v_a_953_; uint8_t v___x_954_; 
v_a_953_ = lean_ctor_get(v___x_952_, 0);
lean_inc(v_a_953_);
lean_dec_ref_known(v___x_952_, 1);
v___x_954_ = lean_unbox(v_a_953_);
lean_dec(v_a_953_);
if (v___x_954_ == 0)
{
lean_object* v___x_955_; 
lean_inc(v___y_950_);
lean_inc_ref(v___y_949_);
lean_inc(v___y_948_);
lean_inc_ref(v___y_947_);
v___x_955_ = lean_apply_6(v_discharge_945_, v_g_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_955_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_955_);
lean_dec_ref(v___x_955_);
return _res;
}
else
{
lean_object* v___x_956_; uint8_t v_tag_957_; 
lean_dec(v_g_946_);
lean_dec_ref(v_discharge_945_);
v___x_956_ = lean_box(0);
v_tag_957_ = 0;
struct lean_results_1 _res = {v___x_956_, v_tag_957_};
return _res;
}
}
else
{
lean_object* v_a_958_; uint8_t v_tag_959_; 
lean_dec(v_g_946_);
lean_dec_ref(v_discharge_945_);
v_a_958_ = lean_ctor_get(v___x_952_, 0);
lean_inc(v_a_958_);
lean_dec_ref_known(v___x_952_, 1);
v_tag_959_ = 1;
struct lean_results_1 _res = {v_a_958_, v_tag_959_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_accept___lam__0___boxed(lean_object* v_test_960_, lean_object* v_discharge_961_, lean_object* v_g_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_, lean_object* v___y_967_){
_start:
{
lean_object* v_res_968_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_SolveByElimConfig_accept___lam__0(v_test_960_, v_discharge_961_, v_g_962_, v___y_963_, v___y_964_, v___y_965_, v___y_966_);
v_res_968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_968_, 0, _res.v0);
}
lean_dec(v___y_966_);
lean_dec_ref(v___y_965_);
lean_dec(v___y_964_);
lean_dec_ref(v___y_963_);
return v_res_968_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_accept(lean_object* v_cfg_969_, lean_object* v_test_970_){
_start:
{
lean_object* v_toApplyRulesConfig_971_; lean_object* v_toBacktrackConfig_972_; uint8_t v_backtracking_973_; uint8_t v_intro_974_; uint8_t v_constructor_975_; uint8_t v_suggestions_976_; lean_object* v___x_978_; uint8_t v_isShared_979_; uint8_t v_isSharedCheck_1008_; 
v_toApplyRulesConfig_971_ = lean_ctor_get(v_cfg_969_, 0);
lean_inc_ref(v_toApplyRulesConfig_971_);
v_toBacktrackConfig_972_ = lean_ctor_get(v_toApplyRulesConfig_971_, 0);
lean_inc_ref(v_toBacktrackConfig_972_);
v_backtracking_973_ = lean_ctor_get_uint8(v_cfg_969_, sizeof(void*)*1);
v_intro_974_ = lean_ctor_get_uint8(v_cfg_969_, sizeof(void*)*1 + 1);
v_constructor_975_ = lean_ctor_get_uint8(v_cfg_969_, sizeof(void*)*1 + 2);
v_suggestions_976_ = lean_ctor_get_uint8(v_cfg_969_, sizeof(void*)*1 + 3);
v_isSharedCheck_1008_ = !lean_is_exclusive(v_cfg_969_);
if (v_isSharedCheck_1008_ == 0)
{
lean_object* v_unused_1009_; 
v_unused_1009_ = lean_ctor_get(v_cfg_969_, 0);
lean_dec(v_unused_1009_);
v___x_978_ = v_cfg_969_;
v_isShared_979_ = v_isSharedCheck_1008_;
goto v_resetjp_977_;
}
else
{
lean_dec(v_cfg_969_);
v___x_978_ = lean_box(0);
v_isShared_979_ = v_isSharedCheck_1008_;
goto v_resetjp_977_;
}
v_resetjp_977_:
{
lean_object* v_toApplyConfig_980_; uint8_t v_transparency_981_; uint8_t v_symm_982_; uint8_t v_exfalso_983_; lean_object* v___x_985_; uint8_t v_isShared_986_; uint8_t v_isSharedCheck_1006_; 
v_toApplyConfig_980_ = lean_ctor_get(v_toApplyRulesConfig_971_, 1);
v_transparency_981_ = lean_ctor_get_uint8(v_toApplyRulesConfig_971_, sizeof(void*)*2);
v_symm_982_ = lean_ctor_get_uint8(v_toApplyRulesConfig_971_, sizeof(void*)*2 + 1);
v_exfalso_983_ = lean_ctor_get_uint8(v_toApplyRulesConfig_971_, sizeof(void*)*2 + 2);
v_isSharedCheck_1006_ = !lean_is_exclusive(v_toApplyRulesConfig_971_);
if (v_isSharedCheck_1006_ == 0)
{
lean_object* v_unused_1007_; 
v_unused_1007_ = lean_ctor_get(v_toApplyRulesConfig_971_, 0);
lean_dec(v_unused_1007_);
v___x_985_ = v_toApplyRulesConfig_971_;
v_isShared_986_ = v_isSharedCheck_1006_;
goto v_resetjp_984_;
}
else
{
lean_inc(v_toApplyConfig_980_);
lean_dec(v_toApplyRulesConfig_971_);
v___x_985_ = lean_box(0);
v_isShared_986_ = v_isSharedCheck_1006_;
goto v_resetjp_984_;
}
v_resetjp_984_:
{
lean_object* v_maxDepth_987_; lean_object* v_proc_988_; lean_object* v_suspend_989_; lean_object* v_discharge_990_; uint8_t v_commitIndependentGoals_991_; lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_1005_; 
v_maxDepth_987_ = lean_ctor_get(v_toBacktrackConfig_972_, 0);
v_proc_988_ = lean_ctor_get(v_toBacktrackConfig_972_, 1);
v_suspend_989_ = lean_ctor_get(v_toBacktrackConfig_972_, 2);
v_discharge_990_ = lean_ctor_get(v_toBacktrackConfig_972_, 3);
v_commitIndependentGoals_991_ = lean_ctor_get_uint8(v_toBacktrackConfig_972_, sizeof(void*)*4);
v_isSharedCheck_1005_ = !lean_is_exclusive(v_toBacktrackConfig_972_);
if (v_isSharedCheck_1005_ == 0)
{
v___x_993_ = v_toBacktrackConfig_972_;
v_isShared_994_ = v_isSharedCheck_1005_;
goto v_resetjp_992_;
}
else
{
lean_inc(v_discharge_990_);
lean_inc(v_suspend_989_);
lean_inc(v_proc_988_);
lean_inc(v_maxDepth_987_);
lean_dec(v_toBacktrackConfig_972_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_1005_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
lean_object* v___f_995_; lean_object* v___x_997_; 
v___f_995_ = lean_alloc_closure((void*)(l_Lean_Meta_SolveByElim_SolveByElimConfig_accept___lam__0___boxed), 8, 2);
lean_closure_set(v___f_995_, 0, v_test_970_);
lean_closure_set(v___f_995_, 1, v_discharge_990_);
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 3, v___f_995_);
v___x_997_ = v___x_993_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_1004_; 
v_reuseFailAlloc_1004_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1004_, 0, v_maxDepth_987_);
lean_ctor_set(v_reuseFailAlloc_1004_, 1, v_proc_988_);
lean_ctor_set(v_reuseFailAlloc_1004_, 2, v_suspend_989_);
lean_ctor_set(v_reuseFailAlloc_1004_, 3, v___f_995_);
lean_ctor_set_uint8(v_reuseFailAlloc_1004_, sizeof(void*)*4, v_commitIndependentGoals_991_);
v___x_997_ = v_reuseFailAlloc_1004_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
lean_object* v___x_999_; 
if (v_isShared_986_ == 0)
{
lean_ctor_set(v___x_985_, 0, v___x_997_);
v___x_999_ = v___x_985_;
goto v_reusejp_998_;
}
else
{
lean_object* v_reuseFailAlloc_1003_; 
v_reuseFailAlloc_1003_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_1003_, 0, v___x_997_);
lean_ctor_set(v_reuseFailAlloc_1003_, 1, v_toApplyConfig_980_);
lean_ctor_set_uint8(v_reuseFailAlloc_1003_, sizeof(void*)*2, v_transparency_981_);
lean_ctor_set_uint8(v_reuseFailAlloc_1003_, sizeof(void*)*2 + 1, v_symm_982_);
lean_ctor_set_uint8(v_reuseFailAlloc_1003_, sizeof(void*)*2 + 2, v_exfalso_983_);
v___x_999_ = v_reuseFailAlloc_1003_;
goto v_reusejp_998_;
}
v_reusejp_998_:
{
lean_object* v___x_1001_; 
if (v_isShared_979_ == 0)
{
lean_ctor_set(v___x_978_, 0, v___x_999_);
v___x_1001_ = v___x_978_;
goto v_reusejp_1000_;
}
else
{
lean_object* v_reuseFailAlloc_1002_; 
v_reuseFailAlloc_1002_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v_reuseFailAlloc_1002_, 0, v___x_999_);
lean_ctor_set_uint8(v_reuseFailAlloc_1002_, sizeof(void*)*1, v_backtracking_973_);
lean_ctor_set_uint8(v_reuseFailAlloc_1002_, sizeof(void*)*1 + 1, v_intro_974_);
lean_ctor_set_uint8(v_reuseFailAlloc_1002_, sizeof(void*)*1 + 2, v_constructor_975_);
lean_ctor_set_uint8(v_reuseFailAlloc_1002_, sizeof(void*)*1 + 3, v_suggestions_976_);
v___x_1001_ = v_reuseFailAlloc_1002_;
goto v_reusejp_1000_;
}
v_reusejp_1000_:
{
return v___x_1001_;
}
}
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_mainGoalProc___lam__0(lean_object* v_proc_1010_, lean_object* v_proc_1011_, lean_object* v_orig_1012_, lean_object* v_goals_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_){
_start:
{
if (!lean_is_scalar(v_goals_1013_))
{
lean_object* v_head_1020_; lean_object* v_tail_1021_; lean_object* v___x_1022_; 
v_head_1020_ = lean_ctor_get(v_goals_1013_, 0);
v_tail_1021_ = lean_ctor_get(v_goals_1013_, 1);
lean_inc(v___y_1017_);
lean_inc_ref(v___y_1016_);
lean_inc(v___y_1015_);
lean_inc_ref(v___y_1014_);
lean_inc(v_head_1020_);
v___x_1022_ = lean_apply_6(v_proc_1011_, v_head_1020_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, lean_box(0));
if (lean_ptr_tag(v___x_1022_) == 0)
{
lean_object* v_a_1023_; lean_object* v___x_1025_; uint8_t v_isShared_1026_; uint8_t v_isSharedCheck_1032_; 
lean_inc(v_tail_1021_);
lean_dec_ref_known(v_goals_1013_, 2);
lean_dec(v_orig_1012_);
lean_dec_ref(v_proc_1010_);
v_a_1023_ = lean_ctor_get(v___x_1022_, 0);
v_isSharedCheck_1032_ = !lean_is_exclusive(v___x_1022_);
if (v_isSharedCheck_1032_ == 0)
{
v___x_1025_ = v___x_1022_;
v_isShared_1026_ = v_isSharedCheck_1032_;
goto v_resetjp_1024_;
}
else
{
lean_inc(v_a_1023_);
lean_dec(v___x_1022_);
v___x_1025_ = lean_box(0);
v_isShared_1026_ = v_isSharedCheck_1032_;
goto v_resetjp_1024_;
}
v_resetjp_1024_:
{
lean_object* v___x_1027_; lean_object* v___x_1029_; 
v___x_1027_ = l_List_appendTR___redArg(v_a_1023_, v_tail_1021_);
if (v_isShared_1026_ == 0)
{
lean_ctor_set_tag(v___x_1025_, 1);
lean_ctor_set(v___x_1025_, 0, v___x_1027_);
v___x_1029_ = v___x_1025_;
goto v_reusejp_1028_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v___x_1027_);
v___x_1029_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1028_;
}
v_reusejp_1028_:
{
uint8_t v_tag_1030_; 
v_tag_1030_ = 0;
struct lean_results_1 _res = {v___x_1029_, v_tag_1030_};
return _res;
}
}
}
else
{
lean_object* v_a_1033_; uint8_t v___x_1034_; 
v_a_1033_ = lean_ctor_get(v___x_1022_, 0);
lean_inc(v_a_1033_);
lean_dec_ref_known(v___x_1022_, 1);
v___x_1034_ = l_Lean_Exception_isInterrupt(v_a_1033_);
if (v___x_1034_ == 0)
{
uint8_t v___x_1035_; 
lean_inc(v_a_1033_);
v___x_1035_ = l_Lean_Exception_isRuntime(v_a_1033_);
if (v___x_1035_ == 0)
{
lean_object* v___x_1036_; 
lean_dec(v_a_1033_);
lean_inc(v___y_1017_);
lean_inc_ref(v___y_1016_);
lean_inc(v___y_1015_);
lean_inc_ref(v___y_1014_);
v___x_1036_ = lean_apply_7(v_proc_1010_, v_orig_1012_, v_goals_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1036_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1036_);
lean_dec_ref(v___x_1036_);
return _res;
}
else
{
uint8_t v_tag_1037_; 
lean_dec_ref_known(v_goals_1013_, 2);
lean_dec(v_orig_1012_);
lean_dec_ref(v_proc_1010_);
v_tag_1037_ = 1;
struct lean_results_1 _res = {v_a_1033_, v_tag_1037_};
return _res;
}
}
else
{
uint8_t v_tag_1038_; 
lean_dec_ref_known(v_goals_1013_, 2);
lean_dec(v_orig_1012_);
lean_dec_ref(v_proc_1010_);
v_tag_1038_ = 1;
struct lean_results_1 _res = {v_a_1033_, v_tag_1038_};
return _res;
}
}
}
else
{
lean_object* v___x_1019_; 
lean_dec_ref(v_proc_1011_);
lean_inc(v___y_1017_);
lean_inc_ref(v___y_1016_);
lean_inc(v___y_1015_);
lean_inc_ref(v___y_1014_);
v___x_1019_ = lean_apply_7(v_proc_1010_, v_orig_1012_, v_goals_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1019_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1019_);
lean_dec_ref(v___x_1019_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_mainGoalProc___lam__0___boxed(lean_object* v_proc_1039_, lean_object* v_proc_1040_, lean_object* v_orig_1041_, lean_object* v_goals_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_){
_start:
{
lean_object* v_res_1048_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_SolveByElimConfig_mainGoalProc___lam__0(v_proc_1039_, v_proc_1040_, v_orig_1041_, v_goals_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_);
v_res_1048_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1048_, 0, _res.v0);
}
lean_dec(v___y_1046_);
lean_dec_ref(v___y_1045_);
lean_dec(v___y_1044_);
lean_dec_ref(v___y_1043_);
return v_res_1048_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_mainGoalProc(lean_object* v_cfg_1049_, lean_object* v_proc_1050_){
_start:
{
lean_object* v_toApplyRulesConfig_1051_; lean_object* v_toBacktrackConfig_1052_; uint8_t v_backtracking_1053_; uint8_t v_intro_1054_; uint8_t v_constructor_1055_; uint8_t v_suggestions_1056_; lean_object* v___x_1058_; uint8_t v_isShared_1059_; uint8_t v_isSharedCheck_1088_; 
v_toApplyRulesConfig_1051_ = lean_ctor_get(v_cfg_1049_, 0);
lean_inc_ref(v_toApplyRulesConfig_1051_);
v_toBacktrackConfig_1052_ = lean_ctor_get(v_toApplyRulesConfig_1051_, 0);
lean_inc_ref(v_toBacktrackConfig_1052_);
v_backtracking_1053_ = lean_ctor_get_uint8(v_cfg_1049_, sizeof(void*)*1);
v_intro_1054_ = lean_ctor_get_uint8(v_cfg_1049_, sizeof(void*)*1 + 1);
v_constructor_1055_ = lean_ctor_get_uint8(v_cfg_1049_, sizeof(void*)*1 + 2);
v_suggestions_1056_ = lean_ctor_get_uint8(v_cfg_1049_, sizeof(void*)*1 + 3);
v_isSharedCheck_1088_ = !lean_is_exclusive(v_cfg_1049_);
if (v_isSharedCheck_1088_ == 0)
{
lean_object* v_unused_1089_; 
v_unused_1089_ = lean_ctor_get(v_cfg_1049_, 0);
lean_dec(v_unused_1089_);
v___x_1058_ = v_cfg_1049_;
v_isShared_1059_ = v_isSharedCheck_1088_;
goto v_resetjp_1057_;
}
else
{
lean_dec(v_cfg_1049_);
v___x_1058_ = lean_box(0);
v_isShared_1059_ = v_isSharedCheck_1088_;
goto v_resetjp_1057_;
}
v_resetjp_1057_:
{
lean_object* v_toApplyConfig_1060_; uint8_t v_transparency_1061_; uint8_t v_symm_1062_; uint8_t v_exfalso_1063_; lean_object* v___x_1065_; uint8_t v_isShared_1066_; uint8_t v_isSharedCheck_1086_; 
v_toApplyConfig_1060_ = lean_ctor_get(v_toApplyRulesConfig_1051_, 1);
v_transparency_1061_ = lean_ctor_get_uint8(v_toApplyRulesConfig_1051_, sizeof(void*)*2);
v_symm_1062_ = lean_ctor_get_uint8(v_toApplyRulesConfig_1051_, sizeof(void*)*2 + 1);
v_exfalso_1063_ = lean_ctor_get_uint8(v_toApplyRulesConfig_1051_, sizeof(void*)*2 + 2);
v_isSharedCheck_1086_ = !lean_is_exclusive(v_toApplyRulesConfig_1051_);
if (v_isSharedCheck_1086_ == 0)
{
lean_object* v_unused_1087_; 
v_unused_1087_ = lean_ctor_get(v_toApplyRulesConfig_1051_, 0);
lean_dec(v_unused_1087_);
v___x_1065_ = v_toApplyRulesConfig_1051_;
v_isShared_1066_ = v_isSharedCheck_1086_;
goto v_resetjp_1064_;
}
else
{
lean_inc(v_toApplyConfig_1060_);
lean_dec(v_toApplyRulesConfig_1051_);
v___x_1065_ = lean_box(0);
v_isShared_1066_ = v_isSharedCheck_1086_;
goto v_resetjp_1064_;
}
v_resetjp_1064_:
{
lean_object* v_maxDepth_1067_; lean_object* v_proc_1068_; lean_object* v_suspend_1069_; lean_object* v_discharge_1070_; uint8_t v_commitIndependentGoals_1071_; lean_object* v___x_1073_; uint8_t v_isShared_1074_; uint8_t v_isSharedCheck_1085_; 
v_maxDepth_1067_ = lean_ctor_get(v_toBacktrackConfig_1052_, 0);
v_proc_1068_ = lean_ctor_get(v_toBacktrackConfig_1052_, 1);
v_suspend_1069_ = lean_ctor_get(v_toBacktrackConfig_1052_, 2);
v_discharge_1070_ = lean_ctor_get(v_toBacktrackConfig_1052_, 3);
v_commitIndependentGoals_1071_ = lean_ctor_get_uint8(v_toBacktrackConfig_1052_, sizeof(void*)*4);
v_isSharedCheck_1085_ = !lean_is_exclusive(v_toBacktrackConfig_1052_);
if (v_isSharedCheck_1085_ == 0)
{
v___x_1073_ = v_toBacktrackConfig_1052_;
v_isShared_1074_ = v_isSharedCheck_1085_;
goto v_resetjp_1072_;
}
else
{
lean_inc(v_discharge_1070_);
lean_inc(v_suspend_1069_);
lean_inc(v_proc_1068_);
lean_inc(v_maxDepth_1067_);
lean_dec(v_toBacktrackConfig_1052_);
v___x_1073_ = lean_box(0);
v_isShared_1074_ = v_isSharedCheck_1085_;
goto v_resetjp_1072_;
}
v_resetjp_1072_:
{
lean_object* v___f_1075_; lean_object* v___x_1077_; 
v___f_1075_ = lean_alloc_closure((void*)(l_Lean_Meta_SolveByElim_SolveByElimConfig_mainGoalProc___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1075_, 0, v_proc_1068_);
lean_closure_set(v___f_1075_, 1, v_proc_1050_);
if (v_isShared_1074_ == 0)
{
lean_ctor_set(v___x_1073_, 1, v___f_1075_);
v___x_1077_ = v___x_1073_;
goto v_reusejp_1076_;
}
else
{
lean_object* v_reuseFailAlloc_1084_; 
v_reuseFailAlloc_1084_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1084_, 0, v_maxDepth_1067_);
lean_ctor_set(v_reuseFailAlloc_1084_, 1, v___f_1075_);
lean_ctor_set(v_reuseFailAlloc_1084_, 2, v_suspend_1069_);
lean_ctor_set(v_reuseFailAlloc_1084_, 3, v_discharge_1070_);
lean_ctor_set_uint8(v_reuseFailAlloc_1084_, sizeof(void*)*4, v_commitIndependentGoals_1071_);
v___x_1077_ = v_reuseFailAlloc_1084_;
goto v_reusejp_1076_;
}
v_reusejp_1076_:
{
lean_object* v___x_1079_; 
if (v_isShared_1066_ == 0)
{
lean_ctor_set(v___x_1065_, 0, v___x_1077_);
v___x_1079_ = v___x_1065_;
goto v_reusejp_1078_;
}
else
{
lean_object* v_reuseFailAlloc_1083_; 
v_reuseFailAlloc_1083_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_1083_, 0, v___x_1077_);
lean_ctor_set(v_reuseFailAlloc_1083_, 1, v_toApplyConfig_1060_);
lean_ctor_set_uint8(v_reuseFailAlloc_1083_, sizeof(void*)*2, v_transparency_1061_);
lean_ctor_set_uint8(v_reuseFailAlloc_1083_, sizeof(void*)*2 + 1, v_symm_1062_);
lean_ctor_set_uint8(v_reuseFailAlloc_1083_, sizeof(void*)*2 + 2, v_exfalso_1063_);
v___x_1079_ = v_reuseFailAlloc_1083_;
goto v_reusejp_1078_;
}
v_reusejp_1078_:
{
lean_object* v___x_1081_; 
if (v_isShared_1059_ == 0)
{
lean_ctor_set(v___x_1058_, 0, v___x_1079_);
v___x_1081_ = v___x_1058_;
goto v_reusejp_1080_;
}
else
{
lean_object* v_reuseFailAlloc_1082_; 
v_reuseFailAlloc_1082_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v_reuseFailAlloc_1082_, 0, v___x_1079_);
lean_ctor_set_uint8(v_reuseFailAlloc_1082_, sizeof(void*)*1, v_backtracking_1053_);
lean_ctor_set_uint8(v_reuseFailAlloc_1082_, sizeof(void*)*1 + 1, v_intro_1054_);
lean_ctor_set_uint8(v_reuseFailAlloc_1082_, sizeof(void*)*1 + 2, v_constructor_1055_);
lean_ctor_set_uint8(v_reuseFailAlloc_1082_, sizeof(void*)*1 + 3, v_suggestions_1056_);
v___x_1081_ = v_reuseFailAlloc_1082_;
goto v_reusejp_1080_;
}
v_reusejp_1080_:
{
return v___x_1081_;
}
}
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_intros___lam__0(lean_object* v_g_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_){
_start:
{
uint8_t v___x_1096_; lean_object* v___y_1097_; uint8_t v___y_1098_; 
v___x_1096_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_g_1090_, v___x_1096_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_);
v___y_1097_ = _res.v0;
v___y_1098_ = _res.v1;
}
if (v___y_1098_ == 0)
{
lean_object* v_snd_1099_; lean_object* v___x_1101_; uint8_t v_isShared_1102_; uint8_t v_isSharedCheck_1108_; 
v_snd_1099_ = lean_ctor_get(v___y_1097_, 1);
v_isSharedCheck_1108_ = !lean_is_exclusive(v___y_1097_);
if (v_isSharedCheck_1108_ == 0)
{
lean_object* v_unused_1109_; 
v_unused_1109_ = lean_ctor_get(v___y_1097_, 0);
lean_dec(v_unused_1109_);
v___x_1101_ = v___y_1097_;
v_isShared_1102_ = v_isSharedCheck_1108_;
goto v_resetjp_1100_;
}
else
{
lean_inc(v_snd_1099_);
lean_dec(v___y_1097_);
v___x_1101_ = lean_box(0);
v_isShared_1102_ = v_isSharedCheck_1108_;
goto v_resetjp_1100_;
}
v_resetjp_1100_:
{
lean_object* v___x_1103_; lean_object* v___x_1105_; 
v___x_1103_ = lean_box(0);
if (v_isShared_1102_ == 0)
{
lean_ctor_set_tag(v___x_1101_, 1);
lean_ctor_set(v___x_1101_, 1, v___x_1103_);
lean_ctor_set(v___x_1101_, 0, v_snd_1099_);
v___x_1105_ = v___x_1101_;
goto v_reusejp_1104_;
}
else
{
lean_object* v_reuseFailAlloc_1107_; 
v_reuseFailAlloc_1107_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1107_, 0, v_snd_1099_);
lean_ctor_set(v_reuseFailAlloc_1107_, 1, v___x_1103_);
v___x_1105_ = v_reuseFailAlloc_1107_;
goto v_reusejp_1104_;
}
v_reusejp_1104_:
{
uint8_t v_tag_1106_; 
v_tag_1106_ = 0;
struct lean_results_1 _res = {v___x_1105_, v_tag_1106_};
return _res;
}
}
}
else
{
uint8_t v_tag_1110_; 
v_tag_1110_ = 1;
struct lean_results_1 _res = {v___y_1097_, v_tag_1110_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_intros___lam__0___boxed(lean_object* v_g_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_){
_start:
{
lean_object* v_res_1117_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_SolveByElimConfig_intros___lam__0(v_g_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_);
v_res_1117_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1117_, 0, _res.v0);
}
lean_dec(v___y_1115_);
lean_dec_ref(v___y_1114_);
lean_dec(v___y_1113_);
lean_dec_ref(v___y_1112_);
return v_res_1117_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_intros(lean_object* v_cfg_1119_){
_start:
{
lean_object* v___f_1120_; lean_object* v___x_1121_; 
v___f_1120_ = ((lean_object*)(l_Lean_Meta_SolveByElim_SolveByElimConfig_intros___closed__0));
v___x_1121_ = l_Lean_Meta_SolveByElim_SolveByElimConfig_mainGoalProc(v_cfg_1119_, v___f_1120_);
return v___x_1121_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_1122_, lean_object* v_x_1123_, lean_object* v_x_1124_, lean_object* v_x_1125_){
_start:
{
lean_object* v_ks_1126_; lean_object* v_vs_1127_; lean_object* v___x_1129_; uint8_t v_isShared_1130_; uint8_t v_isSharedCheck_1151_; 
v_ks_1126_ = lean_ctor_get(v_x_1122_, 0);
v_vs_1127_ = lean_ctor_get(v_x_1122_, 1);
v_isSharedCheck_1151_ = !lean_is_exclusive(v_x_1122_);
if (v_isSharedCheck_1151_ == 0)
{
v___x_1129_ = v_x_1122_;
v_isShared_1130_ = v_isSharedCheck_1151_;
goto v_resetjp_1128_;
}
else
{
lean_inc(v_vs_1127_);
lean_inc(v_ks_1126_);
lean_dec(v_x_1122_);
v___x_1129_ = lean_box(0);
v_isShared_1130_ = v_isSharedCheck_1151_;
goto v_resetjp_1128_;
}
v_resetjp_1128_:
{
lean_object* v___x_1131_; uint8_t v___x_1132_; 
v___x_1131_ = lean_array_get_size(v_ks_1126_);
v___x_1132_ = lean_nat_dec_lt(v_x_1123_, v___x_1131_);
if (v___x_1132_ == 0)
{
lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1136_; 
lean_dec(v_x_1123_);
v___x_1133_ = lean_array_push(v_ks_1126_, v_x_1124_);
v___x_1134_ = lean_array_push(v_vs_1127_, v_x_1125_);
if (v_isShared_1130_ == 0)
{
lean_ctor_set(v___x_1129_, 1, v___x_1134_);
lean_ctor_set(v___x_1129_, 0, v___x_1133_);
v___x_1136_ = v___x_1129_;
goto v_reusejp_1135_;
}
else
{
lean_object* v_reuseFailAlloc_1137_; 
v_reuseFailAlloc_1137_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1137_, 0, v___x_1133_);
lean_ctor_set(v_reuseFailAlloc_1137_, 1, v___x_1134_);
v___x_1136_ = v_reuseFailAlloc_1137_;
goto v_reusejp_1135_;
}
v_reusejp_1135_:
{
return v___x_1136_;
}
}
else
{
lean_object* v_k_x27_1138_; uint8_t v___x_1139_; 
v_k_x27_1138_ = lean_array_fget_borrowed(v_ks_1126_, v_x_1123_);
v___x_1139_ = l_Lean_instBEqMVarId_beq(v_x_1124_, v_k_x27_1138_);
if (v___x_1139_ == 0)
{
lean_object* v___x_1141_; 
if (v_isShared_1130_ == 0)
{
v___x_1141_ = v___x_1129_;
goto v_reusejp_1140_;
}
else
{
lean_object* v_reuseFailAlloc_1145_; 
v_reuseFailAlloc_1145_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1145_, 0, v_ks_1126_);
lean_ctor_set(v_reuseFailAlloc_1145_, 1, v_vs_1127_);
v___x_1141_ = v_reuseFailAlloc_1145_;
goto v_reusejp_1140_;
}
v_reusejp_1140_:
{
lean_object* v___x_1142_; lean_object* v___x_1143_; 
v___x_1142_ = lean_unsigned_to_nat(1u);
v___x_1143_ = lean_nat_add(v_x_1123_, v___x_1142_);
lean_dec(v_x_1123_);
v_x_1122_ = v___x_1141_;
v_x_1123_ = v___x_1143_;
goto _start;
}
}
else
{
lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1149_; 
v___x_1146_ = lean_array_fset(v_ks_1126_, v_x_1123_, v_x_1124_);
v___x_1147_ = lean_array_fset(v_vs_1127_, v_x_1123_, v_x_1125_);
lean_dec(v_x_1123_);
if (v_isShared_1130_ == 0)
{
lean_ctor_set(v___x_1129_, 1, v___x_1147_);
lean_ctor_set(v___x_1129_, 0, v___x_1146_);
v___x_1149_ = v___x_1129_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1150_; 
v_reuseFailAlloc_1150_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1150_, 0, v___x_1146_);
lean_ctor_set(v_reuseFailAlloc_1150_, 1, v___x_1147_);
v___x_1149_ = v_reuseFailAlloc_1150_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
return v___x_1149_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_n_1152_, lean_object* v_k_1153_, lean_object* v_v_1154_){
_start:
{
lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1155_ = lean_unsigned_to_nat(0u);
v___x_1156_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_n_1152_, v___x_1155_, v_k_1153_, v_v_1154_);
return v___x_1156_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1157_; 
v___x_1157_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_1157_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___redArg(lean_object* v_x_1158_, size_t v_x_1159_, size_t v_x_1160_, lean_object* v_x_1161_, lean_object* v_x_1162_){
_start:
{
if (lean_ptr_tag(v_x_1158_) == 0)
{
lean_object* v_es_1163_; size_t v___x_1164_; size_t v___x_1165_; lean_object* v_j_1166_; lean_object* v___x_1167_; uint8_t v___x_1168_; 
v_es_1163_ = lean_ctor_get(v_x_1158_, 0);
v___x_1164_ = ((size_t)31ULL);
v___x_1165_ = lean_usize_land(v_x_1159_, v___x_1164_);
v_j_1166_ = lean_usize_to_nat(v___x_1165_);
v___x_1167_ = lean_array_get_size(v_es_1163_);
v___x_1168_ = lean_nat_dec_lt(v_j_1166_, v___x_1167_);
if (v___x_1168_ == 0)
{
lean_dec(v_j_1166_);
lean_dec(v_x_1162_);
lean_dec(v_x_1161_);
return v_x_1158_;
}
else
{
lean_object* v___x_1170_; uint8_t v_isShared_1171_; uint8_t v_isSharedCheck_1208_; 
lean_inc_ref(v_es_1163_);
v_isSharedCheck_1208_ = !lean_is_exclusive(v_x_1158_);
if (v_isSharedCheck_1208_ == 0)
{
lean_object* v_unused_1209_; 
v_unused_1209_ = lean_ctor_get(v_x_1158_, 0);
lean_dec(v_unused_1209_);
v___x_1170_ = v_x_1158_;
v_isShared_1171_ = v_isSharedCheck_1208_;
goto v_resetjp_1169_;
}
else
{
lean_dec(v_x_1158_);
v___x_1170_ = lean_box(0);
v_isShared_1171_ = v_isSharedCheck_1208_;
goto v_resetjp_1169_;
}
v_resetjp_1169_:
{
lean_object* v_xs_1172_; lean_object* v_v_1173_; lean_object* v___x_1174_; lean_object* v_xs_x27_1175_; lean_object* v___y_1177_; 
v_xs_1172_ = lean_ensure_exclusive_array(v_es_1163_);
v_v_1173_ = lean_array_fget_borrowed(v_xs_1172_, v_j_1166_);
v___x_1174_ = lean_box(0);
v_xs_x27_1175_ = lean_array_fset_exclusive_no_dec(v_xs_1172_, v_j_1166_, v___x_1174_);
switch(lean_obj_tag(v_v_1173_))
{
case 0:
{
lean_object* v_key_1182_; lean_object* v_val_1183_; lean_object* v___x_1185_; uint8_t v_isShared_1186_; uint8_t v_isSharedCheck_1193_; 
v_key_1182_ = lean_ctor_get(v_v_1173_, 0);
v_val_1183_ = lean_ctor_get(v_v_1173_, 1);
v_isSharedCheck_1193_ = !lean_is_exclusive(v_v_1173_);
if (v_isSharedCheck_1193_ == 0)
{
v___x_1185_ = v_v_1173_;
v_isShared_1186_ = v_isSharedCheck_1193_;
goto v_resetjp_1184_;
}
else
{
lean_inc(v_val_1183_);
lean_inc(v_key_1182_);
lean_dec(v_v_1173_);
v___x_1185_ = lean_box(0);
v_isShared_1186_ = v_isSharedCheck_1193_;
goto v_resetjp_1184_;
}
v_resetjp_1184_:
{
uint8_t v___x_1187_; 
v___x_1187_ = l_Lean_instBEqMVarId_beq(v_x_1161_, v_key_1182_);
if (v___x_1187_ == 0)
{
lean_object* v___x_1188_; lean_object* v___x_1189_; 
lean_del_object(v___x_1185_);
v___x_1188_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1182_, v_val_1183_, v_x_1161_, v_x_1162_);
v___x_1189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1189_, 0, v___x_1188_);
v___y_1177_ = v___x_1189_;
goto v___jp_1176_;
}
else
{
lean_object* v___x_1191_; 
lean_dec(v_val_1183_);
lean_dec(v_key_1182_);
if (v_isShared_1186_ == 0)
{
lean_ctor_set(v___x_1185_, 1, v_x_1162_);
lean_ctor_set(v___x_1185_, 0, v_x_1161_);
v___x_1191_ = v___x_1185_;
goto v_reusejp_1190_;
}
else
{
lean_object* v_reuseFailAlloc_1192_; 
v_reuseFailAlloc_1192_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1192_, 0, v_x_1161_);
lean_ctor_set(v_reuseFailAlloc_1192_, 1, v_x_1162_);
v___x_1191_ = v_reuseFailAlloc_1192_;
goto v_reusejp_1190_;
}
v_reusejp_1190_:
{
v___y_1177_ = v___x_1191_;
goto v___jp_1176_;
}
}
}
}
case 1:
{
lean_object* v_node_1194_; lean_object* v___x_1196_; uint8_t v_isShared_1197_; uint8_t v_isSharedCheck_1206_; 
v_node_1194_ = lean_ctor_get(v_v_1173_, 0);
v_isSharedCheck_1206_ = !lean_is_exclusive(v_v_1173_);
if (v_isSharedCheck_1206_ == 0)
{
v___x_1196_ = v_v_1173_;
v_isShared_1197_ = v_isSharedCheck_1206_;
goto v_resetjp_1195_;
}
else
{
lean_inc(v_node_1194_);
lean_dec(v_v_1173_);
v___x_1196_ = lean_box(0);
v_isShared_1197_ = v_isSharedCheck_1206_;
goto v_resetjp_1195_;
}
v_resetjp_1195_:
{
size_t v___x_1198_; size_t v___x_1199_; size_t v___x_1200_; size_t v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1204_; 
v___x_1198_ = ((size_t)5ULL);
v___x_1199_ = lean_usize_shift_right(v_x_1159_, v___x_1198_);
v___x_1200_ = ((size_t)1ULL);
v___x_1201_ = lean_usize_add(v_x_1160_, v___x_1200_);
v___x_1202_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___redArg(v_node_1194_, v___x_1199_, v___x_1201_, v_x_1161_, v_x_1162_);
if (v_isShared_1197_ == 0)
{
lean_ctor_set(v___x_1196_, 0, v___x_1202_);
v___x_1204_ = v___x_1196_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1205_; 
v_reuseFailAlloc_1205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1205_, 0, v___x_1202_);
v___x_1204_ = v_reuseFailAlloc_1205_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
v___y_1177_ = v___x_1204_;
goto v___jp_1176_;
}
}
}
case 2:
{
lean_object* v___x_1207_; 
v___x_1207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1207_, 0, v_x_1161_);
lean_ctor_set(v___x_1207_, 1, v_x_1162_);
v___y_1177_ = v___x_1207_;
goto v___jp_1176_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1176_:
{
lean_object* v___x_1178_; lean_object* v___x_1180_; 
v___x_1178_ = lean_array_fset(v_xs_x27_1175_, v_j_1166_, v___y_1177_);
lean_dec(v_j_1166_);
if (v_isShared_1171_ == 0)
{
lean_ctor_set(v___x_1170_, 0, v___x_1178_);
v___x_1180_ = v___x_1170_;
goto v_reusejp_1179_;
}
else
{
lean_object* v_reuseFailAlloc_1181_; 
v_reuseFailAlloc_1181_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1181_, 0, v___x_1178_);
v___x_1180_ = v_reuseFailAlloc_1181_;
goto v_reusejp_1179_;
}
v_reusejp_1179_:
{
return v___x_1180_;
}
}
}
}
}
else
{
lean_object* v_ks_1210_; lean_object* v_vs_1211_; lean_object* v___x_1213_; uint8_t v_isShared_1214_; uint8_t v_isSharedCheck_1229_; 
v_ks_1210_ = lean_ctor_get(v_x_1158_, 0);
v_vs_1211_ = lean_ctor_get(v_x_1158_, 1);
v_isSharedCheck_1229_ = !lean_is_exclusive(v_x_1158_);
if (v_isSharedCheck_1229_ == 0)
{
v___x_1213_ = v_x_1158_;
v_isShared_1214_ = v_isSharedCheck_1229_;
goto v_resetjp_1212_;
}
else
{
lean_inc(v_vs_1211_);
lean_inc(v_ks_1210_);
lean_dec(v_x_1158_);
v___x_1213_ = lean_box(0);
v_isShared_1214_ = v_isSharedCheck_1229_;
goto v_resetjp_1212_;
}
v_resetjp_1212_:
{
lean_object* v___x_1216_; 
if (v_isShared_1214_ == 0)
{
v___x_1216_ = v___x_1213_;
goto v_reusejp_1215_;
}
else
{
lean_object* v_reuseFailAlloc_1228_; 
v_reuseFailAlloc_1228_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1228_, 0, v_ks_1210_);
lean_ctor_set(v_reuseFailAlloc_1228_, 1, v_vs_1211_);
v___x_1216_ = v_reuseFailAlloc_1228_;
goto v_reusejp_1215_;
}
v_reusejp_1215_:
{
lean_object* v_newNode_1217_; size_t v___x_1218_; uint8_t v___x_1219_; 
v_newNode_1217_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__2___redArg(v___x_1216_, v_x_1161_, v_x_1162_);
v___x_1218_ = ((size_t)7ULL);
v___x_1219_ = lean_usize_dec_le(v___x_1218_, v_x_1160_);
if (v___x_1219_ == 0)
{
lean_object* v___x_1220_; lean_object* v___x_1221_; uint8_t v___x_1222_; 
v___x_1220_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1217_);
v___x_1221_ = lean_unsigned_to_nat(4u);
v___x_1222_ = lean_nat_dec_lt(v___x_1220_, v___x_1221_);
lean_dec(v___x_1220_);
if (v___x_1222_ == 0)
{
lean_object* v_ks_1223_; lean_object* v_vs_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; 
v_ks_1223_ = lean_ctor_get(v_newNode_1217_, 0);
lean_inc_ref(v_ks_1223_);
v_vs_1224_ = lean_ctor_get(v_newNode_1217_, 1);
lean_inc_ref(v_vs_1224_);
lean_dec_ref(v_newNode_1217_);
v___x_1225_ = lean_unsigned_to_nat(0u);
v___x_1226_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_1227_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__3___redArg(v_x_1160_, v_ks_1223_, v_vs_1224_, v___x_1225_, v___x_1226_);
lean_dec_ref(v_vs_1224_);
lean_dec_ref(v_ks_1223_);
return v___x_1227_;
}
else
{
return v_newNode_1217_;
}
}
else
{
return v_newNode_1217_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__3___redArg(size_t v_depth_1230_, lean_object* v_keys_1231_, lean_object* v_vals_1232_, lean_object* v_i_1233_, lean_object* v_entries_1234_){
_start:
{
lean_object* v___x_1235_; uint8_t v___x_1236_; 
v___x_1235_ = lean_array_get_size(v_keys_1231_);
v___x_1236_ = lean_nat_dec_lt(v_i_1233_, v___x_1235_);
if (v___x_1236_ == 0)
{
lean_dec(v_i_1233_);
return v_entries_1234_;
}
else
{
lean_object* v_k_1237_; lean_object* v_v_1238_; uint64_t v___x_1239_; size_t v_h_1240_; size_t v___x_1241_; lean_object* v___x_1242_; size_t v___x_1243_; size_t v___x_1244_; size_t v___x_1245_; size_t v_h_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; 
v_k_1237_ = lean_array_fget_borrowed(v_keys_1231_, v_i_1233_);
v_v_1238_ = lean_array_fget_borrowed(v_vals_1232_, v_i_1233_);
v___x_1239_ = l_Lean_instHashableMVarId_hash(v_k_1237_);
v_h_1240_ = lean_uint64_to_usize(v___x_1239_);
v___x_1241_ = ((size_t)5ULL);
v___x_1242_ = lean_unsigned_to_nat(1u);
v___x_1243_ = ((size_t)1ULL);
v___x_1244_ = lean_usize_sub(v_depth_1230_, v___x_1243_);
v___x_1245_ = lean_usize_mul(v___x_1241_, v___x_1244_);
v_h_1246_ = lean_usize_shift_right(v_h_1240_, v___x_1245_);
v___x_1247_ = lean_nat_add(v_i_1233_, v___x_1242_);
lean_dec(v_i_1233_);
lean_inc(v_v_1238_);
lean_inc(v_k_1237_);
v___x_1248_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___redArg(v_entries_1234_, v_h_1246_, v_depth_1230_, v_k_1237_, v_v_1238_);
v_i_1233_ = v___x_1247_;
v_entries_1234_ = v___x_1248_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_depth_1250_, lean_object* v_keys_1251_, lean_object* v_vals_1252_, lean_object* v_i_1253_, lean_object* v_entries_1254_){
_start:
{
size_t v_depth_boxed_1255_; lean_object* v_res_1256_; 
v_depth_boxed_1255_ = lean_unbox_usize(v_depth_1250_);
lean_dec(v_depth_1250_);
v_res_1256_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__3___redArg(v_depth_boxed_1255_, v_keys_1251_, v_vals_1252_, v_i_1253_, v_entries_1254_);
lean_dec_ref(v_vals_1252_);
lean_dec_ref(v_keys_1251_);
return v_res_1256_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_1257_, lean_object* v_x_1258_, lean_object* v_x_1259_, lean_object* v_x_1260_, lean_object* v_x_1261_){
_start:
{
size_t v_x_734__boxed_1262_; size_t v_x_735__boxed_1263_; lean_object* v_res_1264_; 
v_x_734__boxed_1262_ = lean_unbox_usize(v_x_1258_);
lean_dec(v_x_1258_);
v_x_735__boxed_1263_ = lean_unbox_usize(v_x_1259_);
lean_dec(v_x_1259_);
v_res_1264_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___redArg(v_x_1257_, v_x_734__boxed_1262_, v_x_735__boxed_1263_, v_x_1260_, v_x_1261_);
return v_res_1264_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0___redArg(lean_object* v_x_1265_, lean_object* v_x_1266_, lean_object* v_x_1267_){
_start:
{
uint64_t v___x_1268_; size_t v___x_1269_; size_t v___x_1270_; lean_object* v___x_1271_; 
v___x_1268_ = l_Lean_instHashableMVarId_hash(v_x_1266_);
v___x_1269_ = lean_uint64_to_usize(v___x_1268_);
v___x_1270_ = ((size_t)1ULL);
v___x_1271_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___redArg(v_x_1265_, v___x_1269_, v___x_1270_, v_x_1266_, v_x_1267_);
return v___x_1271_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0___redArg(lean_object* v_mvarId_1272_, lean_object* v_val_1273_, lean_object* v___y_1274_){
_start:
{
lean_object* v___x_1276_; lean_object* v_mctx_1277_; lean_object* v_cache_1278_; lean_object* v_zetaDeltaFVarIds_1279_; lean_object* v_postponed_1280_; lean_object* v_diag_1281_; lean_object* v___x_1283_; uint8_t v_isShared_1284_; uint8_t v_isSharedCheck_1310_; 
v___x_1276_ = lean_st_ref_take(v___y_1274_);
v_mctx_1277_ = lean_ctor_get(v___x_1276_, 0);
v_cache_1278_ = lean_ctor_get(v___x_1276_, 1);
v_zetaDeltaFVarIds_1279_ = lean_ctor_get(v___x_1276_, 2);
v_postponed_1280_ = lean_ctor_get(v___x_1276_, 3);
v_diag_1281_ = lean_ctor_get(v___x_1276_, 4);
v_isSharedCheck_1310_ = !lean_is_exclusive(v___x_1276_);
if (v_isSharedCheck_1310_ == 0)
{
v___x_1283_ = v___x_1276_;
v_isShared_1284_ = v_isSharedCheck_1310_;
goto v_resetjp_1282_;
}
else
{
lean_inc(v_diag_1281_);
lean_inc(v_postponed_1280_);
lean_inc(v_zetaDeltaFVarIds_1279_);
lean_inc(v_cache_1278_);
lean_inc(v_mctx_1277_);
lean_dec(v___x_1276_);
v___x_1283_ = lean_box(0);
v_isShared_1284_ = v_isSharedCheck_1310_;
goto v_resetjp_1282_;
}
v_resetjp_1282_:
{
lean_object* v_depth_1285_; lean_object* v_levelAssignDepth_1286_; lean_object* v_lmvarCounter_1287_; lean_object* v_mvarCounter_1288_; lean_object* v_lDecls_1289_; lean_object* v_decls_1290_; lean_object* v_userNames_1291_; lean_object* v_lAssignment_1292_; lean_object* v_eAssignment_1293_; lean_object* v_dAssignment_1294_; lean_object* v_instanceTypedMVars_1295_; lean_object* v___x_1297_; uint8_t v_isShared_1298_; uint8_t v_isSharedCheck_1309_; 
v_depth_1285_ = lean_ctor_get(v_mctx_1277_, 0);
v_levelAssignDepth_1286_ = lean_ctor_get(v_mctx_1277_, 1);
v_lmvarCounter_1287_ = lean_ctor_get(v_mctx_1277_, 2);
v_mvarCounter_1288_ = lean_ctor_get(v_mctx_1277_, 3);
v_lDecls_1289_ = lean_ctor_get(v_mctx_1277_, 4);
v_decls_1290_ = lean_ctor_get(v_mctx_1277_, 5);
v_userNames_1291_ = lean_ctor_get(v_mctx_1277_, 6);
v_lAssignment_1292_ = lean_ctor_get(v_mctx_1277_, 7);
v_eAssignment_1293_ = lean_ctor_get(v_mctx_1277_, 8);
v_dAssignment_1294_ = lean_ctor_get(v_mctx_1277_, 9);
v_instanceTypedMVars_1295_ = lean_ctor_get(v_mctx_1277_, 10);
v_isSharedCheck_1309_ = !lean_is_exclusive(v_mctx_1277_);
if (v_isSharedCheck_1309_ == 0)
{
v___x_1297_ = v_mctx_1277_;
v_isShared_1298_ = v_isSharedCheck_1309_;
goto v_resetjp_1296_;
}
else
{
lean_inc(v_instanceTypedMVars_1295_);
lean_inc(v_dAssignment_1294_);
lean_inc(v_eAssignment_1293_);
lean_inc(v_lAssignment_1292_);
lean_inc(v_userNames_1291_);
lean_inc(v_decls_1290_);
lean_inc(v_lDecls_1289_);
lean_inc(v_mvarCounter_1288_);
lean_inc(v_lmvarCounter_1287_);
lean_inc(v_levelAssignDepth_1286_);
lean_inc(v_depth_1285_);
lean_dec(v_mctx_1277_);
v___x_1297_ = lean_box(0);
v_isShared_1298_ = v_isSharedCheck_1309_;
goto v_resetjp_1296_;
}
v_resetjp_1296_:
{
lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1302_; 
v___x_1299_ = lean_box(0);
v___x_1300_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0___redArg(v_eAssignment_1293_, v_mvarId_1272_, v_val_1273_);
if (v_isShared_1298_ == 0)
{
lean_ctor_set(v___x_1297_, 8, v___x_1300_);
v___x_1302_ = v___x_1297_;
goto v_reusejp_1301_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v_depth_1285_);
lean_ctor_set(v_reuseFailAlloc_1308_, 1, v_levelAssignDepth_1286_);
lean_ctor_set(v_reuseFailAlloc_1308_, 2, v_lmvarCounter_1287_);
lean_ctor_set(v_reuseFailAlloc_1308_, 3, v_mvarCounter_1288_);
lean_ctor_set(v_reuseFailAlloc_1308_, 4, v_lDecls_1289_);
lean_ctor_set(v_reuseFailAlloc_1308_, 5, v_decls_1290_);
lean_ctor_set(v_reuseFailAlloc_1308_, 6, v_userNames_1291_);
lean_ctor_set(v_reuseFailAlloc_1308_, 7, v_lAssignment_1292_);
lean_ctor_set(v_reuseFailAlloc_1308_, 8, v___x_1300_);
lean_ctor_set(v_reuseFailAlloc_1308_, 9, v_dAssignment_1294_);
lean_ctor_set(v_reuseFailAlloc_1308_, 10, v_instanceTypedMVars_1295_);
v___x_1302_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1301_;
}
v_reusejp_1301_:
{
lean_object* v___x_1304_; 
if (v_isShared_1284_ == 0)
{
lean_ctor_set(v___x_1283_, 0, v___x_1302_);
v___x_1304_ = v___x_1283_;
goto v_reusejp_1303_;
}
else
{
lean_object* v_reuseFailAlloc_1307_; 
v_reuseFailAlloc_1307_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1307_, 0, v___x_1302_);
lean_ctor_set(v_reuseFailAlloc_1307_, 1, v_cache_1278_);
lean_ctor_set(v_reuseFailAlloc_1307_, 2, v_zetaDeltaFVarIds_1279_);
lean_ctor_set(v_reuseFailAlloc_1307_, 3, v_postponed_1280_);
lean_ctor_set(v_reuseFailAlloc_1307_, 4, v_diag_1281_);
v___x_1304_ = v_reuseFailAlloc_1307_;
goto v_reusejp_1303_;
}
v_reusejp_1303_:
{
lean_object* v___x_1305_; uint8_t v_tag_1306_; 
v___x_1305_ = lean_st_ref_put(v___y_1274_, v___x_1304_);
v_tag_1306_ = 0;
struct lean_results_1 _res = {v___x_1299_, v_tag_1306_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0___redArg___boxed(lean_object* v_mvarId_1311_, lean_object* v_val_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_){
_start:
{
lean_object* v_res_1315_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0___redArg(v_mvarId_1311_, v_val_1312_, v___y_1313_);
v_res_1315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1315_, 0, _res.v0);
}
lean_dec(v___y_1313_);
return v_res_1315_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance___lam__0(lean_object* v_g_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_){
_start:
{
lean_object* v___y_1322_; uint8_t v___y_1323_; 
lean_inc(v_g_1316_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_g_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_);
v___y_1322_ = _res.v0;
v___y_1323_ = _res.v1;
}
if (v___y_1323_ == 0)
{
lean_object* v___x_1324_; lean_object* v___y_1325_; uint8_t v___y_1326_; 
v___x_1324_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance(v___y_1322_, v___x_1324_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_);
v___y_1325_ = _res.v0;
v___y_1326_ = _res.v1;
}
if (v___y_1326_ == 0)
{
lean_object* v___y_1327_; uint8_t v___y_1328_; lean_object* v___x_1329_; uint8_t v_tag_1330_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0___redArg(v_g_1316_, v___y_1325_, v___y_1318_);
v___y_1327_ = _res.v0;
v___y_1328_ = _res.v1;
}
lean_dec(v___y_1327_);
v___x_1329_ = lean_box(0);
v_tag_1330_ = 0;
struct lean_results_1 _res = {v___x_1329_, v_tag_1330_};
return _res;
}
else
{
uint8_t v_tag_1331_; 
lean_dec(v_g_1316_);
v_tag_1331_ = 1;
struct lean_results_1 _res = {v___y_1325_, v_tag_1331_};
return _res;
}
}
else
{
uint8_t v_tag_1332_; 
lean_dec(v_g_1316_);
v_tag_1332_ = 1;
struct lean_results_1 _res = {v___y_1322_, v_tag_1332_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance___lam__0___boxed(lean_object* v_g_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_, lean_object* v___y_1338_){
_start:
{
lean_object* v_res_1339_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance___lam__0(v_g_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_);
v_res_1339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1339_, 0, _res.v0);
}
lean_dec(v___y_1337_);
lean_dec_ref(v___y_1336_);
lean_dec(v___y_1335_);
lean_dec_ref(v___y_1334_);
return v_res_1339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance(lean_object* v_cfg_1341_){
_start:
{
lean_object* v___f_1342_; lean_object* v___x_1343_; 
v___f_1342_ = ((lean_object*)(l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance___closed__0));
v___x_1343_ = l_Lean_Meta_SolveByElim_SolveByElimConfig_mainGoalProc(v_cfg_1341_, v___f_1342_);
return v___x_1343_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0(lean_object* v_mvarId_1344_, lean_object* v_val_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0___redArg(v_mvarId_1344_, v_val_1345_, v___y_1347_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0___boxed(lean_object* v_mvarId_1353_, lean_object* v_val_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_, lean_object* v___y_1358_, lean_object* v___y_1359_){
_start:
{
lean_object* v_res_1360_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0(v_mvarId_1353_, v_val_1354_, v___y_1355_, v___y_1356_, v___y_1357_, v___y_1358_);
v_res_1360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1360_, 0, _res.v0);
}
lean_dec(v___y_1358_);
lean_dec_ref(v___y_1357_);
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
return v_res_1360_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0(lean_object* v_00_u03b2_1361_, lean_object* v_x_1362_, lean_object* v_x_1363_, lean_object* v_x_1364_){
_start:
{
lean_object* v___x_1365_; 
v___x_1365_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0___redArg(v_x_1362_, v_x_1363_, v_x_1364_);
return v___x_1365_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1366_, lean_object* v_x_1367_, size_t v_x_1368_, size_t v_x_1369_, lean_object* v_x_1370_, lean_object* v_x_1371_){
_start:
{
lean_object* v___x_1372_; 
v___x_1372_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___redArg(v_x_1367_, v_x_1368_, v_x_1369_, v_x_1370_, v_x_1371_);
return v___x_1372_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1373_, lean_object* v_x_1374_, lean_object* v_x_1375_, lean_object* v_x_1376_, lean_object* v_x_1377_, lean_object* v_x_1378_){
_start:
{
size_t v_x_1029__boxed_1379_; size_t v_x_1030__boxed_1380_; lean_object* v_res_1381_; 
v_x_1029__boxed_1379_ = lean_unbox_usize(v_x_1375_);
lean_dec(v_x_1375_);
v_x_1030__boxed_1380_ = lean_unbox_usize(v_x_1376_);
lean_dec(v_x_1376_);
v_res_1381_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1(v_00_u03b2_1373_, v_x_1374_, v_x_1029__boxed_1379_, v_x_1030__boxed_1380_, v_x_1377_, v_x_1378_);
return v_res_1381_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1382_, lean_object* v_n_1383_, lean_object* v_k_1384_, lean_object* v_v_1385_){
_start:
{
lean_object* v___x_1386_; 
v___x_1386_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__2___redArg(v_n_1383_, v_k_1384_, v_v_1385_);
return v___x_1386_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_1387_, size_t v_depth_1388_, lean_object* v_keys_1389_, lean_object* v_vals_1390_, lean_object* v_heq_1391_, lean_object* v_i_1392_, lean_object* v_entries_1393_){
_start:
{
lean_object* v___x_1394_; 
v___x_1394_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__3___redArg(v_depth_1388_, v_keys_1389_, v_vals_1390_, v_i_1392_, v_entries_1393_);
return v___x_1394_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_1395_, lean_object* v_depth_1396_, lean_object* v_keys_1397_, lean_object* v_vals_1398_, lean_object* v_heq_1399_, lean_object* v_i_1400_, lean_object* v_entries_1401_){
_start:
{
size_t v_depth_boxed_1402_; lean_object* v_res_1403_; 
v_depth_boxed_1402_ = lean_unbox_usize(v_depth_1396_);
lean_dec(v_depth_1396_);
v_res_1403_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__3(v_00_u03b2_1395_, v_depth_boxed_1402_, v_keys_1397_, v_vals_1398_, v_heq_1399_, v_i_1400_, v_entries_1401_);
lean_dec_ref(v_vals_1398_);
lean_dec_ref(v_keys_1397_);
return v_res_1403_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_1404_, lean_object* v_x_1405_, lean_object* v_x_1406_, lean_object* v_x_1407_, lean_object* v_x_1408_){
_start:
{
lean_object* v___x_1409_; 
v___x_1409_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_x_1405_, v_x_1406_, v_x_1407_, v_x_1408_);
return v___x_1409_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_withDischarge___lam__0(lean_object* v_discharge_1410_, lean_object* v_discharge_1411_, lean_object* v_g_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_){
_start:
{
lean_object* v___x_1418_; 
lean_inc(v___y_1416_);
lean_inc_ref(v___y_1415_);
lean_inc(v___y_1414_);
lean_inc_ref(v___y_1413_);
lean_inc(v_g_1412_);
v___x_1418_ = lean_apply_6(v_discharge_1410_, v_g_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, lean_box(0));
if (lean_ptr_tag(v___x_1418_) == 0)
{
lean_dec(v_g_1412_);
lean_dec_ref(v_discharge_1411_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1418_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1418_);
lean_dec_ref(v___x_1418_);
return _res;
}
else
{
lean_object* v_a_1419_; uint8_t v___x_1420_; 
v_a_1419_ = lean_ctor_get(v___x_1418_, 0);
lean_inc(v_a_1419_);
v___x_1420_ = l_Lean_Exception_isInterrupt(v_a_1419_);
if (v___x_1420_ == 0)
{
uint8_t v___x_1421_; 
v___x_1421_ = l_Lean_Exception_isRuntime(v_a_1419_);
if (v___x_1421_ == 0)
{
lean_object* v___x_1422_; 
lean_dec_ref_known(v___x_1418_, 1);
lean_inc(v___y_1416_);
lean_inc_ref(v___y_1415_);
lean_inc(v___y_1414_);
lean_inc_ref(v___y_1413_);
v___x_1422_ = lean_apply_6(v_discharge_1411_, v_g_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1422_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1422_);
lean_dec_ref(v___x_1422_);
return _res;
}
else
{
lean_dec(v_g_1412_);
lean_dec_ref(v_discharge_1411_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1418_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1418_);
lean_dec_ref(v___x_1418_);
return _res;
}
}
else
{
lean_dec(v_a_1419_);
lean_dec(v_g_1412_);
lean_dec_ref(v_discharge_1411_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1418_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1418_);
lean_dec_ref(v___x_1418_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_withDischarge___lam__0___boxed(lean_object* v_discharge_1423_, lean_object* v_discharge_1424_, lean_object* v_g_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_){
_start:
{
lean_object* v_res_1431_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_SolveByElimConfig_withDischarge___lam__0(v_discharge_1423_, v_discharge_1424_, v_g_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
v_res_1431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1431_, 0, _res.v0);
}
lean_dec(v___y_1429_);
lean_dec_ref(v___y_1428_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
return v_res_1431_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_withDischarge(lean_object* v_cfg_1432_, lean_object* v_discharge_1433_){
_start:
{
lean_object* v_toApplyRulesConfig_1434_; lean_object* v_toBacktrackConfig_1435_; uint8_t v_backtracking_1436_; uint8_t v_intro_1437_; uint8_t v_constructor_1438_; uint8_t v_suggestions_1439_; lean_object* v___x_1441_; uint8_t v_isShared_1442_; uint8_t v_isSharedCheck_1471_; 
v_toApplyRulesConfig_1434_ = lean_ctor_get(v_cfg_1432_, 0);
lean_inc_ref(v_toApplyRulesConfig_1434_);
v_toBacktrackConfig_1435_ = lean_ctor_get(v_toApplyRulesConfig_1434_, 0);
lean_inc_ref(v_toBacktrackConfig_1435_);
v_backtracking_1436_ = lean_ctor_get_uint8(v_cfg_1432_, sizeof(void*)*1);
v_intro_1437_ = lean_ctor_get_uint8(v_cfg_1432_, sizeof(void*)*1 + 1);
v_constructor_1438_ = lean_ctor_get_uint8(v_cfg_1432_, sizeof(void*)*1 + 2);
v_suggestions_1439_ = lean_ctor_get_uint8(v_cfg_1432_, sizeof(void*)*1 + 3);
v_isSharedCheck_1471_ = !lean_is_exclusive(v_cfg_1432_);
if (v_isSharedCheck_1471_ == 0)
{
lean_object* v_unused_1472_; 
v_unused_1472_ = lean_ctor_get(v_cfg_1432_, 0);
lean_dec(v_unused_1472_);
v___x_1441_ = v_cfg_1432_;
v_isShared_1442_ = v_isSharedCheck_1471_;
goto v_resetjp_1440_;
}
else
{
lean_dec(v_cfg_1432_);
v___x_1441_ = lean_box(0);
v_isShared_1442_ = v_isSharedCheck_1471_;
goto v_resetjp_1440_;
}
v_resetjp_1440_:
{
lean_object* v_toApplyConfig_1443_; uint8_t v_transparency_1444_; uint8_t v_symm_1445_; uint8_t v_exfalso_1446_; lean_object* v___x_1448_; uint8_t v_isShared_1449_; uint8_t v_isSharedCheck_1469_; 
v_toApplyConfig_1443_ = lean_ctor_get(v_toApplyRulesConfig_1434_, 1);
v_transparency_1444_ = lean_ctor_get_uint8(v_toApplyRulesConfig_1434_, sizeof(void*)*2);
v_symm_1445_ = lean_ctor_get_uint8(v_toApplyRulesConfig_1434_, sizeof(void*)*2 + 1);
v_exfalso_1446_ = lean_ctor_get_uint8(v_toApplyRulesConfig_1434_, sizeof(void*)*2 + 2);
v_isSharedCheck_1469_ = !lean_is_exclusive(v_toApplyRulesConfig_1434_);
if (v_isSharedCheck_1469_ == 0)
{
lean_object* v_unused_1470_; 
v_unused_1470_ = lean_ctor_get(v_toApplyRulesConfig_1434_, 0);
lean_dec(v_unused_1470_);
v___x_1448_ = v_toApplyRulesConfig_1434_;
v_isShared_1449_ = v_isSharedCheck_1469_;
goto v_resetjp_1447_;
}
else
{
lean_inc(v_toApplyConfig_1443_);
lean_dec(v_toApplyRulesConfig_1434_);
v___x_1448_ = lean_box(0);
v_isShared_1449_ = v_isSharedCheck_1469_;
goto v_resetjp_1447_;
}
v_resetjp_1447_:
{
lean_object* v_maxDepth_1450_; lean_object* v_proc_1451_; lean_object* v_suspend_1452_; lean_object* v_discharge_1453_; uint8_t v_commitIndependentGoals_1454_; lean_object* v___x_1456_; uint8_t v_isShared_1457_; uint8_t v_isSharedCheck_1468_; 
v_maxDepth_1450_ = lean_ctor_get(v_toBacktrackConfig_1435_, 0);
v_proc_1451_ = lean_ctor_get(v_toBacktrackConfig_1435_, 1);
v_suspend_1452_ = lean_ctor_get(v_toBacktrackConfig_1435_, 2);
v_discharge_1453_ = lean_ctor_get(v_toBacktrackConfig_1435_, 3);
v_commitIndependentGoals_1454_ = lean_ctor_get_uint8(v_toBacktrackConfig_1435_, sizeof(void*)*4);
v_isSharedCheck_1468_ = !lean_is_exclusive(v_toBacktrackConfig_1435_);
if (v_isSharedCheck_1468_ == 0)
{
v___x_1456_ = v_toBacktrackConfig_1435_;
v_isShared_1457_ = v_isSharedCheck_1468_;
goto v_resetjp_1455_;
}
else
{
lean_inc(v_discharge_1453_);
lean_inc(v_suspend_1452_);
lean_inc(v_proc_1451_);
lean_inc(v_maxDepth_1450_);
lean_dec(v_toBacktrackConfig_1435_);
v___x_1456_ = lean_box(0);
v_isShared_1457_ = v_isSharedCheck_1468_;
goto v_resetjp_1455_;
}
v_resetjp_1455_:
{
lean_object* v___f_1458_; lean_object* v___x_1460_; 
v___f_1458_ = lean_alloc_closure((void*)(l_Lean_Meta_SolveByElim_SolveByElimConfig_withDischarge___lam__0___boxed), 8, 2);
lean_closure_set(v___f_1458_, 0, v_discharge_1433_);
lean_closure_set(v___f_1458_, 1, v_discharge_1453_);
if (v_isShared_1457_ == 0)
{
lean_ctor_set(v___x_1456_, 3, v___f_1458_);
v___x_1460_ = v___x_1456_;
goto v_reusejp_1459_;
}
else
{
lean_object* v_reuseFailAlloc_1467_; 
v_reuseFailAlloc_1467_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1467_, 0, v_maxDepth_1450_);
lean_ctor_set(v_reuseFailAlloc_1467_, 1, v_proc_1451_);
lean_ctor_set(v_reuseFailAlloc_1467_, 2, v_suspend_1452_);
lean_ctor_set(v_reuseFailAlloc_1467_, 3, v___f_1458_);
lean_ctor_set_uint8(v_reuseFailAlloc_1467_, sizeof(void*)*4, v_commitIndependentGoals_1454_);
v___x_1460_ = v_reuseFailAlloc_1467_;
goto v_reusejp_1459_;
}
v_reusejp_1459_:
{
lean_object* v___x_1462_; 
if (v_isShared_1449_ == 0)
{
lean_ctor_set(v___x_1448_, 0, v___x_1460_);
v___x_1462_ = v___x_1448_;
goto v_reusejp_1461_;
}
else
{
lean_object* v_reuseFailAlloc_1466_; 
v_reuseFailAlloc_1466_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_1466_, 0, v___x_1460_);
lean_ctor_set(v_reuseFailAlloc_1466_, 1, v_toApplyConfig_1443_);
lean_ctor_set_uint8(v_reuseFailAlloc_1466_, sizeof(void*)*2, v_transparency_1444_);
lean_ctor_set_uint8(v_reuseFailAlloc_1466_, sizeof(void*)*2 + 1, v_symm_1445_);
lean_ctor_set_uint8(v_reuseFailAlloc_1466_, sizeof(void*)*2 + 2, v_exfalso_1446_);
v___x_1462_ = v_reuseFailAlloc_1466_;
goto v_reusejp_1461_;
}
v_reusejp_1461_:
{
lean_object* v___x_1464_; 
if (v_isShared_1442_ == 0)
{
lean_ctor_set(v___x_1441_, 0, v___x_1462_);
v___x_1464_ = v___x_1441_;
goto v_reusejp_1463_;
}
else
{
lean_object* v_reuseFailAlloc_1465_; 
v_reuseFailAlloc_1465_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v_reuseFailAlloc_1465_, 0, v___x_1462_);
lean_ctor_set_uint8(v_reuseFailAlloc_1465_, sizeof(void*)*1, v_backtracking_1436_);
lean_ctor_set_uint8(v_reuseFailAlloc_1465_, sizeof(void*)*1 + 1, v_intro_1437_);
lean_ctor_set_uint8(v_reuseFailAlloc_1465_, sizeof(void*)*1 + 2, v_constructor_1438_);
lean_ctor_set_uint8(v_reuseFailAlloc_1465_, sizeof(void*)*1 + 3, v_suggestions_1439_);
v___x_1464_ = v_reuseFailAlloc_1465_;
goto v_reusejp_1463_;
}
v_reusejp_1463_:
{
return v___x_1464_;
}
}
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_introsAfter___lam__0(lean_object* v_g_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_){
_start:
{
uint8_t v___x_1479_; lean_object* v___y_1480_; uint8_t v___y_1481_; 
v___x_1479_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_intro1Core(v_g_1473_, v___x_1479_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_);
v___y_1480_ = _res.v0;
v___y_1481_ = _res.v1;
}
if (v___y_1481_ == 0)
{
lean_object* v_snd_1482_; lean_object* v___x_1484_; uint8_t v_isShared_1485_; uint8_t v_isSharedCheck_1492_; 
v_snd_1482_ = lean_ctor_get(v___y_1480_, 1);
v_isSharedCheck_1492_ = !lean_is_exclusive(v___y_1480_);
if (v_isSharedCheck_1492_ == 0)
{
lean_object* v_unused_1493_; 
v_unused_1493_ = lean_ctor_get(v___y_1480_, 0);
lean_dec(v_unused_1493_);
v___x_1484_ = v___y_1480_;
v_isShared_1485_ = v_isSharedCheck_1492_;
goto v_resetjp_1483_;
}
else
{
lean_inc(v_snd_1482_);
lean_dec(v___y_1480_);
v___x_1484_ = lean_box(0);
v_isShared_1485_ = v_isSharedCheck_1492_;
goto v_resetjp_1483_;
}
v_resetjp_1483_:
{
lean_object* v___x_1486_; lean_object* v___x_1488_; 
v___x_1486_ = lean_box(0);
if (v_isShared_1485_ == 0)
{
lean_ctor_set_tag(v___x_1484_, 1);
lean_ctor_set(v___x_1484_, 1, v___x_1486_);
lean_ctor_set(v___x_1484_, 0, v_snd_1482_);
v___x_1488_ = v___x_1484_;
goto v_reusejp_1487_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v_snd_1482_);
lean_ctor_set(v_reuseFailAlloc_1491_, 1, v___x_1486_);
v___x_1488_ = v_reuseFailAlloc_1491_;
goto v_reusejp_1487_;
}
v_reusejp_1487_:
{
lean_object* v___x_1489_; uint8_t v_tag_1490_; 
v___x_1489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1489_, 0, v___x_1488_);
v_tag_1490_ = 0;
struct lean_results_1 _res = {v___x_1489_, v_tag_1490_};
return _res;
}
}
}
else
{
uint8_t v_tag_1494_; 
v_tag_1494_ = 1;
struct lean_results_1 _res = {v___y_1480_, v_tag_1494_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_introsAfter___lam__0___boxed(lean_object* v_g_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_){
_start:
{
lean_object* v_res_1501_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_SolveByElimConfig_introsAfter___lam__0(v_g_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_);
v_res_1501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1501_, 0, _res.v0);
}
lean_dec(v___y_1499_);
lean_dec_ref(v___y_1498_);
lean_dec(v___y_1497_);
lean_dec_ref(v___y_1496_);
return v_res_1501_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_introsAfter(lean_object* v_cfg_1503_){
_start:
{
lean_object* v___f_1504_; lean_object* v___x_1505_; 
v___f_1504_ = ((lean_object*)(l_Lean_Meta_SolveByElim_SolveByElimConfig_introsAfter___closed__0));
v___x_1505_ = l_Lean_Meta_SolveByElim_SolveByElimConfig_withDischarge(v_cfg_1503_, v___f_1504_);
return v___x_1505_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter___lam__0(lean_object* v_g_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_){
_start:
{
lean_object* v___x_1516_; lean_object* v___y_1517_; uint8_t v___y_1518_; 
v___x_1516_ = ((lean_object*)(l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter___lam__0___closed__0));
{
struct lean_results_1 _res = l_Lean_MVarId_constructor(v_g_1510_, v___x_1516_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_);
v___y_1517_ = _res.v0;
v___y_1518_ = _res.v1;
}
if (v___y_1518_ == 0)
{
lean_object* v___x_1519_; uint8_t v_tag_1520_; 
v___x_1519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1519_, 0, v___y_1517_);
v_tag_1520_ = 0;
struct lean_results_1 _res = {v___x_1519_, v_tag_1520_};
return _res;
}
else
{
uint8_t v_tag_1521_; 
v_tag_1521_ = 1;
struct lean_results_1 _res = {v___y_1517_, v_tag_1521_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter___lam__0___boxed(lean_object* v_g_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_){
_start:
{
lean_object* v_res_1528_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter___lam__0(v_g_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_);
v_res_1528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1528_, 0, _res.v0);
}
lean_dec(v___y_1526_);
lean_dec_ref(v___y_1525_);
lean_dec(v___y_1524_);
lean_dec_ref(v___y_1523_);
return v_res_1528_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter(lean_object* v_cfg_1530_){
_start:
{
lean_object* v___f_1531_; lean_object* v___x_1532_; 
v___f_1531_ = ((lean_object*)(l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter___closed__0));
v___x_1532_ = l_Lean_Meta_SolveByElim_SolveByElimConfig_withDischarge(v_cfg_1530_, v___f_1531_);
return v___x_1532_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter___lam__0(lean_object* v_g_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_){
_start:
{
lean_object* v___y_1541_; uint8_t v___y_1542_; 
lean_inc(v_g_1535_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_g_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_);
v___y_1541_ = _res.v0;
v___y_1542_ = _res.v1;
}
if (v___y_1542_ == 0)
{
lean_object* v___x_1543_; lean_object* v___y_1544_; uint8_t v___y_1545_; 
v___x_1543_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance(v___y_1541_, v___x_1543_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_);
v___y_1544_ = _res.v0;
v___y_1545_ = _res.v1;
}
if (v___y_1545_ == 0)
{
lean_object* v___y_1546_; uint8_t v___y_1547_; lean_object* v___x_1548_; uint8_t v_tag_1549_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_SolveByElim_SolveByElimConfig_synthInstance_spec__0___redArg(v_g_1535_, v___y_1544_, v___y_1537_);
v___y_1546_ = _res.v0;
v___y_1547_ = _res.v1;
}
lean_dec(v___y_1546_);
v___x_1548_ = ((lean_object*)(l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter___lam__0___closed__0));
v_tag_1549_ = 0;
struct lean_results_1 _res = {v___x_1548_, v_tag_1549_};
return _res;
}
else
{
uint8_t v_tag_1550_; 
lean_dec(v_g_1535_);
v_tag_1550_ = 1;
struct lean_results_1 _res = {v___y_1544_, v_tag_1550_};
return _res;
}
}
else
{
uint8_t v_tag_1551_; 
lean_dec(v_g_1535_);
v_tag_1551_ = 1;
struct lean_results_1 _res = {v___y_1541_, v_tag_1551_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter___lam__0___boxed(lean_object* v_g_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_){
_start:
{
lean_object* v_res_1558_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter___lam__0(v_g_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_);
v_res_1558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1558_, 0, _res.v0);
}
lean_dec(v___y_1556_);
lean_dec_ref(v___y_1555_);
lean_dec(v___y_1554_);
lean_dec_ref(v___y_1553_);
return v_res_1558_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter(lean_object* v_cfg_1560_){
_start:
{
lean_object* v___f_1561_; lean_object* v___x_1562_; 
v___f_1561_ = ((lean_object*)(l_Lean_Meta_SolveByElim_SolveByElimConfig_synthInstanceAfter___closed__0));
v___x_1562_ = l_Lean_Meta_SolveByElim_SolveByElimConfig_withDischarge(v_cfg_1560_, v___f_1561_);
return v___x_1562_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__0___redArg(lean_object* v_e_1563_, lean_object* v___y_1564_){
_start:
{
uint8_t v___x_1566_; 
v___x_1566_ = l_Lean_Expr_hasMVar(v_e_1563_);
if (v___x_1566_ == 0)
{
uint8_t v_tag_1567_; 
v_tag_1567_ = 0;
struct lean_results_1 _res = {v_e_1563_, v_tag_1567_};
return _res;
}
else
{
lean_object* v___x_1568_; lean_object* v_mctx_1569_; lean_object* v___x_1570_; lean_object* v_fst_1571_; lean_object* v_snd_1572_; lean_object* v___x_1573_; lean_object* v_cache_1574_; lean_object* v_zetaDeltaFVarIds_1575_; lean_object* v_postponed_1576_; lean_object* v_diag_1577_; lean_object* v___x_1579_; uint8_t v_isShared_1580_; uint8_t v_isSharedCheck_1586_; 
v___x_1568_ = lean_st_ref_get(v___y_1564_);
v_mctx_1569_ = lean_ctor_get(v___x_1568_, 0);
lean_inc_ref(v_mctx_1569_);
lean_dec(v___x_1568_);
v___x_1570_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1563_, v_mctx_1569_);
v_fst_1571_ = lean_ctor_get(v___x_1570_, 0);
lean_inc(v_fst_1571_);
v_snd_1572_ = lean_ctor_get(v___x_1570_, 1);
lean_inc(v_snd_1572_);
lean_dec_ref(v___x_1570_);
v___x_1573_ = lean_st_ref_take(v___y_1564_);
v_cache_1574_ = lean_ctor_get(v___x_1573_, 1);
v_zetaDeltaFVarIds_1575_ = lean_ctor_get(v___x_1573_, 2);
v_postponed_1576_ = lean_ctor_get(v___x_1573_, 3);
v_diag_1577_ = lean_ctor_get(v___x_1573_, 4);
v_isSharedCheck_1586_ = !lean_is_exclusive(v___x_1573_);
if (v_isSharedCheck_1586_ == 0)
{
lean_object* v_unused_1587_; 
v_unused_1587_ = lean_ctor_get(v___x_1573_, 0);
lean_dec(v_unused_1587_);
v___x_1579_ = v___x_1573_;
v_isShared_1580_ = v_isSharedCheck_1586_;
goto v_resetjp_1578_;
}
else
{
lean_inc(v_diag_1577_);
lean_inc(v_postponed_1576_);
lean_inc(v_zetaDeltaFVarIds_1575_);
lean_inc(v_cache_1574_);
lean_dec(v___x_1573_);
v___x_1579_ = lean_box(0);
v_isShared_1580_ = v_isSharedCheck_1586_;
goto v_resetjp_1578_;
}
v_resetjp_1578_:
{
lean_object* v___x_1582_; 
if (v_isShared_1580_ == 0)
{
lean_ctor_set(v___x_1579_, 0, v_snd_1572_);
v___x_1582_ = v___x_1579_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1585_; 
v_reuseFailAlloc_1585_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1585_, 0, v_snd_1572_);
lean_ctor_set(v_reuseFailAlloc_1585_, 1, v_cache_1574_);
lean_ctor_set(v_reuseFailAlloc_1585_, 2, v_zetaDeltaFVarIds_1575_);
lean_ctor_set(v_reuseFailAlloc_1585_, 3, v_postponed_1576_);
lean_ctor_set(v_reuseFailAlloc_1585_, 4, v_diag_1577_);
v___x_1582_ = v_reuseFailAlloc_1585_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
lean_object* v___x_1583_; uint8_t v_tag_1584_; 
v___x_1583_ = lean_st_ref_put(v___y_1564_, v___x_1582_);
v_tag_1584_ = 0;
struct lean_results_1 _res = {v_fst_1571_, v_tag_1584_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__0___redArg___boxed(lean_object* v_e_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_){
_start:
{
lean_object* v_res_1591_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__0___redArg(v_e_1588_, v___y_1589_);
v_res_1591_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1591_, 0, _res.v0);
}
lean_dec(v___y_1589_);
return v_res_1591_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__0(lean_object* v_e_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__0___redArg(v_e_1592_, v___y_1594_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__0___boxed(lean_object* v_e_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_){
_start:
{
lean_object* v_res_1606_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__0(v_e_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_);
v_res_1606_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1606_, 0, _res.v0);
}
lean_dec(v___y_1604_);
lean_dec_ref(v___y_1603_);
lean_dec(v___y_1602_);
lean_dec_ref(v___y_1601_);
return v_res_1606_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__1___redArg(lean_object* v_mvarId_1607_, lean_object* v_x_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_){
_start:
{
lean_object* v___y_1614_; uint8_t v___y_1615_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1607_, v_x_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_);
v___y_1614_ = _res.v0;
v___y_1615_ = _res.v1;
}
if (v___y_1615_ == 0)
{
uint8_t v_tag_1616_; 
v_tag_1616_ = 0;
struct lean_results_1 _res = {v___y_1614_, v_tag_1616_};
return _res;
}
else
{
uint8_t v_tag_1617_; 
v_tag_1617_ = 1;
struct lean_results_1 _res = {v___y_1614_, v_tag_1617_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__1___redArg___boxed(lean_object* v_mvarId_1618_, lean_object* v_x_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_){
_start:
{
lean_object* v_res_1625_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__1___redArg(v_mvarId_1618_, v_x_1619_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_);
v_res_1625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1625_, 0, _res.v0);
}
lean_dec(v___y_1623_);
lean_dec_ref(v___y_1622_);
lean_dec(v___y_1621_);
lean_dec_ref(v___y_1620_);
return v_res_1625_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__1(lean_object* v_00_u03b1_1626_, lean_object* v_mvarId_1627_, lean_object* v_x_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__1___redArg(v_mvarId_1627_, v_x_1628_, v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__1___boxed(lean_object* v_00_u03b1_1636_, lean_object* v_mvarId_1637_, lean_object* v_x_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_){
_start:
{
lean_object* v_res_1644_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__1(v_00_u03b1_1636_, v_mvarId_1637_, v_x_1638_, v___y_1639_, v___y_1640_, v___y_1641_, v___y_1642_);
v_res_1644_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1644_, 0, _res.v0);
}
lean_dec(v___y_1642_);
lean_dec_ref(v___y_1641_);
lean_dec(v___y_1640_);
lean_dec_ref(v___y_1639_);
return v_res_1644_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__3___redArg(lean_object* v_msg_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_){
_start:
{
lean_object* v_ref_1651_; lean_object* v___y_1652_; uint8_t v___y_1653_; lean_object* v___x_1654_; uint8_t v_tag_1655_; 
v_ref_1651_ = lean_ctor_get(v___y_1648_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00__private_Lean_Util_Trace_0__Lean_addTraceNode___at___00__private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2_spec__2_spec__5(v_msg_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_);
v___y_1652_ = _res.v0;
v___y_1653_ = _res.v1;
}
lean_inc(v_ref_1651_);
v___x_1654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1654_, 0, v_ref_1651_);
lean_ctor_set(v___x_1654_, 1, v___y_1652_);
v_tag_1655_ = 1;
struct lean_results_1 _res = {v___x_1654_, v_tag_1655_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__3___redArg___boxed(lean_object* v_msg_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_){
_start:
{
lean_object* v_res_1662_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__3___redArg(v_msg_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_);
v_res_1662_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1662_, 0, _res.v0);
}
lean_dec(v___y_1660_);
lean_dec_ref(v___y_1659_);
lean_dec(v___y_1658_);
lean_dec_ref(v___y_1657_);
return v_res_1662_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__2(lean_object* v_x_1663_, lean_object* v_x_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_){
_start:
{
if (!lean_is_scalar(v_x_1663_))
{
lean_object* v_head_1672_; lean_object* v_tail_1673_; lean_object* v___x_1675_; uint8_t v_isShared_1676_; uint8_t v_isSharedCheck_1687_; 
v_head_1672_ = lean_ctor_get(v_x_1663_, 0);
v_tail_1673_ = lean_ctor_get(v_x_1663_, 1);
v_isSharedCheck_1687_ = !lean_is_exclusive(v_x_1663_);
if (v_isSharedCheck_1687_ == 0)
{
v___x_1675_ = v_x_1663_;
v_isShared_1676_ = v_isSharedCheck_1687_;
goto v_resetjp_1674_;
}
else
{
lean_inc(v_tail_1673_);
lean_inc(v_head_1672_);
lean_dec(v_x_1663_);
v___x_1675_ = lean_box(0);
v_isShared_1676_ = v_isSharedCheck_1687_;
goto v_resetjp_1674_;
}
v_resetjp_1674_:
{
lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___y_1679_; uint8_t v___y_1680_; 
lean_inc(v_head_1672_);
v___x_1677_ = l_Lean_Expr_mvar___override(v_head_1672_);
v___x_1678_ = lean_alloc_closure((void*)(l_Lean_instantiateMVars___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__0___boxed), 6, 1);
lean_closure_set(v___x_1678_, 0, v___x_1677_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__1___redArg(v_head_1672_, v___x_1678_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_);
v___y_1679_ = _res.v0;
v___y_1680_ = _res.v1;
}
if (v___y_1680_ == 0)
{
lean_object* v___x_1682_; 
if (v_isShared_1676_ == 0)
{
lean_ctor_set(v___x_1675_, 1, v_x_1664_);
lean_ctor_set(v___x_1675_, 0, v___y_1679_);
v___x_1682_ = v___x_1675_;
goto v_reusejp_1681_;
}
else
{
lean_object* v_reuseFailAlloc_1685_; 
v_reuseFailAlloc_1685_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1685_, 0, v___y_1679_);
lean_ctor_set(v_reuseFailAlloc_1685_, 1, v_x_1664_);
v___x_1682_ = v_reuseFailAlloc_1685_;
goto v_reusejp_1681_;
}
v_reusejp_1681_:
{
v_x_1663_ = v_tail_1673_;
v_x_1664_ = v___x_1682_;
goto _start;
}
}
else
{
uint8_t v_tag_1686_; 
lean_del_object(v___x_1675_);
lean_dec(v_tail_1673_);
lean_dec(v_x_1664_);
v_tag_1686_ = 1;
struct lean_results_1 _res = {v___y_1679_, v_tag_1686_};
return _res;
}
}
}
else
{
lean_object* v___x_1670_; uint8_t v_tag_1671_; 
v___x_1670_ = l_List_reverse___redArg(v_x_1664_);
v_tag_1671_ = 0;
struct lean_results_1 _res = {v___x_1670_, v_tag_1671_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__2___boxed(lean_object* v_x_1688_, lean_object* v_x_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_){
_start:
{
lean_object* v_res_1695_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__2(v_x_1688_, v_x_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_);
v_res_1695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1695_, 0, _res.v0);
}
lean_dec(v___y_1693_);
lean_dec_ref(v___y_1692_);
lean_dec(v___y_1691_);
lean_dec_ref(v___y_1690_);
return v_res_1695_;
}
}
static lean_object* _init_l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1697_; lean_object* v___x_1698_; 
v___x_1697_ = ((lean_object*)(l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0___closed__0));
v___x_1698_ = l_Lean_stringToMessageData(v___x_1697_);
return v___x_1698_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0(lean_object* v_test_1699_, lean_object* v_proc_1700_, lean_object* v_orig_1701_, lean_object* v_goals_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_){
_start:
{
lean_object* v___x_1708_; lean_object* v___y_1709_; uint8_t v___y_1710_; 
v___x_1708_ = lean_box(0);
lean_inc(v_orig_1701_);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__2(v_orig_1701_, v___x_1708_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_);
v___y_1709_ = _res.v0;
v___y_1710_ = _res.v1;
}
if (v___y_1710_ == 0)
{
lean_object* v___x_1711_; 
lean_inc(v___y_1706_);
lean_inc_ref(v___y_1705_);
lean_inc(v___y_1704_);
lean_inc_ref(v___y_1703_);
v___x_1711_ = lean_apply_6(v_test_1699_, v___y_1709_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_, lean_box(0));
if (lean_ptr_tag(v___x_1711_) == 0)
{
lean_object* v_a_1712_; uint8_t v___x_1713_; 
v_a_1712_ = lean_ctor_get(v___x_1711_, 0);
lean_inc(v_a_1712_);
lean_dec_ref_known(v___x_1711_, 1);
v___x_1713_ = lean_unbox(v_a_1712_);
lean_dec(v_a_1712_);
if (v___x_1713_ == 0)
{
lean_object* v___x_1714_; lean_object* v___y_1715_; uint8_t v___y_1716_; uint8_t v_tag_1717_; 
lean_dec(v_goals_1702_);
lean_dec(v_orig_1701_);
lean_dec_ref(v_proc_1700_);
v___x_1714_ = lean_obj_once(&l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0___closed__1, &l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0___closed__1_once, _init_l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__3___redArg(v___x_1714_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_);
v___y_1715_ = _res.v0;
v___y_1716_ = _res.v1;
}
v_tag_1717_ = 1;
struct lean_results_1 _res = {v___y_1715_, v_tag_1717_};
return _res;
}
else
{
lean_object* v___x_1718_; 
lean_inc(v___y_1706_);
lean_inc_ref(v___y_1705_);
lean_inc(v___y_1704_);
lean_inc_ref(v___y_1703_);
v___x_1718_ = lean_apply_7(v_proc_1700_, v_orig_1701_, v_goals_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1718_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1718_);
lean_dec_ref(v___x_1718_);
return _res;
}
}
else
{
lean_object* v_a_1719_; uint8_t v_tag_1720_; 
lean_dec(v_goals_1702_);
lean_dec(v_orig_1701_);
lean_dec_ref(v_proc_1700_);
v_a_1719_ = lean_ctor_get(v___x_1711_, 0);
lean_inc(v_a_1719_);
lean_dec_ref_known(v___x_1711_, 1);
v_tag_1720_ = 1;
struct lean_results_1 _res = {v_a_1719_, v_tag_1720_};
return _res;
}
}
else
{
uint8_t v_tag_1721_; 
lean_dec(v_goals_1702_);
lean_dec(v_orig_1701_);
lean_dec_ref(v_proc_1700_);
lean_dec_ref(v_test_1699_);
v_tag_1721_ = 1;
struct lean_results_1 _res = {v___y_1709_, v_tag_1721_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0___boxed(lean_object* v_test_1722_, lean_object* v_proc_1723_, lean_object* v_orig_1724_, lean_object* v_goals_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_){
_start:
{
lean_object* v_res_1731_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0(v_test_1722_, v_proc_1723_, v_orig_1724_, v_goals_1725_, v___y_1726_, v___y_1727_, v___y_1728_, v___y_1729_);
v_res_1731_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1731_, 0, _res.v0);
}
lean_dec(v___y_1729_);
lean_dec_ref(v___y_1728_);
lean_dec(v___y_1727_);
lean_dec_ref(v___y_1726_);
return v_res_1731_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions(lean_object* v_cfg_1732_, lean_object* v_test_1733_){
_start:
{
lean_object* v_toApplyRulesConfig_1734_; lean_object* v_toBacktrackConfig_1735_; uint8_t v_backtracking_1736_; uint8_t v_intro_1737_; uint8_t v_constructor_1738_; uint8_t v_suggestions_1739_; lean_object* v___x_1741_; uint8_t v_isShared_1742_; uint8_t v_isSharedCheck_1771_; 
v_toApplyRulesConfig_1734_ = lean_ctor_get(v_cfg_1732_, 0);
lean_inc_ref(v_toApplyRulesConfig_1734_);
v_toBacktrackConfig_1735_ = lean_ctor_get(v_toApplyRulesConfig_1734_, 0);
lean_inc_ref(v_toBacktrackConfig_1735_);
v_backtracking_1736_ = lean_ctor_get_uint8(v_cfg_1732_, sizeof(void*)*1);
v_intro_1737_ = lean_ctor_get_uint8(v_cfg_1732_, sizeof(void*)*1 + 1);
v_constructor_1738_ = lean_ctor_get_uint8(v_cfg_1732_, sizeof(void*)*1 + 2);
v_suggestions_1739_ = lean_ctor_get_uint8(v_cfg_1732_, sizeof(void*)*1 + 3);
v_isSharedCheck_1771_ = !lean_is_exclusive(v_cfg_1732_);
if (v_isSharedCheck_1771_ == 0)
{
lean_object* v_unused_1772_; 
v_unused_1772_ = lean_ctor_get(v_cfg_1732_, 0);
lean_dec(v_unused_1772_);
v___x_1741_ = v_cfg_1732_;
v_isShared_1742_ = v_isSharedCheck_1771_;
goto v_resetjp_1740_;
}
else
{
lean_dec(v_cfg_1732_);
v___x_1741_ = lean_box(0);
v_isShared_1742_ = v_isSharedCheck_1771_;
goto v_resetjp_1740_;
}
v_resetjp_1740_:
{
lean_object* v_toApplyConfig_1743_; uint8_t v_transparency_1744_; uint8_t v_symm_1745_; uint8_t v_exfalso_1746_; lean_object* v___x_1748_; uint8_t v_isShared_1749_; uint8_t v_isSharedCheck_1769_; 
v_toApplyConfig_1743_ = lean_ctor_get(v_toApplyRulesConfig_1734_, 1);
v_transparency_1744_ = lean_ctor_get_uint8(v_toApplyRulesConfig_1734_, sizeof(void*)*2);
v_symm_1745_ = lean_ctor_get_uint8(v_toApplyRulesConfig_1734_, sizeof(void*)*2 + 1);
v_exfalso_1746_ = lean_ctor_get_uint8(v_toApplyRulesConfig_1734_, sizeof(void*)*2 + 2);
v_isSharedCheck_1769_ = !lean_is_exclusive(v_toApplyRulesConfig_1734_);
if (v_isSharedCheck_1769_ == 0)
{
lean_object* v_unused_1770_; 
v_unused_1770_ = lean_ctor_get(v_toApplyRulesConfig_1734_, 0);
lean_dec(v_unused_1770_);
v___x_1748_ = v_toApplyRulesConfig_1734_;
v_isShared_1749_ = v_isSharedCheck_1769_;
goto v_resetjp_1747_;
}
else
{
lean_inc(v_toApplyConfig_1743_);
lean_dec(v_toApplyRulesConfig_1734_);
v___x_1748_ = lean_box(0);
v_isShared_1749_ = v_isSharedCheck_1769_;
goto v_resetjp_1747_;
}
v_resetjp_1747_:
{
lean_object* v_maxDepth_1750_; lean_object* v_proc_1751_; lean_object* v_suspend_1752_; lean_object* v_discharge_1753_; uint8_t v_commitIndependentGoals_1754_; lean_object* v___x_1756_; uint8_t v_isShared_1757_; uint8_t v_isSharedCheck_1768_; 
v_maxDepth_1750_ = lean_ctor_get(v_toBacktrackConfig_1735_, 0);
v_proc_1751_ = lean_ctor_get(v_toBacktrackConfig_1735_, 1);
v_suspend_1752_ = lean_ctor_get(v_toBacktrackConfig_1735_, 2);
v_discharge_1753_ = lean_ctor_get(v_toBacktrackConfig_1735_, 3);
v_commitIndependentGoals_1754_ = lean_ctor_get_uint8(v_toBacktrackConfig_1735_, sizeof(void*)*4);
v_isSharedCheck_1768_ = !lean_is_exclusive(v_toBacktrackConfig_1735_);
if (v_isSharedCheck_1768_ == 0)
{
v___x_1756_ = v_toBacktrackConfig_1735_;
v_isShared_1757_ = v_isSharedCheck_1768_;
goto v_resetjp_1755_;
}
else
{
lean_inc(v_discharge_1753_);
lean_inc(v_suspend_1752_);
lean_inc(v_proc_1751_);
lean_inc(v_maxDepth_1750_);
lean_dec(v_toBacktrackConfig_1735_);
v___x_1756_ = lean_box(0);
v_isShared_1757_ = v_isSharedCheck_1768_;
goto v_resetjp_1755_;
}
v_resetjp_1755_:
{
lean_object* v___f_1758_; lean_object* v___x_1760_; 
v___f_1758_ = lean_alloc_closure((void*)(l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1758_, 0, v_test_1733_);
lean_closure_set(v___f_1758_, 1, v_proc_1751_);
if (v_isShared_1757_ == 0)
{
lean_ctor_set(v___x_1756_, 1, v___f_1758_);
v___x_1760_ = v___x_1756_;
goto v_reusejp_1759_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v_maxDepth_1750_);
lean_ctor_set(v_reuseFailAlloc_1767_, 1, v___f_1758_);
lean_ctor_set(v_reuseFailAlloc_1767_, 2, v_suspend_1752_);
lean_ctor_set(v_reuseFailAlloc_1767_, 3, v_discharge_1753_);
lean_ctor_set_uint8(v_reuseFailAlloc_1767_, sizeof(void*)*4, v_commitIndependentGoals_1754_);
v___x_1760_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1759_;
}
v_reusejp_1759_:
{
lean_object* v___x_1762_; 
if (v_isShared_1749_ == 0)
{
lean_ctor_set(v___x_1748_, 0, v___x_1760_);
v___x_1762_ = v___x_1748_;
goto v_reusejp_1761_;
}
else
{
lean_object* v_reuseFailAlloc_1766_; 
v_reuseFailAlloc_1766_ = lean_alloc_ctor(0, 2, 3);
lean_ctor_set(v_reuseFailAlloc_1766_, 0, v___x_1760_);
lean_ctor_set(v_reuseFailAlloc_1766_, 1, v_toApplyConfig_1743_);
lean_ctor_set_uint8(v_reuseFailAlloc_1766_, sizeof(void*)*2, v_transparency_1744_);
lean_ctor_set_uint8(v_reuseFailAlloc_1766_, sizeof(void*)*2 + 1, v_symm_1745_);
lean_ctor_set_uint8(v_reuseFailAlloc_1766_, sizeof(void*)*2 + 2, v_exfalso_1746_);
v___x_1762_ = v_reuseFailAlloc_1766_;
goto v_reusejp_1761_;
}
v_reusejp_1761_:
{
lean_object* v___x_1764_; 
if (v_isShared_1742_ == 0)
{
lean_ctor_set(v___x_1741_, 0, v___x_1762_);
v___x_1764_ = v___x_1741_;
goto v_reusejp_1763_;
}
else
{
lean_object* v_reuseFailAlloc_1765_; 
v_reuseFailAlloc_1765_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v_reuseFailAlloc_1765_, 0, v___x_1762_);
lean_ctor_set_uint8(v_reuseFailAlloc_1765_, sizeof(void*)*1, v_backtracking_1736_);
lean_ctor_set_uint8(v_reuseFailAlloc_1765_, sizeof(void*)*1 + 1, v_intro_1737_);
lean_ctor_set_uint8(v_reuseFailAlloc_1765_, sizeof(void*)*1 + 2, v_constructor_1738_);
lean_ctor_set_uint8(v_reuseFailAlloc_1765_, sizeof(void*)*1 + 3, v_suggestions_1739_);
v___x_1764_ = v_reuseFailAlloc_1765_;
goto v_reusejp_1763_;
}
v_reusejp_1763_:
{
return v___x_1764_;
}
}
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__3(lean_object* v_00_u03b1_1773_, lean_object* v_msg_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__3___redArg(v_msg_1774_, v___y_1775_, v___y_1776_, v___y_1777_, v___y_1778_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__3___boxed(lean_object* v_00_u03b1_1782_, lean_object* v_msg_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_){
_start:
{
lean_object* v_res_1789_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__3(v_00_u03b1_1782_, v_msg_1783_, v___y_1784_, v___y_1785_, v___y_1786_, v___y_1787_);
v_res_1789_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1789_, 0, _res.v0);
}
lean_dec(v___y_1787_);
lean_dec_ref(v___y_1786_);
lean_dec(v___y_1785_);
lean_dec_ref(v___y_1784_);
return v_res_1789_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testSolutions_spec__0(lean_object* v_x_1790_){
_start:
{
if (!lean_is_scalar(v_x_1790_))
{
lean_object* v_head_1792_; lean_object* v_tail_1793_; uint8_t v___x_1794_; 
v_head_1792_ = lean_ctor_get(v_x_1790_, 0);
v_tail_1793_ = lean_ctor_get(v_x_1790_, 1);
v___x_1794_ = l_Lean_Expr_hasMVar(v_head_1792_);
if (v___x_1794_ == 0)
{
v_x_1790_ = v_tail_1793_;
goto _start;
}
else
{
return v___x_1794_;
}
}
else
{
uint8_t v___x_1791_; 
v___x_1791_ = 0;
return v___x_1791_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testSolutions_spec__0___boxed(lean_object* v_x_1796_){
_start:
{
uint8_t v_res_1797_; lean_object* v_r_1798_; 
v_res_1797_ = l_List_any___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testSolutions_spec__0(v_x_1796_);
lean_dec(v_x_1796_);
v_r_1798_ = lean_box(v_res_1797_);
return v_r_1798_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_testSolutions___lam__0(lean_object* v_test_1799_, lean_object* v_sols_1800_, lean_object* v___y_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_){
_start:
{
uint8_t v___x_1806_; 
v___x_1806_ = l_List_any___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testSolutions_spec__0(v_sols_1800_);
if (v___x_1806_ == 0)
{
lean_object* v___x_1807_; 
lean_inc(v___y_1804_);
lean_inc_ref(v___y_1803_);
lean_inc(v___y_1802_);
lean_inc_ref(v___y_1801_);
v___x_1807_ = lean_apply_6(v_test_1799_, v_sols_1800_, v___y_1801_, v___y_1802_, v___y_1803_, v___y_1804_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1807_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1807_);
lean_dec_ref(v___x_1807_);
return _res;
}
else
{
uint8_t v_tag_1808_; lean_object* v___x_1809_; 
lean_dec(v_sols_1800_);
lean_dec_ref(v_test_1799_);
v_tag_1808_ = 0;
v___x_1809_ = lean_box(v___x_1806_);
struct lean_results_1 _res = {v___x_1809_, v_tag_1808_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_testSolutions___lam__0___boxed(lean_object* v_test_1810_, lean_object* v_sols_1811_, lean_object* v___y_1812_, lean_object* v___y_1813_, lean_object* v___y_1814_, lean_object* v___y_1815_, lean_object* v___y_1816_){
_start:
{
lean_object* v_res_1817_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_SolveByElimConfig_testSolutions___lam__0(v_test_1810_, v_sols_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v_res_1817_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1817_, 0, _res.v0);
}
lean_dec(v___y_1815_);
lean_dec_ref(v___y_1814_);
lean_dec(v___y_1813_);
lean_dec_ref(v___y_1812_);
return v_res_1817_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_testSolutions(lean_object* v_cfg_1818_, lean_object* v_test_1819_){
_start:
{
lean_object* v___f_1820_; lean_object* v___x_1821_; 
v___f_1820_ = lean_alloc_closure((void*)(l_Lean_Meta_SolveByElim_SolveByElimConfig_testSolutions___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1820_, 0, v_test_1819_);
v___x_1821_ = l_Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions(v_cfg_1818_, v___f_1820_);
return v___x_1821_;
}
}
LEAN_EXPORT uint8_t l_List_any___at___00Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll_spec__0(lean_object* v_e_1822_, lean_object* v_x_1823_){
_start:
{
if (!lean_is_scalar(v_x_1823_))
{
lean_object* v_head_1825_; lean_object* v_tail_1826_; uint8_t v___x_1827_; 
v_head_1825_ = lean_ctor_get(v_x_1823_, 0);
v_tail_1826_ = lean_ctor_get(v_x_1823_, 1);
lean_inc_ref(v_e_1822_);
v___x_1827_ = l_Lean_Expr_occurs(v_e_1822_, v_head_1825_);
if (v___x_1827_ == 0)
{
v_x_1823_ = v_tail_1826_;
goto _start;
}
else
{
lean_dec_ref(v_e_1822_);
return v___x_1827_;
}
}
else
{
uint8_t v___x_1824_; 
lean_dec_ref(v_e_1822_);
v___x_1824_ = 0;
return v___x_1824_;
}
}
}
LEAN_EXPORT lean_object* l_List_any___at___00Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll_spec__0___boxed(lean_object* v_e_1829_, lean_object* v_x_1830_){
_start:
{
uint8_t v_res_1831_; lean_object* v_r_1832_; 
v_res_1831_ = l_List_any___at___00Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll_spec__0(v_e_1829_, v_x_1830_);
lean_dec(v_x_1830_);
v_r_1832_ = lean_box(v_res_1831_);
return v_r_1832_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll_spec__1(lean_object* v_sols_1833_, lean_object* v_x_1834_){
_start:
{
if (!lean_is_scalar(v_x_1834_))
{
lean_object* v_head_1836_; lean_object* v_tail_1837_; uint8_t v___x_1838_; 
v_head_1836_ = lean_ctor_get(v_x_1834_, 0);
lean_inc(v_head_1836_);
v_tail_1837_ = lean_ctor_get(v_x_1834_, 1);
lean_inc(v_tail_1837_);
lean_dec_ref_known(v_x_1834_, 2);
v___x_1838_ = l_List_any___at___00Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll_spec__0(v_head_1836_, v_sols_1833_);
if (v___x_1838_ == 0)
{
lean_dec(v_tail_1837_);
return v___x_1838_;
}
else
{
v_x_1834_ = v_tail_1837_;
goto _start;
}
}
else
{
uint8_t v___x_1835_; 
v___x_1835_ = 1;
return v___x_1835_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll_spec__1___boxed(lean_object* v_sols_1840_, lean_object* v_x_1841_){
_start:
{
uint8_t v_res_1842_; lean_object* v_r_1843_; 
v_res_1842_ = l_List_all___at___00Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll_spec__1(v_sols_1840_, v_x_1841_);
lean_dec(v_sols_1840_);
v_r_1843_ = lean_box(v_res_1842_);
return v_r_1843_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll___lam__0(lean_object* v_use_1844_, lean_object* v_sols_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_){
_start:
{
uint8_t v___x_1851_; uint8_t v_tag_1852_; lean_object* v___x_1853_; 
v___x_1851_ = l_List_all___at___00Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll_spec__1(v_sols_1845_, v_use_1844_);
v_tag_1852_ = 0;
v___x_1853_ = lean_box(v___x_1851_);
struct lean_results_1 _res = {v___x_1853_, v_tag_1852_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll___lam__0___boxed(lean_object* v_use_1854_, lean_object* v_sols_1855_, lean_object* v___y_1856_, lean_object* v___y_1857_, lean_object* v___y_1858_, lean_object* v___y_1859_, lean_object* v___y_1860_){
_start:
{
lean_object* v_res_1861_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll___lam__0(v_use_1854_, v_sols_1855_, v___y_1856_, v___y_1857_, v___y_1858_, v___y_1859_);
v_res_1861_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1861_, 0, _res.v0);
}
lean_dec(v___y_1859_);
lean_dec_ref(v___y_1858_);
lean_dec(v___y_1857_);
lean_dec_ref(v___y_1856_);
lean_dec(v_sols_1855_);
return v_res_1861_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll(lean_object* v_cfg_1862_, lean_object* v_use_1863_){
_start:
{
lean_object* v___f_1864_; lean_object* v___x_1865_; 
v___f_1864_ = lean_alloc_closure((void*)(l_Lean_Meta_SolveByElim_SolveByElimConfig_requireUsingAll___lam__0___boxed), 7, 1);
lean_closure_set(v___f_1864_, 0, v_use_1863_);
v___x_1865_ = l_Lean_Meta_SolveByElim_SolveByElimConfig_testSolutions(v_cfg_1862_, v___f_1864_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_SolveByElimConfig_processOptions(lean_object* v_cfg_1866_){
_start:
{
lean_object* v___y_1868_; lean_object* v_toApplyRulesConfig_1869_; uint8_t v_backtracking_1870_; uint8_t v_intro_1871_; uint8_t v_constructor_1872_; uint8_t v_suggestions_1873_; uint8_t v_intro_1877_; 
v_intro_1877_ = lean_ctor_get_uint8(v_cfg_1866_, sizeof(void*)*1 + 1);
if (v_intro_1877_ == 0)
{
lean_object* v_toApplyRulesConfig_1878_; uint8_t v_backtracking_1879_; uint8_t v_constructor_1880_; uint8_t v_suggestions_1881_; 
v_toApplyRulesConfig_1878_ = lean_ctor_get(v_cfg_1866_, 0);
lean_inc_ref(v_toApplyRulesConfig_1878_);
v_backtracking_1879_ = lean_ctor_get_uint8(v_cfg_1866_, sizeof(void*)*1);
v_constructor_1880_ = lean_ctor_get_uint8(v_cfg_1866_, sizeof(void*)*1 + 2);
v_suggestions_1881_ = lean_ctor_get_uint8(v_cfg_1866_, sizeof(void*)*1 + 3);
v___y_1868_ = v_cfg_1866_;
v_toApplyRulesConfig_1869_ = v_toApplyRulesConfig_1878_;
v_backtracking_1870_ = v_backtracking_1879_;
v_intro_1871_ = v_intro_1877_;
v_constructor_1872_ = v_constructor_1880_;
v_suggestions_1873_ = v_suggestions_1881_;
goto v___jp_1867_;
}
else
{
lean_object* v_toApplyRulesConfig_1882_; uint8_t v_backtracking_1883_; uint8_t v_constructor_1884_; uint8_t v_suggestions_1885_; lean_object* v___x_1887_; uint8_t v_isShared_1888_; uint8_t v_isSharedCheck_1899_; 
v_toApplyRulesConfig_1882_ = lean_ctor_get(v_cfg_1866_, 0);
v_backtracking_1883_ = lean_ctor_get_uint8(v_cfg_1866_, sizeof(void*)*1);
v_constructor_1884_ = lean_ctor_get_uint8(v_cfg_1866_, sizeof(void*)*1 + 2);
v_suggestions_1885_ = lean_ctor_get_uint8(v_cfg_1866_, sizeof(void*)*1 + 3);
v_isSharedCheck_1899_ = !lean_is_exclusive(v_cfg_1866_);
if (v_isSharedCheck_1899_ == 0)
{
v___x_1887_ = v_cfg_1866_;
v_isShared_1888_ = v_isSharedCheck_1899_;
goto v_resetjp_1886_;
}
else
{
lean_inc(v_toApplyRulesConfig_1882_);
lean_dec(v_cfg_1866_);
v___x_1887_ = lean_box(0);
v_isShared_1888_ = v_isSharedCheck_1899_;
goto v_resetjp_1886_;
}
v_resetjp_1886_:
{
uint8_t v___x_1889_; lean_object* v___x_1891_; 
v___x_1889_ = 0;
if (v_isShared_1888_ == 0)
{
v___x_1891_ = v___x_1887_;
goto v_reusejp_1890_;
}
else
{
lean_object* v_reuseFailAlloc_1898_; 
v_reuseFailAlloc_1898_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v_reuseFailAlloc_1898_, 0, v_toApplyRulesConfig_1882_);
lean_ctor_set_uint8(v_reuseFailAlloc_1898_, sizeof(void*)*1, v_backtracking_1883_);
lean_ctor_set_uint8(v_reuseFailAlloc_1898_, sizeof(void*)*1 + 2, v_constructor_1884_);
lean_ctor_set_uint8(v_reuseFailAlloc_1898_, sizeof(void*)*1 + 3, v_suggestions_1885_);
v___x_1891_ = v_reuseFailAlloc_1898_;
goto v_reusejp_1890_;
}
v_reusejp_1890_:
{
lean_object* v___x_1892_; lean_object* v_toApplyRulesConfig_1893_; uint8_t v_backtracking_1894_; uint8_t v_intro_1895_; uint8_t v_constructor_1896_; uint8_t v_suggestions_1897_; 
lean_ctor_set_uint8(v___x_1891_, sizeof(void*)*1 + 1, v___x_1889_);
v___x_1892_ = l_Lean_Meta_SolveByElim_SolveByElimConfig_introsAfter(v___x_1891_);
v_toApplyRulesConfig_1893_ = lean_ctor_get(v___x_1892_, 0);
lean_inc_ref(v_toApplyRulesConfig_1893_);
v_backtracking_1894_ = lean_ctor_get_uint8(v___x_1892_, sizeof(void*)*1);
v_intro_1895_ = lean_ctor_get_uint8(v___x_1892_, sizeof(void*)*1 + 1);
v_constructor_1896_ = lean_ctor_get_uint8(v___x_1892_, sizeof(void*)*1 + 2);
v_suggestions_1897_ = lean_ctor_get_uint8(v___x_1892_, sizeof(void*)*1 + 3);
v___y_1868_ = v___x_1892_;
v_toApplyRulesConfig_1869_ = v_toApplyRulesConfig_1893_;
v_backtracking_1870_ = v_backtracking_1894_;
v_intro_1871_ = v_intro_1895_;
v_constructor_1872_ = v_constructor_1896_;
v_suggestions_1873_ = v_suggestions_1897_;
goto v___jp_1867_;
}
}
}
v___jp_1867_:
{
if (v_constructor_1872_ == 0)
{
lean_dec_ref(v_toApplyRulesConfig_1869_);
return v___y_1868_;
}
else
{
uint8_t v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
lean_dec_ref(v___y_1868_);
v___x_1874_ = 0;
v___x_1875_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v___x_1875_, 0, v_toApplyRulesConfig_1869_);
lean_ctor_set_uint8(v___x_1875_, sizeof(void*)*1, v_backtracking_1870_);
lean_ctor_set_uint8(v___x_1875_, sizeof(void*)*1 + 1, v_intro_1871_);
lean_ctor_set_uint8(v___x_1875_, sizeof(void*)*1 + 2, v___x_1874_);
lean_ctor_set_uint8(v___x_1875_, sizeof(void*)*1 + 3, v_suggestions_1873_);
v___x_1876_ = l_Lean_Meta_SolveByElim_SolveByElimConfig_constructorAfter(v___x_1875_);
return v___x_1876_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_SolveByElim_elabContextLemmas_spec__0(lean_object* v_x_1900_, lean_object* v_x_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_){
_start:
{
if (!lean_is_scalar(v_x_1900_))
{
lean_object* v_head_1911_; lean_object* v_tail_1912_; lean_object* v___x_1914_; uint8_t v_isShared_1915_; uint8_t v_isSharedCheck_1925_; 
v_head_1911_ = lean_ctor_get(v_x_1900_, 0);
v_tail_1912_ = lean_ctor_get(v_x_1900_, 1);
v_isSharedCheck_1925_ = !lean_is_exclusive(v_x_1900_);
if (v_isSharedCheck_1925_ == 0)
{
v___x_1914_ = v_x_1900_;
v_isShared_1915_ = v_isSharedCheck_1925_;
goto v_resetjp_1913_;
}
else
{
lean_inc(v_tail_1912_);
lean_inc(v_head_1911_);
lean_dec(v_x_1900_);
v___x_1914_ = lean_box(0);
v_isShared_1915_ = v_isSharedCheck_1925_;
goto v_resetjp_1913_;
}
v_resetjp_1913_:
{
lean_object* v___x_1916_; 
lean_inc(v___y_1907_);
lean_inc_ref(v___y_1906_);
lean_inc(v___y_1905_);
lean_inc_ref(v___y_1904_);
lean_inc(v___y_1903_);
lean_inc_ref(v___y_1902_);
v___x_1916_ = lean_apply_7(v_head_1911_, v___y_1902_, v___y_1903_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_, lean_box(0));
if (lean_ptr_tag(v___x_1916_) == 0)
{
lean_object* v_a_1917_; lean_object* v___x_1919_; 
v_a_1917_ = lean_ctor_get(v___x_1916_, 0);
lean_inc(v_a_1917_);
lean_dec_ref_known(v___x_1916_, 1);
if (v_isShared_1915_ == 0)
{
lean_ctor_set(v___x_1914_, 1, v_x_1901_);
lean_ctor_set(v___x_1914_, 0, v_a_1917_);
v___x_1919_ = v___x_1914_;
goto v_reusejp_1918_;
}
else
{
lean_object* v_reuseFailAlloc_1922_; 
v_reuseFailAlloc_1922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1922_, 0, v_a_1917_);
lean_ctor_set(v_reuseFailAlloc_1922_, 1, v_x_1901_);
v___x_1919_ = v_reuseFailAlloc_1922_;
goto v_reusejp_1918_;
}
v_reusejp_1918_:
{
v_x_1900_ = v_tail_1912_;
v_x_1901_ = v___x_1919_;
goto _start;
}
}
else
{
lean_object* v_a_1923_; uint8_t v_tag_1924_; 
lean_del_object(v___x_1914_);
lean_dec(v_tail_1912_);
lean_dec(v_x_1901_);
v_a_1923_ = lean_ctor_get(v___x_1916_, 0);
lean_inc(v_a_1923_);
lean_dec_ref_known(v___x_1916_, 1);
v_tag_1924_ = 1;
struct lean_results_1 _res = {v_a_1923_, v_tag_1924_};
return _res;
}
}
}
else
{
lean_object* v___x_1909_; uint8_t v_tag_1910_; 
v___x_1909_ = l_List_reverse___redArg(v_x_1901_);
v_tag_1910_ = 0;
struct lean_results_1 _res = {v___x_1909_, v_tag_1910_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_SolveByElim_elabContextLemmas_spec__0___boxed(lean_object* v_x_1926_, lean_object* v_x_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_){
_start:
{
lean_object* v_res_1935_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_SolveByElim_elabContextLemmas_spec__0(v_x_1926_, v_x_1927_, v___y_1928_, v___y_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_);
v_res_1935_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1935_, 0, _res.v0);
}
lean_dec(v___y_1933_);
lean_dec_ref(v___y_1932_);
lean_dec(v___y_1931_);
lean_dec_ref(v___y_1930_);
lean_dec(v___y_1929_);
lean_dec_ref(v___y_1928_);
return v_res_1935_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_elabContextLemmas___lam__0(lean_object* v_ctx_1936_, lean_object* v_cfg_1937_, lean_object* v_lemmas_1938_, lean_object* v___y_1939_, lean_object* v___y_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_){
_start:
{
lean_object* v___x_1946_; 
lean_inc(v___y_1944_);
lean_inc_ref(v___y_1943_);
lean_inc(v___y_1942_);
lean_inc_ref(v___y_1941_);
lean_inc(v___y_1940_);
lean_inc_ref(v___y_1939_);
v___x_1946_ = lean_apply_8(v_ctx_1936_, v_cfg_1937_, v___y_1939_, v___y_1940_, v___y_1941_, v___y_1942_, v___y_1943_, v___y_1944_, lean_box(0));
if (lean_ptr_tag(v___x_1946_) == 0)
{
lean_object* v_a_1947_; lean_object* v___x_1948_; lean_object* v___y_1949_; uint8_t v___y_1950_; 
v_a_1947_ = lean_ctor_get(v___x_1946_, 0);
lean_inc(v_a_1947_);
lean_dec_ref_known(v___x_1946_, 1);
v___x_1948_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_SolveByElim_elabContextLemmas_spec__0(v_lemmas_1938_, v___x_1948_, v___y_1939_, v___y_1940_, v___y_1941_, v___y_1942_, v___y_1943_, v___y_1944_);
v___y_1949_ = _res.v0;
v___y_1950_ = _res.v1;
}
lean_dec(v___y_1944_);
lean_dec_ref(v___y_1943_);
lean_dec(v___y_1942_);
lean_dec_ref(v___y_1941_);
lean_dec(v___y_1940_);
lean_dec_ref(v___y_1939_);
if (v___y_1950_ == 0)
{
lean_object* v___x_1951_; uint8_t v_tag_1952_; 
v___x_1951_ = l_List_appendTR___redArg(v_a_1947_, v___y_1949_);
v_tag_1952_ = 0;
struct lean_results_1 _res = {v___x_1951_, v_tag_1952_};
return _res;
}
else
{
lean_dec(v_a_1947_);
struct lean_results_1 _res = {v___y_1949_, v___y_1950_};
return _res;
}
}
else
{
lean_dec(v___y_1944_);
lean_dec_ref(v___y_1943_);
lean_dec(v___y_1942_);
lean_dec_ref(v___y_1941_);
lean_dec(v___y_1940_);
lean_dec_ref(v___y_1939_);
lean_dec(v_lemmas_1938_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1946_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1946_);
lean_dec_ref(v___x_1946_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_elabContextLemmas___lam__0___boxed(lean_object* v_ctx_1953_, lean_object* v_cfg_1954_, lean_object* v_lemmas_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_){
_start:
{
lean_object* v_res_1963_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_elabContextLemmas___lam__0(v_ctx_1953_, v_cfg_1954_, v_lemmas_1955_, v___y_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_);
v_res_1963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1963_, 0, _res.v0);
}
return v_res_1963_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_SolveByElim_elabContextLemmas___lam__1(lean_object* v_x_1964_){
_start:
{
uint8_t v___x_1965_; 
v___x_1965_ = 0;
return v___x_1965_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_elabContextLemmas___lam__1___boxed(lean_object* v_x_1966_){
_start:
{
uint8_t v_res_1967_; lean_object* v_r_1968_; 
v_res_1967_ = l_Lean_Meta_SolveByElim_elabContextLemmas___lam__1(v_x_1966_);
lean_dec(v_x_1966_);
v_r_1968_ = lean_box(v_res_1967_);
return v_r_1968_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_elabContextLemmas___lam__2(lean_object* v___f_1969_, lean_object* v___x_1970_, lean_object* v___x_1971_, lean_object* v___y_1972_, lean_object* v___y_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_){
_start:
{
lean_object* v___y_1977_; uint8_t v___y_1978_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_TermElabM_run___redArg(v___f_1969_, v___x_1970_, v___x_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
v___y_1977_ = _res.v0;
v___y_1978_ = _res.v1;
}
if (v___y_1978_ == 0)
{
lean_object* v_fst_1979_; uint8_t v_tag_1980_; 
v_fst_1979_ = lean_ctor_get(v___y_1977_, 0);
lean_inc(v_fst_1979_);
lean_dec(v___y_1977_);
v_tag_1980_ = 0;
struct lean_results_1 _res = {v_fst_1979_, v_tag_1980_};
return _res;
}
else
{
uint8_t v_tag_1981_; 
v_tag_1981_ = 1;
struct lean_results_1 _res = {v___y_1977_, v_tag_1981_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_elabContextLemmas___lam__2___boxed(lean_object* v___f_1982_, lean_object* v___x_1983_, lean_object* v___x_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_){
_start:
{
lean_object* v_res_1990_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_elabContextLemmas___lam__2(v___f_1982_, v___x_1983_, v___x_1984_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_);
v_res_1990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1990_, 0, _res.v0);
}
lean_dec(v___y_1988_);
lean_dec_ref(v___y_1987_);
lean_dec(v___y_1986_);
lean_dec_ref(v___y_1985_);
return v_res_1990_;
}
}
static lean_object* _init_l_Lean_Meta_SolveByElim_elabContextLemmas___closed__3(void){
_start:
{
lean_object* v___x_2002_; lean_object* v___x_2003_; lean_object* v___x_2004_; lean_object* v___x_2005_; 
v___x_2002_ = l_Lean_Elab_Term_LocalNameIndex_empty;
v___x_2003_ = lean_box(1);
v___x_2004_ = lean_box(0);
v___x_2005_ = lean_alloc_ctor(0, 9, 0);
lean_ctor_set(v___x_2005_, 0, v___x_2004_);
lean_ctor_set(v___x_2005_, 1, v___x_2003_);
lean_ctor_set(v___x_2005_, 2, v___x_2004_);
lean_ctor_set(v___x_2005_, 3, v___x_2004_);
lean_ctor_set(v___x_2005_, 4, v___x_2004_);
lean_ctor_set(v___x_2005_, 5, v___x_2003_);
lean_ctor_set(v___x_2005_, 6, v___x_2004_);
lean_ctor_set(v___x_2005_, 7, v___x_2003_);
lean_ctor_set(v___x_2005_, 8, v___x_2002_);
return v___x_2005_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_elabContextLemmas(lean_object* v_cfg_2006_, lean_object* v_g_2007_, lean_object* v_lemmas_2008_, lean_object* v_ctx_2009_, lean_object* v_a_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_){
_start:
{
lean_object* v___f_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___f_2018_; 
v___f_2015_ = lean_alloc_closure((void*)(l_Lean_Meta_SolveByElim_elabContextLemmas___lam__0___boxed), 10, 3);
lean_closure_set(v___f_2015_, 0, v_ctx_2009_);
lean_closure_set(v___f_2015_, 1, v_cfg_2006_);
lean_closure_set(v___f_2015_, 2, v_lemmas_2008_);
v___x_2016_ = ((lean_object*)(l_Lean_Meta_SolveByElim_elabContextLemmas___closed__2));
v___x_2017_ = lean_obj_once(&l_Lean_Meta_SolveByElim_elabContextLemmas___closed__3, &l_Lean_Meta_SolveByElim_elabContextLemmas___closed__3_once, _init_l_Lean_Meta_SolveByElim_elabContextLemmas___closed__3);
v___f_2018_ = lean_alloc_closure((void*)(l_Lean_Meta_SolveByElim_elabContextLemmas___lam__2___boxed), 8, 3);
lean_closure_set(v___f_2018_, 0, v___f_2015_);
lean_closure_set(v___f_2018_, 1, v___x_2016_);
lean_closure_set(v___f_2018_, 2, v___x_2017_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__1___redArg(v_g_2007_, v___f_2018_, v_a_2010_, v_a_2011_, v_a_2012_, v_a_2013_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_elabContextLemmas___boxed(lean_object* v_cfg_2021_, lean_object* v_g_2022_, lean_object* v_lemmas_2023_, lean_object* v_ctx_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_){
_start:
{
lean_object* v_res_2030_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_elabContextLemmas(v_cfg_2021_, v_g_2022_, v_lemmas_2023_, v_ctx_2024_, v_a_2025_, v_a_2026_, v_a_2027_, v_a_2028_);
v_res_2030_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2030_, 0, _res.v0);
}
lean_dec(v_a_2028_);
lean_dec_ref(v_a_2027_);
lean_dec(v_a_2026_);
lean_dec_ref(v_a_2025_);
return v_res_2030_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyLemmas(lean_object* v_cfg_2031_, lean_object* v_lemmas_2032_, lean_object* v_ctx_2033_, lean_object* v_g_2034_, lean_object* v_a_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_){
_start:
{
lean_object* v___y_2040_; uint8_t v___y_2041_; 
lean_inc(v_g_2034_);
lean_inc_ref(v_cfg_2031_);
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_elabContextLemmas(v_cfg_2031_, v_g_2034_, v_lemmas_2032_, v_ctx_2033_, v_a_2035_, v_a_2036_, v_a_2037_, v_a_2038_);
v___y_2040_ = _res.v0;
v___y_2041_ = _res.v1;
}
if (v___y_2041_ == 0)
{
lean_object* v_toApplyRulesConfig_2042_; lean_object* v_toApplyConfig_2043_; uint8_t v_transparency_2044_; 
v_toApplyRulesConfig_2042_ = lean_ctor_get(v_cfg_2031_, 0);
lean_inc_ref(v_toApplyRulesConfig_2042_);
lean_dec_ref(v_cfg_2031_);
v_toApplyConfig_2043_ = lean_ctor_get(v_toApplyRulesConfig_2042_, 1);
lean_inc_ref(v_toApplyConfig_2043_);
v_transparency_2044_ = lean_ctor_get_uint8(v_toApplyRulesConfig_2042_, sizeof(void*)*2);
lean_dec_ref(v_toApplyRulesConfig_2042_);
return l_Lean_Meta_SolveByElim_applyTactics___redArg(v_toApplyConfig_2043_, v_transparency_2044_, v___y_2040_, v_g_2034_, v_a_2036_, v_a_2038_);
}
else
{
uint8_t v_tag_2047_; 
lean_dec(v_g_2034_);
lean_dec_ref(v_cfg_2031_);
v_tag_2047_ = 1;
struct lean_results_1 _res = {v___y_2040_, v_tag_2047_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyLemmas___boxed(lean_object* v_cfg_2048_, lean_object* v_lemmas_2049_, lean_object* v_ctx_2050_, lean_object* v_g_2051_, lean_object* v_a_2052_, lean_object* v_a_2053_, lean_object* v_a_2054_, lean_object* v_a_2055_, lean_object* v_a_2056_){
_start:
{
lean_object* v_res_2057_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_applyLemmas(v_cfg_2048_, v_lemmas_2049_, v_ctx_2050_, v_g_2051_, v_a_2052_, v_a_2053_, v_a_2054_, v_a_2055_);
v_res_2057_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2057_, 0, _res.v0);
}
lean_dec(v_a_2055_);
lean_dec_ref(v_a_2054_);
lean_dec(v_a_2053_);
lean_dec_ref(v_a_2052_);
return v_res_2057_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_applyFirstLemma(lean_object* v_cfg_2058_, lean_object* v_lemmas_2059_, lean_object* v_ctx_2060_, lean_object* v_g_2061_, lean_object* v_a_2062_, lean_object* v_a_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_){
_start:
{
lean_object* v___y_2067_; uint8_t v___y_2068_; 
lean_inc(v_g_2061_);
lean_inc_ref(v_cfg_2058_);
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_elabContextLemmas(v_cfg_2058_, v_g_2061_, v_lemmas_2059_, v_ctx_2060_, v_a_2062_, v_a_2063_, v_a_2064_, v_a_2065_);
v___y_2067_ = _res.v0;
v___y_2068_ = _res.v1;
}
if (v___y_2068_ == 0)
{
lean_object* v_toApplyRulesConfig_2069_; lean_object* v_toApplyConfig_2070_; uint8_t v_transparency_2071_; 
v_toApplyRulesConfig_2069_ = lean_ctor_get(v_cfg_2058_, 0);
lean_inc_ref(v_toApplyRulesConfig_2069_);
lean_dec_ref(v_cfg_2058_);
v_toApplyConfig_2070_ = lean_ctor_get(v_toApplyRulesConfig_2069_, 1);
lean_inc_ref(v_toApplyConfig_2070_);
v_transparency_2071_ = lean_ctor_get_uint8(v_toApplyRulesConfig_2069_, sizeof(void*)*2);
lean_dec_ref(v_toApplyRulesConfig_2069_);
return l_Lean_Meta_SolveByElim_applyFirst(v_toApplyConfig_2070_, v_transparency_2071_, v___y_2067_, v_g_2061_, v_a_2062_, v_a_2063_, v_a_2064_, v_a_2065_);
}
else
{
uint8_t v_tag_2074_; 
lean_dec(v_g_2061_);
lean_dec_ref(v_cfg_2058_);
v_tag_2074_ = 1;
struct lean_results_1 _res = {v___y_2067_, v_tag_2074_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_applyFirstLemma___boxed(lean_object* v_cfg_2075_, lean_object* v_lemmas_2076_, lean_object* v_ctx_2077_, lean_object* v_g_2078_, lean_object* v_a_2079_, lean_object* v_a_2080_, lean_object* v_a_2081_, lean_object* v_a_2082_, lean_object* v_a_2083_){
_start:
{
lean_object* v_res_2084_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_applyFirstLemma(v_cfg_2075_, v_lemmas_2076_, v_ctx_2077_, v_g_2078_, v_a_2079_, v_a_2080_, v_a_2081_, v_a_2082_);
v_res_2084_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2084_, 0, _res.v0);
}
lean_dec(v_a_2082_);
lean_dec_ref(v_a_2081_);
lean_dec(v_a_2080_);
lean_dec_ref(v_a_2079_);
return v_res_2084_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___redArg(lean_object* v_keys_2085_, lean_object* v_k_2086_, uint8_t v_miss_2087_, size_t v_i_2088_){
_start:
{
size_t v___x_2089_; uint8_t v___x_2090_; 
v___x_2089_ = lean_array_size(v_keys_2085_);
v___x_2090_ = lean_usize_dec_lt(v_i_2088_, v___x_2089_);
if (v___x_2090_ == 0)
{
return v_miss_2087_;
}
else
{
lean_object* v_key_2091_; uint8_t v___x_2092_; 
v_key_2091_ = lean_array_uget_borrowed(v_keys_2085_, v_i_2088_);
v___x_2092_ = l_Lean_instBEqMVarId_beq(v_k_2086_, v_key_2091_);
if (v___x_2092_ == 0)
{
size_t v___x_2093_; size_t v___x_2094_; 
v___x_2093_ = ((size_t)1ULL);
v___x_2094_ = lean_usize_add(v_i_2088_, v___x_2093_);
v_i_2088_ = v___x_2094_;
goto _start;
}
else
{
return v___x_2092_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___redArg___boxed(lean_object* v_keys_2096_, lean_object* v_k_2097_, lean_object* v_miss_2098_, lean_object* v_i_2099_){
_start:
{
uint8_t v_miss_boxed_2100_; size_t v_i_boxed_2101_; uint8_t v_res_2102_; lean_object* v_r_2103_; 
v_miss_boxed_2100_ = lean_unbox(v_miss_2098_);
v_i_boxed_2101_ = lean_unbox_usize(v_i_2099_);
lean_dec(v_i_2099_);
v_res_2102_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___redArg(v_keys_2096_, v_k_2097_, v_miss_boxed_2100_, v_i_boxed_2101_);
lean_dec(v_k_2097_);
lean_dec_ref(v_keys_2096_);
v_r_2103_ = lean_box(v_res_2102_);
return v_r_2103_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(lean_object* v_x_2104_, size_t v_x_2105_, lean_object* v_x_2106_){
_start:
{
if (lean_ptr_tag(v_x_2104_) == 0)
{
lean_object* v_es_2107_; lean_object* v___x_2108_; size_t v___x_2109_; size_t v___x_2110_; lean_object* v_j_2111_; lean_object* v___x_2112_; 
v_es_2107_ = lean_ctor_get(v_x_2104_, 0);
v___x_2108_ = lean_box(2);
v___x_2109_ = ((size_t)31ULL);
v___x_2110_ = lean_usize_land(v_x_2105_, v___x_2109_);
v_j_2111_ = lean_usize_to_nat(v___x_2110_);
v___x_2112_ = lean_array_get_borrowed(v___x_2108_, v_es_2107_, v_j_2111_);
lean_dec(v_j_2111_);
switch(lean_obj_tag(v___x_2112_))
{
case 0:
{
lean_object* v_key_2113_; uint8_t v___x_2114_; 
v_key_2113_ = lean_ctor_get(v___x_2112_, 0);
v___x_2114_ = l_Lean_instBEqMVarId_beq(v_x_2106_, v_key_2113_);
return v___x_2114_;
}
case 1:
{
lean_object* v_node_2115_; size_t v___x_2116_; size_t v___x_2117_; 
v_node_2115_ = lean_ctor_get(v___x_2112_, 0);
v___x_2116_ = ((size_t)5ULL);
v___x_2117_ = lean_usize_shift_right(v_x_2105_, v___x_2116_);
v_x_2104_ = v_node_2115_;
v_x_2105_ = v___x_2117_;
goto _start;
}
case 2:
{
uint8_t v___x_2119_; 
v___x_2119_ = 0;
return v___x_2119_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2120_; uint8_t v___x_2121_; size_t v_i_2122_; uint8_t v___x_2123_; 
v_ks_2120_ = lean_ctor_get(v_x_2104_, 0);
v___x_2121_ = 0;
v_i_2122_ = ((size_t)0ULL);
v___x_2123_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___redArg(v_ks_2120_, v_x_2106_, v___x_2121_, v_i_2122_);
return v___x_2123_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5___redArg___boxed(lean_object* v_x_2124_, lean_object* v_x_2125_, lean_object* v_x_2126_){
_start:
{
size_t v_x_1569__boxed_2127_; uint8_t v_res_2128_; lean_object* v_r_2129_; 
v_x_1569__boxed_2127_ = lean_unbox_usize(v_x_2125_);
lean_dec(v_x_2125_);
v_res_2128_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_x_2124_, v_x_1569__boxed_2127_, v_x_2126_);
lean_dec(v_x_2126_);
lean_dec_ref(v_x_2124_);
v_r_2129_ = lean_box(v_res_2128_);
return v_r_2129_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4___redArg(lean_object* v_x_2130_, lean_object* v_x_2131_){
_start:
{
uint64_t v___x_2132_; size_t v___x_2133_; uint8_t v___x_2134_; 
v___x_2132_ = l_Lean_instHashableMVarId_hash(v_x_2131_);
v___x_2133_ = lean_uint64_to_usize(v___x_2132_);
v___x_2134_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_x_2130_, v___x_2133_, v_x_2131_);
return v___x_2134_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object* v_x_2135_, lean_object* v_x_2136_){
_start:
{
uint8_t v_res_2137_; lean_object* v_r_2138_; 
v_res_2137_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4___redArg(v_x_2135_, v_x_2136_);
lean_dec(v_x_2136_);
lean_dec_ref(v_x_2135_);
v_r_2138_ = lean_box(v_res_2137_);
return v_r_2138_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2___redArg(lean_object* v_mvarId_2139_, lean_object* v___y_2140_){
_start:
{
lean_object* v___x_2142_; lean_object* v_mctx_2143_; lean_object* v_eAssignment_2144_; uint8_t v___x_2145_; uint8_t v_tag_2146_; lean_object* v___x_2147_; 
v___x_2142_ = lean_st_ref_get(v___y_2140_);
v_mctx_2143_ = lean_ctor_get(v___x_2142_, 0);
lean_inc_ref(v_mctx_2143_);
lean_dec(v___x_2142_);
v_eAssignment_2144_ = lean_ctor_get(v_mctx_2143_, 8);
lean_inc_ref(v_eAssignment_2144_);
lean_dec_ref(v_mctx_2143_);
v___x_2145_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4___redArg(v_eAssignment_2144_, v_mvarId_2139_);
lean_dec_ref(v_eAssignment_2144_);
v_tag_2146_ = 0;
v___x_2147_ = lean_box(v___x_2145_);
struct lean_results_1 _res = {v___x_2147_, v_tag_2146_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_mvarId_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_){
_start:
{
lean_object* v_res_2151_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2___redArg(v_mvarId_2148_, v___y_2149_);
v_res_2151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2151_, 0, _res.v0);
}
lean_dec(v___y_2149_);
lean_dec(v_mvarId_2148_);
return v_res_2151_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00__private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__1_spec__2(lean_object* v_x_2152_, lean_object* v_x_2153_){
_start:
{
if (!lean_is_scalar(v_x_2153_))
{
lean_object* v_head_2154_; lean_object* v_tail_2155_; lean_object* v___x_2156_; 
v_head_2154_ = lean_ctor_get(v_x_2153_, 0);
lean_inc(v_head_2154_);
v_tail_2155_ = lean_ctor_get(v_x_2153_, 1);
lean_inc(v_tail_2155_);
lean_dec_ref_known(v_x_2153_, 2);
v___x_2156_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_x_2152_, v_head_2154_);
v_x_2152_ = v___x_2156_;
v_x_2153_ = v_tail_2155_;
goto _start;
}
else
{
return v_x_2152_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__1(lean_object* v_f_2158_, lean_object* v_a_2159_, uint8_t v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_){
_start:
{
if (!lean_is_scalar(v_a_2161_))
{
lean_object* v_head_2176_; lean_object* v_tail_2177_; lean_object* v___x_2179_; uint8_t v_isShared_2180_; uint8_t v_isSharedCheck_2210_; 
v_head_2176_ = lean_ctor_get(v_a_2161_, 0);
v_tail_2177_ = lean_ctor_get(v_a_2161_, 1);
v_isSharedCheck_2210_ = !lean_is_exclusive(v_a_2161_);
if (v_isSharedCheck_2210_ == 0)
{
v___x_2179_ = v_a_2161_;
v_isShared_2180_ = v_isSharedCheck_2210_;
goto v_resetjp_2178_;
}
else
{
lean_inc(v_tail_2177_);
lean_inc(v_head_2176_);
lean_dec(v_a_2161_);
v___x_2179_ = lean_box(0);
v_isShared_2180_ = v_isSharedCheck_2210_;
goto v_resetjp_2178_;
}
v_resetjp_2178_:
{
lean_object* v___y_2181_; uint8_t v___y_2182_; uint8_t v___x_2183_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2___redArg(v_head_2176_, v___y_2165_);
v___y_2181_ = _res.v0;
v___y_2182_ = _res.v1;
}
v___x_2183_ = lean_unbox(v___y_2181_);
lean_dec(v___y_2181_);
if (v___x_2183_ == 0)
{
lean_object* v_zero_2184_; uint8_t v_isZero_2185_; 
v_zero_2184_ = lean_unsigned_to_nat(0u);
v_isZero_2185_ = lean_nat_dec_eq(v_a_2159_, v_zero_2184_);
if (v_isZero_2185_ == 1)
{
lean_object* v___x_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; uint8_t v_tag_2191_; 
lean_del_object(v___x_2179_);
lean_dec(v_a_2159_);
lean_dec_ref(v_f_2158_);
v___x_2186_ = lean_array_push(v_a_2163_, v_head_2176_);
v___x_2187_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v___x_2186_, v_tail_2177_);
v___x_2188_ = l_List_foldl___at___00__private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__1_spec__2(v___x_2187_, v_a_2162_);
v___x_2189_ = lean_box(v_a_2160_);
v___x_2190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2190_, 0, v___x_2189_);
lean_ctor_set(v___x_2190_, 1, v___x_2188_);
v_tag_2191_ = 0;
struct lean_results_1 _res = {v___x_2190_, v_tag_2191_};
return _res;
}
else
{
lean_object* v_one_2192_; lean_object* v_n_2193_; uint8_t v___x_2194_; lean_object* v___x_2195_; lean_object* v___y_2196_; uint8_t v___y_2197_; 
v_one_2192_ = lean_unsigned_to_nat(1u);
v_n_2193_ = lean_nat_sub(v_a_2159_, v_one_2192_);
lean_dec(v_a_2159_);
v___x_2194_ = 1;
lean_inc_ref(v_f_2158_);
lean_inc(v_head_2176_);
v___x_2195_ = lean_apply_1(v_f_2158_, v_head_2176_);
{
struct lean_results_1 _res = l_Lean_observing_x3f___at___00Lean_Meta_SolveByElim_applyTactics_spec__6___redArg(v___x_2195_, v___y_2164_, v___y_2165_, v___y_2166_, v___y_2167_);
v___y_2196_ = _res.v0;
v___y_2197_ = _res.v1;
}
if (v___y_2197_ == 0)
{
if (!lean_is_scalar(v___y_2196_))
{
lean_object* v_val_2201_; lean_object* v___x_2203_; 
lean_dec(v_head_2176_);
v_val_2201_ = lean_ctor_get(v___y_2196_, 0);
lean_inc(v_val_2201_);
lean_dec_ref_known(v___y_2196_, 1);
if (v_isShared_2180_ == 0)
{
lean_ctor_set(v___x_2179_, 1, v_a_2162_);
lean_ctor_set(v___x_2179_, 0, v_tail_2177_);
v___x_2203_ = v___x_2179_;
goto v_reusejp_2202_;
}
else
{
lean_object* v_reuseFailAlloc_2206_; 
v_reuseFailAlloc_2206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2206_, 0, v_tail_2177_);
lean_ctor_set(v_reuseFailAlloc_2206_, 1, v_a_2162_);
v___x_2203_ = v_reuseFailAlloc_2206_;
goto v_reusejp_2202_;
}
v_reusejp_2202_:
{
v_a_2159_ = v_n_2193_;
v_a_2160_ = v___x_2194_;
v_a_2161_ = v_val_2201_;
v_a_2162_ = v___x_2203_;
goto _start;
}
}
else
{
lean_object* v___x_2198_; 
lean_del_object(v___x_2179_);
v___x_2198_ = lean_array_push(v_a_2163_, v_head_2176_);
v_a_2159_ = v_n_2193_;
v_a_2161_ = v_tail_2177_;
v_a_2163_ = v___x_2198_;
goto _start;
}
}
else
{
uint8_t v_tag_2207_; 
lean_dec(v_n_2193_);
lean_del_object(v___x_2179_);
lean_dec(v_tail_2177_);
lean_dec(v_head_2176_);
lean_dec_ref(v_a_2163_);
lean_dec(v_a_2162_);
lean_dec_ref(v_f_2158_);
v_tag_2207_ = 1;
struct lean_results_1 _res = {v___y_2196_, v_tag_2207_};
return _res;
}
}
}
else
{
lean_del_object(v___x_2179_);
lean_dec(v_head_2176_);
v_a_2161_ = v_tail_2177_;
goto _start;
}
}
}
else
{
if (!lean_is_scalar(v_a_2162_))
{
lean_object* v_head_2172_; lean_object* v_tail_2173_; 
v_head_2172_ = lean_ctor_get(v_a_2162_, 0);
lean_inc(v_head_2172_);
v_tail_2173_ = lean_ctor_get(v_a_2162_, 1);
lean_inc(v_tail_2173_);
lean_dec_ref_known(v_a_2162_, 2);
v_a_2161_ = v_head_2172_;
v_a_2162_ = v_tail_2173_;
goto _start;
}
else
{
lean_object* v___x_2169_; lean_object* v___x_2170_; uint8_t v_tag_2171_; 
lean_dec(v_a_2159_);
lean_dec_ref(v_f_2158_);
v___x_2169_ = lean_box(v_a_2160_);
v___x_2170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2170_, 0, v___x_2169_);
lean_ctor_set(v___x_2170_, 1, v_a_2163_);
v_tag_2171_ = 0;
struct lean_results_1 _res = {v___x_2170_, v_tag_2171_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__1___boxed(lean_object* v_f_2211_, lean_object* v_a_2212_, lean_object* v_a_2213_, lean_object* v_a_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_){
_start:
{
uint8_t v_a_1664__boxed_2222_; lean_object* v_res_2223_; 
v_a_1664__boxed_2222_ = lean_unbox(v_a_2213_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__1(v_f_2211_, v_a_2212_, v_a_1664__boxed_2222_, v_a_2214_, v_a_2215_, v_a_2216_, v___y_2217_, v___y_2218_, v___y_2219_, v___y_2220_);
v_res_2223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2223_, 0, _res.v0);
}
lean_dec(v___y_2220_);
lean_dec_ref(v___y_2219_);
lean_dec(v___y_2218_);
lean_dec_ref(v___y_2217_);
return v_res_2223_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__3(lean_object* v_as_2224_, size_t v_i_2225_, size_t v_stop_2226_, lean_object* v_b_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_){
_start:
{
lean_object* v_a_2234_; uint8_t v___x_2239_; 
v___x_2239_ = lean_usize_dec_eq(v_i_2225_, v_stop_2226_);
if (v___x_2239_ == 0)
{
lean_object* v___x_2240_; lean_object* v___y_2241_; uint8_t v___y_2242_; 
v___x_2240_ = lean_array_uget_borrowed(v_as_2224_, v_i_2225_);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2___redArg(v___x_2240_, v___y_2229_);
v___y_2241_ = _res.v0;
v___y_2242_ = _res.v1;
}
if (v___y_2242_ == 0)
{
uint8_t v___x_2243_; 
v___x_2243_ = lean_unbox(v___y_2241_);
lean_dec(v___y_2241_);
if (v___x_2243_ == 0)
{
lean_object* v___x_2244_; 
lean_inc(v___x_2240_);
v___x_2244_ = lean_array_push(v_b_2227_, v___x_2240_);
v_a_2234_ = v___x_2244_;
goto v___jp_2233_;
}
else
{
v_a_2234_ = v_b_2227_;
goto v___jp_2233_;
}
}
else
{
uint8_t v_tag_2245_; 
lean_dec_ref(v_b_2227_);
v_tag_2245_ = 1;
struct lean_results_1 _res = {v___y_2241_, v_tag_2245_};
return _res;
}
}
else
{
uint8_t v_tag_2246_; 
v_tag_2246_ = 0;
struct lean_results_1 _res = {v_b_2227_, v_tag_2246_};
return _res;
}
v___jp_2233_:
{
size_t v___x_2235_; size_t v___x_2236_; 
v___x_2235_ = ((size_t)1ULL);
v___x_2236_ = lean_usize_add(v_i_2225_, v___x_2235_);
v_i_2225_ = v___x_2236_;
v_b_2227_ = v_a_2234_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__3___boxed(lean_object* v_as_2247_, lean_object* v_i_2248_, lean_object* v_stop_2249_, lean_object* v_b_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_){
_start:
{
size_t v_i_boxed_2256_; size_t v_stop_boxed_2257_; lean_object* v_res_2258_; 
v_i_boxed_2256_ = lean_unbox_usize(v_i_2248_);
lean_dec(v_i_2248_);
v_stop_boxed_2257_ = lean_unbox_usize(v_stop_2249_);
lean_dec(v_stop_2249_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__3(v_as_2247_, v_i_boxed_2256_, v_stop_boxed_2257_, v_b_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_);
v_res_2258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2258_, 0, _res.v0);
}
lean_dec(v___y_2254_);
lean_dec_ref(v___y_2253_);
lean_dec(v___y_2252_);
lean_dec_ref(v___y_2251_);
lean_dec_ref(v_as_2247_);
return v_res_2258_;
}
}
static lean_object* _init_l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2261_; lean_object* v___x_2262_; 
v___x_2261_ = ((lean_object*)(l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0___closed__0));
v___x_2262_ = lean_array_to_list(v___x_2261_);
return v___x_2262_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0(lean_object* v_f_2263_, lean_object* v_goals_2264_, lean_object* v_maxIters_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_){
_start:
{
uint8_t v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; lean_object* v___y_2275_; uint8_t v___y_2276_; 
v___x_2271_ = 0;
v___x_2272_ = lean_box(0);
v___x_2273_ = lean_unsigned_to_nat(0u);
v___x_2274_ = ((lean_object*)(l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Repeat_0__Lean_Meta_repeat_x27Core_go___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__1(v_f_2263_, v_maxIters_2265_, v___x_2271_, v_goals_2264_, v___x_2272_, v___x_2274_, v___y_2266_, v___y_2267_, v___y_2268_, v___y_2269_);
v___y_2275_ = _res.v0;
v___y_2276_ = _res.v1;
}
if (v___y_2276_ == 0)
{
lean_object* v_fst_2277_; lean_object* v_snd_2278_; lean_object* v___x_2280_; uint8_t v_isShared_2281_; uint8_t v_isSharedCheck_2299_; 
v_fst_2277_ = lean_ctor_get(v___y_2275_, 0);
v_snd_2278_ = lean_ctor_get(v___y_2275_, 1);
v_isSharedCheck_2299_ = !lean_is_exclusive(v___y_2275_);
if (v_isSharedCheck_2299_ == 0)
{
v___x_2280_ = v___y_2275_;
v_isShared_2281_ = v_isSharedCheck_2299_;
goto v_resetjp_2279_;
}
else
{
lean_inc(v_snd_2278_);
lean_inc(v_fst_2277_);
lean_dec(v___y_2275_);
v___x_2280_ = lean_box(0);
v_isShared_2281_ = v_isSharedCheck_2299_;
goto v_resetjp_2279_;
}
v_resetjp_2279_:
{
lean_object* v___x_2282_; uint8_t v___x_2283_; 
v___x_2282_ = lean_array_get_size(v_snd_2278_);
v___x_2283_ = lean_nat_dec_lt(v___x_2273_, v___x_2282_);
if (v___x_2283_ == 0)
{
lean_object* v___x_2284_; lean_object* v___x_2286_; 
lean_dec(v_snd_2278_);
v___x_2284_ = lean_obj_once(&l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0___closed__1, &l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0___closed__1_once, _init_l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0___closed__1);
if (v_isShared_2281_ == 0)
{
lean_ctor_set(v___x_2280_, 1, v___x_2284_);
v___x_2286_ = v___x_2280_;
goto v_reusejp_2285_;
}
else
{
lean_object* v_reuseFailAlloc_2288_; 
v_reuseFailAlloc_2288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2288_, 0, v_fst_2277_);
lean_ctor_set(v_reuseFailAlloc_2288_, 1, v___x_2284_);
v___x_2286_ = v_reuseFailAlloc_2288_;
goto v_reusejp_2285_;
}
v_reusejp_2285_:
{
uint8_t v_tag_2287_; 
v_tag_2287_ = 0;
struct lean_results_1 _res = {v___x_2286_, v_tag_2287_};
return _res;
}
}
else
{
size_t v___x_2289_; size_t v___x_2290_; lean_object* v___y_2291_; uint8_t v___y_2292_; 
v___x_2289_ = ((size_t)0ULL);
v___x_2290_ = lean_usize_of_nat(v___x_2282_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__3(v_snd_2278_, v___x_2289_, v___x_2290_, v___x_2274_, v___y_2266_, v___y_2267_, v___y_2268_, v___y_2269_);
v___y_2291_ = _res.v0;
v___y_2292_ = _res.v1;
}
lean_dec(v_snd_2278_);
if (v___y_2292_ == 0)
{
lean_object* v___x_2293_; lean_object* v___x_2295_; 
v___x_2293_ = lean_array_to_list(v___y_2291_);
if (v_isShared_2281_ == 0)
{
lean_ctor_set(v___x_2280_, 1, v___x_2293_);
v___x_2295_ = v___x_2280_;
goto v_reusejp_2294_;
}
else
{
lean_object* v_reuseFailAlloc_2297_; 
v_reuseFailAlloc_2297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2297_, 0, v_fst_2277_);
lean_ctor_set(v_reuseFailAlloc_2297_, 1, v___x_2293_);
v___x_2295_ = v_reuseFailAlloc_2297_;
goto v_reusejp_2294_;
}
v_reusejp_2294_:
{
uint8_t v_tag_2296_; 
v_tag_2296_ = 0;
struct lean_results_1 _res = {v___x_2295_, v_tag_2296_};
return _res;
}
}
else
{
uint8_t v_tag_2298_; 
lean_del_object(v___x_2280_);
lean_dec(v_fst_2277_);
v_tag_2298_ = 1;
struct lean_results_1 _res = {v___y_2291_, v_tag_2298_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2300_; 
v_tag_2300_ = 1;
struct lean_results_1 _res = {v___y_2275_, v_tag_2300_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0___boxed(lean_object* v_f_2301_, lean_object* v_goals_2302_, lean_object* v_maxIters_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_, lean_object* v___y_2306_, lean_object* v___y_2307_, lean_object* v___y_2308_){
_start:
{
lean_object* v_res_2309_; 
{
struct lean_results_1 _res = l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0(v_f_2301_, v_goals_2302_, v_maxIters_2303_, v___y_2304_, v___y_2305_, v___y_2306_, v___y_2307_);
v_res_2309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2309_, 0, _res.v0);
}
lean_dec(v___y_2307_);
lean_dec_ref(v___y_2306_);
lean_dec(v___y_2305_);
lean_dec_ref(v___y_2304_);
return v_res_2309_;
}
}
static lean_object* _init_l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2311_; lean_object* v___x_2312_; 
v___x_2311_ = ((lean_object*)(l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0___closed__0));
v___x_2312_ = l_Lean_stringToMessageData(v___x_2311_);
return v___x_2312_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0(lean_object* v_f_2313_, lean_object* v_goals_2314_, lean_object* v_maxIters_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_){
_start:
{
lean_object* v___y_2321_; uint8_t v___y_2322_; 
{
struct lean_results_1 _res = l_Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0(v_f_2313_, v_goals_2314_, v_maxIters_2315_, v___y_2316_, v___y_2317_, v___y_2318_, v___y_2319_);
v___y_2321_ = _res.v0;
v___y_2322_ = _res.v1;
}
if (v___y_2322_ == 0)
{
lean_object* v_fst_2323_; uint8_t v___x_2324_; 
v_fst_2323_ = lean_ctor_get(v___y_2321_, 0);
v___x_2324_ = lean_unbox(v_fst_2323_);
if (v___x_2324_ == 1)
{
lean_object* v_snd_2325_; uint8_t v_tag_2326_; 
v_snd_2325_ = lean_ctor_get(v___y_2321_, 1);
lean_inc(v_snd_2325_);
lean_dec(v___y_2321_);
v_tag_2326_ = 0;
struct lean_results_1 _res = {v_snd_2325_, v_tag_2326_};
return _res;
}
else
{
lean_object* v___x_2327_; 
lean_dec(v___y_2321_);
v___x_2327_ = lean_obj_once(&l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0___closed__1, &l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0___closed__1_once, _init_l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0___closed__1);
return l_Lean_throwError___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__3___redArg(v___x_2327_, v___y_2316_, v___y_2317_, v___y_2318_, v___y_2319_);
}
}
else
{
uint8_t v_tag_2330_; 
v_tag_2330_ = 1;
struct lean_results_1 _res = {v___y_2321_, v_tag_2330_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0___boxed(lean_object* v_f_2331_, lean_object* v_goals_2332_, lean_object* v_maxIters_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_){
_start:
{
lean_object* v_res_2339_; 
{
struct lean_results_1 _res = l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0(v_f_2331_, v_goals_2332_, v_maxIters_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_);
v_res_2339_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2339_, 0, _res.v0);
}
lean_dec(v___y_2337_);
lean_dec_ref(v___y_2336_);
lean_dec(v___y_2335_);
lean_dec_ref(v___y_2334_);
return v_res_2339_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run(lean_object* v_lemmas_2340_, lean_object* v_ctx_2341_, lean_object* v_cfg_2342_, lean_object* v_a_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_, lean_object* v_a_2347_){
_start:
{
uint8_t v_backtracking_2349_; 
v_backtracking_2349_ = lean_ctor_get_uint8(v_cfg_2342_, sizeof(void*)*1);
if (v_backtracking_2349_ == 0)
{
lean_object* v_toApplyRulesConfig_2350_; lean_object* v_toBacktrackConfig_2351_; lean_object* v_maxDepth_2352_; lean_object* v___x_2353_; 
v_toApplyRulesConfig_2350_ = lean_ctor_get(v_cfg_2342_, 0);
v_toBacktrackConfig_2351_ = lean_ctor_get(v_toApplyRulesConfig_2350_, 0);
v_maxDepth_2352_ = lean_ctor_get(v_toBacktrackConfig_2351_, 0);
lean_inc(v_maxDepth_2352_);
v___x_2353_ = lean_alloc_closure((void*)(l_Lean_Meta_SolveByElim_applyFirstLemma___boxed), 9, 3);
lean_closure_set(v___x_2353_, 0, v_cfg_2342_);
lean_closure_set(v___x_2353_, 1, v_lemmas_2340_);
lean_closure_set(v___x_2353_, 2, v_ctx_2341_);
return l_Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0(v___x_2353_, v_a_2343_, v_maxDepth_2352_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_2347_);
}
else
{
lean_object* v_toApplyRulesConfig_2356_; lean_object* v_toBacktrackConfig_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; 
v_toApplyRulesConfig_2356_ = lean_ctor_get(v_cfg_2342_, 0);
v_toBacktrackConfig_2357_ = lean_ctor_get(v_toApplyRulesConfig_2356_, 0);
lean_inc_ref(v_toBacktrackConfig_2357_);
v___x_2358_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__3_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_));
v___x_2359_ = lean_alloc_closure((void*)(l_Lean_Meta_SolveByElim_applyLemmas___boxed), 9, 3);
lean_closure_set(v___x_2359_, 0, v_cfg_2342_);
lean_closure_set(v___x_2359_, 1, v_lemmas_2340_);
lean_closure_set(v___x_2359_, 2, v_ctx_2341_);
return l_Lean_Meta_Tactic_Backtrack_backtrack(v_toBacktrackConfig_2357_, v___x_2358_, v___x_2359_, v_a_2343_, v_a_2344_, v_a_2345_, v_a_2346_, v_a_2347_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run___boxed(lean_object* v_lemmas_2362_, lean_object* v_ctx_2363_, lean_object* v_cfg_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_){
_start:
{
lean_object* v_res_2371_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run(v_lemmas_2362_, v_ctx_2363_, v_cfg_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_);
v_res_2371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2371_, 0, _res.v0);
}
lean_dec(v_a_2369_);
lean_dec_ref(v_a_2368_);
lean_dec(v_a_2367_);
lean_dec_ref(v_a_2366_);
return v_res_2371_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2(lean_object* v_mvarId_2372_, lean_object* v___y_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2___redArg(v_mvarId_2372_, v___y_2374_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2___boxed(lean_object* v_mvarId_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_){
_start:
{
lean_object* v_res_2386_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2(v_mvarId_2380_, v___y_2381_, v___y_2382_, v___y_2383_, v___y_2384_);
v_res_2386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2386_, 0, _res.v0);
}
lean_dec(v___y_2384_);
lean_dec_ref(v___y_2383_);
lean_dec(v___y_2382_);
lean_dec_ref(v___y_2381_);
lean_dec(v_mvarId_2380_);
return v_res_2386_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b2_2387_, lean_object* v_x_2388_, lean_object* v_x_2389_){
_start:
{
uint8_t v___x_2390_; 
v___x_2390_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4___redArg(v_x_2388_, v_x_2389_);
return v___x_2390_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_00_u03b2_2391_, lean_object* v_x_2392_, lean_object* v_x_2393_){
_start:
{
uint8_t v_res_2394_; lean_object* v_r_2395_; 
v_res_2394_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4(v_00_u03b2_2391_, v_x_2392_, v_x_2393_);
lean_dec(v_x_2393_);
lean_dec_ref(v_x_2392_);
v_r_2395_ = lean_box(v_res_2394_);
return v_r_2395_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_2396_, lean_object* v_x_2397_, size_t v_x_2398_, lean_object* v_x_2399_){
_start:
{
uint8_t v___x_2400_; 
v___x_2400_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_x_2397_, v_x_2398_, v_x_2399_);
return v___x_2400_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5___boxed(lean_object* v_00_u03b2_2401_, lean_object* v_x_2402_, lean_object* v_x_2403_, lean_object* v_x_2404_){
_start:
{
size_t v_x_2029__boxed_2405_; uint8_t v_res_2406_; lean_object* v_r_2407_; 
v_x_2029__boxed_2405_ = lean_unbox_usize(v_x_2403_);
lean_dec(v_x_2403_);
v_res_2406_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5(v_00_u03b2_2401_, v_x_2402_, v_x_2029__boxed_2405_, v_x_2404_);
lean_dec(v_x_2404_);
lean_dec_ref(v_x_2402_);
v_r_2407_ = lean_box(v_res_2406_);
return v_r_2407_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7(lean_object* v_00_u03b2_2408_, lean_object* v_keys_2409_, lean_object* v_vals_2410_, lean_object* v_heq_2411_, lean_object* v_k_2412_, uint8_t v_miss_2413_, size_t v_i_2414_){
_start:
{
uint8_t v___x_2415_; 
v___x_2415_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___redArg(v_keys_2409_, v_k_2412_, v_miss_2413_, v_i_2414_);
return v___x_2415_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___boxed(lean_object* v_00_u03b2_2416_, lean_object* v_keys_2417_, lean_object* v_vals_2418_, lean_object* v_heq_2419_, lean_object* v_k_2420_, lean_object* v_miss_2421_, lean_object* v_i_2422_){
_start:
{
uint8_t v_miss_boxed_2423_; size_t v_i_boxed_2424_; uint8_t v_res_2425_; lean_object* v_r_2426_; 
v_miss_boxed_2423_ = lean_unbox(v_miss_2421_);
v_i_boxed_2424_ = lean_unbox_usize(v_i_2422_);
lean_dec(v_i_2422_);
v_res_2425_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00Lean_Meta_repeat_x27Core___at___00Lean_Meta_repeat1_x27___at___00__private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7(v_00_u03b2_2416_, v_keys_2417_, v_vals_2418_, v_heq_2419_, v_k_2420_, v_miss_boxed_2423_, v_i_boxed_2424_);
lean_dec(v_k_2420_);
lean_dec_ref(v_vals_2418_);
lean_dec_ref(v_keys_2417_);
v_r_2426_ = lean_box(v_res_2425_);
return v_r_2426_;
}
}
static lean_object* _init_l_Lean_Meta_SolveByElim_solveByElim___lam__0___closed__1(void){
_start:
{
lean_object* v___x_2428_; lean_object* v___x_2429_; 
v___x_2428_ = ((lean_object*)(l_Lean_Meta_SolveByElim_solveByElim___lam__0___closed__0));
v___x_2429_ = l_Lean_stringToMessageData(v___x_2428_);
return v___x_2429_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_solveByElim___lam__0(lean_object* v_x_2430_, lean_object* v___y_2431_, lean_object* v___y_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_){
_start:
{
lean_object* v___x_2436_; uint8_t v_tag_2437_; 
v___x_2436_ = lean_obj_once(&l_Lean_Meta_SolveByElim_solveByElim___lam__0___closed__1, &l_Lean_Meta_SolveByElim_solveByElim___lam__0___closed__1_once, _init_l_Lean_Meta_SolveByElim_solveByElim___lam__0___closed__1);
v_tag_2437_ = 0;
struct lean_results_1 _res = {v___x_2436_, v_tag_2437_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_solveByElim___lam__0___boxed(lean_object* v_x_2438_, lean_object* v___y_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_){
_start:
{
lean_object* v_res_2444_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_solveByElim___lam__0(v_x_2438_, v___y_2439_, v___y_2440_, v___y_2441_, v___y_2442_);
v_res_2444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2444_, 0, _res.v0);
}
lean_dec(v___y_2442_);
lean_dec_ref(v___y_2441_);
lean_dec(v___y_2440_);
lean_dec_ref(v___y_2439_);
lean_dec_ref(v_x_2438_);
return v_res_2444_;
}
}
static lean_object* _init_l_Lean_Meta_SolveByElim_solveByElim___closed__1(void){
_start:
{
lean_object* v___x_2446_; lean_object* v___x_2447_; lean_object* v___x_2448_; 
v___x_2446_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__3_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_));
v___x_2447_ = ((lean_object*)(l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__1___closed__1));
v___x_2448_ = l_Lean_Name_append(v___x_2447_, v___x_2446_);
return v___x_2448_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_solveByElim(lean_object* v_cfg_2449_, lean_object* v_lemmas_2450_, lean_object* v_ctx_2451_, lean_object* v_goals_2452_, lean_object* v_a_2453_, lean_object* v_a_2454_, lean_object* v_a_2455_, lean_object* v_a_2456_){
_start:
{
lean_object* v___f_2458_; lean_object* v_cfg_2459_; lean_object* v___y_2460_; uint8_t v___y_2461_; 
v___f_2458_ = ((lean_object*)(l_Lean_Meta_SolveByElim_solveByElim___closed__0));
v_cfg_2459_ = l_Lean_Meta_SolveByElim_SolveByElimConfig_processOptions(v_cfg_2449_);
lean_inc(v_goals_2452_);
lean_inc_ref(v_cfg_2459_);
lean_inc_ref(v_ctx_2451_);
lean_inc(v_lemmas_2450_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run(v_lemmas_2450_, v_ctx_2451_, v_cfg_2459_, v_goals_2452_, v_a_2453_, v_a_2454_, v_a_2455_, v_a_2456_);
v___y_2460_ = _res.v0;
v___y_2461_ = _res.v1;
}
if (v___y_2461_ == 0)
{
lean_dec_ref(v_cfg_2459_);
lean_dec(v_goals_2452_);
lean_dec_ref(v_ctx_2451_);
lean_dec(v_lemmas_2450_);
struct lean_results_1 _res = {v___y_2460_, v___y_2461_};
return _res;
}
else
{
uint8_t v___x_2462_; 
v___x_2462_ = l_Lean_Exception_isInterrupt(v___y_2460_);
if (v___x_2462_ == 0)
{
uint8_t v___x_2463_; 
lean_inc(v___y_2460_);
v___x_2463_ = l_Lean_Exception_isRuntime(v___y_2460_);
if (v___x_2463_ == 0)
{
if (lean_obj_tag(v_goals_2452_) == 1)
{
lean_object* v_tail_2464_; 
v_tail_2464_ = lean_ctor_get(v_goals_2452_, 1);
lean_inc(v_tail_2464_);
if (lean_obj_tag(v_tail_2464_) == 0)
{
lean_object* v_toApplyRulesConfig_2465_; uint8_t v_exfalso_2466_; 
v_toApplyRulesConfig_2465_ = lean_ctor_get(v_cfg_2459_, 0);
v_exfalso_2466_ = lean_ctor_get_uint8(v_toApplyRulesConfig_2465_, sizeof(void*)*2 + 2);
if (v_exfalso_2466_ == 1)
{
lean_object* v_toCold_2467_; lean_object* v_options_2468_; uint8_t v_hasTrace_2469_; 
lean_dec(v___y_2460_);
v_toCold_2467_ = lean_ctor_get(v_a_2455_, 0);
v_options_2468_ = lean_ctor_get(v_toCold_2467_, 2);
v_hasTrace_2469_ = lean_ctor_get_uint8(v_options_2468_, sizeof(void*)*1);
if (v_hasTrace_2469_ == 0)
{
lean_object* v_head_2470_; lean_object* v___x_2472_; uint8_t v_isShared_2473_; uint8_t v_isSharedCheck_2482_; 
v_head_2470_ = lean_ctor_get(v_goals_2452_, 0);
v_isSharedCheck_2482_ = !lean_is_exclusive(v_goals_2452_);
if (v_isSharedCheck_2482_ == 0)
{
lean_object* v_unused_2483_; 
v_unused_2483_ = lean_ctor_get(v_goals_2452_, 1);
lean_dec(v_unused_2483_);
v___x_2472_ = v_goals_2452_;
v_isShared_2473_ = v_isSharedCheck_2482_;
goto v_resetjp_2471_;
}
else
{
lean_inc(v_head_2470_);
lean_dec(v_goals_2452_);
v___x_2472_ = lean_box(0);
v_isShared_2473_ = v_isSharedCheck_2482_;
goto v_resetjp_2471_;
}
v_resetjp_2471_:
{
lean_object* v___y_2474_; uint8_t v___y_2475_; 
{
struct lean_results_1 _res = l_Lean_MVarId_exfalso(v_head_2470_, v_a_2453_, v_a_2454_, v_a_2455_, v_a_2456_);
v___y_2474_ = _res.v0;
v___y_2475_ = _res.v1;
}
if (v___y_2475_ == 0)
{
lean_object* v___x_2477_; 
if (v_isShared_2473_ == 0)
{
lean_ctor_set(v___x_2472_, 0, v___y_2474_);
v___x_2477_ = v___x_2472_;
goto v_reusejp_2476_;
}
else
{
lean_object* v_reuseFailAlloc_2480_; 
v_reuseFailAlloc_2480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2480_, 0, v___y_2474_);
lean_ctor_set(v_reuseFailAlloc_2480_, 1, v_tail_2464_);
v___x_2477_ = v_reuseFailAlloc_2480_;
goto v_reusejp_2476_;
}
v_reusejp_2476_:
{
return l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run(v_lemmas_2450_, v_ctx_2451_, v_cfg_2459_, v___x_2477_, v_a_2453_, v_a_2454_, v_a_2455_, v_a_2456_);
}
}
else
{
uint8_t v_tag_2481_; 
lean_del_object(v___x_2472_);
lean_dec_ref(v_cfg_2459_);
lean_dec_ref(v_ctx_2451_);
lean_dec(v_lemmas_2450_);
v_tag_2481_ = 1;
struct lean_results_1 _res = {v___y_2474_, v_tag_2481_};
return _res;
}
}
}
else
{
lean_object* v_head_2484_; lean_object* v___x_2486_; uint8_t v_isShared_2487_; uint8_t v_isSharedCheck_2563_; 
v_head_2484_ = lean_ctor_get(v_goals_2452_, 0);
v_isSharedCheck_2563_ = !lean_is_exclusive(v_goals_2452_);
if (v_isSharedCheck_2563_ == 0)
{
lean_object* v_unused_2564_; 
v_unused_2564_ = lean_ctor_get(v_goals_2452_, 1);
lean_dec(v_unused_2564_);
v___x_2486_ = v_goals_2452_;
v_isShared_2487_ = v_isSharedCheck_2563_;
goto v_resetjp_2485_;
}
else
{
lean_inc(v_head_2484_);
lean_dec(v_goals_2452_);
v___x_2486_ = lean_box(0);
v_isShared_2487_ = v_isSharedCheck_2563_;
goto v_resetjp_2485_;
}
v_resetjp_2485_:
{
lean_object* v_inheritedTraceOptions_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; uint8_t v___x_2492_; lean_object* v___y_2494_; lean_object* v___y_2495_; lean_object* v_a_2496_; lean_object* v___y_2510_; lean_object* v___y_2511_; lean_object* v_a_2512_; lean_object* v___y_2515_; lean_object* v___y_2516_; lean_object* v_a_2517_; lean_object* v___y_2528_; lean_object* v___y_2529_; lean_object* v_a_2530_; 
v_inheritedTraceOptions_2488_ = lean_ctor_get(v_toCold_2467_, 11);
v___x_2489_ = ((lean_object*)(l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn___closed__3_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2_));
v___x_2490_ = ((lean_object*)(l_Lean_Meta_SolveByElim_applyTactics___redArg___lam__2___closed__0));
v___x_2491_ = lean_obj_once(&l_Lean_Meta_SolveByElim_solveByElim___closed__1, &l_Lean_Meta_SolveByElim_solveByElim___closed__1_once, _init_l_Lean_Meta_SolveByElim_solveByElim___closed__1);
v___x_2492_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2488_, v_options_2468_, v___x_2491_);
if (v___x_2492_ == 0)
{
lean_object* v___x_2555_; uint8_t v___x_2556_; 
v___x_2555_ = l_Lean_trace_profiler;
v___x_2556_ = l_Lean_Option_get___at___00Lean_Meta_SolveByElim_applyTactics_spec__1(v_options_2468_, v___x_2555_);
if (v___x_2556_ == 0)
{
lean_object* v___y_2557_; uint8_t v___y_2558_; 
lean_del_object(v___x_2486_);
{
struct lean_results_1 _res = l_Lean_MVarId_exfalso(v_head_2484_, v_a_2453_, v_a_2454_, v_a_2455_, v_a_2456_);
v___y_2557_ = _res.v0;
v___y_2558_ = _res.v1;
}
if (v___y_2558_ == 0)
{
lean_object* v___x_2559_; 
v___x_2559_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2559_, 0, v___y_2557_);
lean_ctor_set(v___x_2559_, 1, v_tail_2464_);
return l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run(v_lemmas_2450_, v_ctx_2451_, v_cfg_2459_, v___x_2559_, v_a_2453_, v_a_2454_, v_a_2455_, v_a_2456_);
}
else
{
uint8_t v_tag_2562_; 
lean_dec_ref(v_cfg_2459_);
lean_dec_ref(v_ctx_2451_);
lean_dec(v_lemmas_2450_);
v_tag_2562_ = 1;
struct lean_results_1 _res = {v___y_2557_, v_tag_2562_};
return _res;
}
}
else
{
goto v___jp_2532_;
}
}
else
{
goto v___jp_2532_;
}
v___jp_2493_:
{
lean_object* v___x_2497_; double v___x_2498_; double v___x_2499_; double v___x_2500_; double v___x_2501_; double v___x_2502_; lean_object* v___x_2503_; lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___x_2506_; 
v___x_2497_ = lean_io_mono_nanos_now();
v___x_2498_ = lean_float_of_nat(v___y_2494_);
lean_dec(v___y_2494_);
v___x_2499_ = lean_float_of_bits(4741671816366391296ULL);
v___x_2500_ = lean_float_div(v___x_2498_, v___x_2499_);
v___x_2501_ = lean_float_of_nat(v___x_2497_);
lean_dec(v___x_2497_);
v___x_2502_ = lean_float_div(v___x_2501_, v___x_2499_);
v___x_2503_ = lean_box_float(v___x_2500_);
v___x_2504_ = lean_box_float(v___x_2502_);
v___x_2505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2505_, 0, v___x_2503_);
lean_ctor_set(v___x_2505_, 1, v___x_2504_);
v___x_2506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2506_, 0, v_a_2496_);
lean_ctor_set(v___x_2506_, 1, v___x_2505_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2(v___x_2489_, v_exfalso_2466_, v___x_2490_, v_options_2468_, v___x_2492_, v___y_2495_, v___f_2458_, v___x_2506_, v_a_2453_, v_a_2454_, v_a_2455_, v_a_2456_);
}
v___jp_2509_:
{
lean_object* v___x_2513_; 
v___x_2513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2513_, 0, v_a_2512_);
v___y_2494_ = v___y_2510_;
v___y_2495_ = v___y_2511_;
v_a_2496_ = v___x_2513_;
goto v___jp_2493_;
}
v___jp_2514_:
{
lean_object* v___x_2518_; double v___x_2519_; double v___x_2520_; lean_object* v___x_2521_; lean_object* v___x_2522_; lean_object* v___x_2523_; lean_object* v___x_2524_; 
v___x_2518_ = lean_io_get_num_heartbeats();
v___x_2519_ = lean_float_of_nat(v___y_2516_);
lean_dec(v___y_2516_);
v___x_2520_ = lean_float_of_nat(v___x_2518_);
lean_dec(v___x_2518_);
v___x_2521_ = lean_box_float(v___x_2519_);
v___x_2522_ = lean_box_float(v___x_2520_);
v___x_2523_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2523_, 0, v___x_2521_);
lean_ctor_set(v___x_2523_, 1, v___x_2522_);
v___x_2524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2524_, 0, v_a_2517_);
lean_ctor_set(v___x_2524_, 1, v___x_2523_);
return l___private_Lean_Util_Trace_0__Lean_withTraceNode_postCallback___at___00Lean_Meta_SolveByElim_applyTactics_spec__2(v___x_2489_, v_exfalso_2466_, v___x_2490_, v_options_2468_, v___x_2492_, v___y_2515_, v___f_2458_, v___x_2524_, v_a_2453_, v_a_2454_, v_a_2455_, v_a_2456_);
}
v___jp_2527_:
{
lean_object* v___x_2531_; 
v___x_2531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2531_, 0, v_a_2530_);
v___y_2515_ = v___y_2528_;
v___y_2516_ = v___y_2529_;
v_a_2517_ = v___x_2531_;
goto v___jp_2514_;
}
v___jp_2532_:
{
lean_object* v___y_2533_; uint8_t v___y_2534_; lean_object* v___x_2535_; uint8_t v___x_2536_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Trace_0__Lean_getResetTraces___at___00Lean_Meta_SolveByElim_applyTactics_spec__0___redArg(v_a_2456_);
v___y_2533_ = _res.v0;
v___y_2534_ = _res.v1;
}
v___x_2535_ = l_Lean_trace_profiler_useHeartbeats;
v___x_2536_ = l_Lean_Option_get___at___00Lean_Meta_SolveByElim_applyTactics_spec__1(v_options_2468_, v___x_2535_);
if (v___x_2536_ == 0)
{
lean_object* v___x_2537_; lean_object* v___y_2538_; uint8_t v___y_2539_; 
v___x_2537_ = lean_io_mono_nanos_now();
{
struct lean_results_1 _res = l_Lean_MVarId_exfalso(v_head_2484_, v_a_2453_, v_a_2454_, v_a_2455_, v_a_2456_);
v___y_2538_ = _res.v0;
v___y_2539_ = _res.v1;
}
if (v___y_2539_ == 0)
{
lean_object* v___x_2541_; 
if (v_isShared_2487_ == 0)
{
lean_ctor_set(v___x_2486_, 0, v___y_2538_);
v___x_2541_ = v___x_2486_;
goto v_reusejp_2540_;
}
else
{
lean_object* v_reuseFailAlloc_2545_; 
v_reuseFailAlloc_2545_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2545_, 0, v___y_2538_);
lean_ctor_set(v_reuseFailAlloc_2545_, 1, v_tail_2464_);
v___x_2541_ = v_reuseFailAlloc_2545_;
goto v_reusejp_2540_;
}
v_reusejp_2540_:
{
lean_object* v___y_2542_; uint8_t v___y_2543_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run(v_lemmas_2450_, v_ctx_2451_, v_cfg_2459_, v___x_2541_, v_a_2453_, v_a_2454_, v_a_2455_, v_a_2456_);
v___y_2542_ = _res.v0;
v___y_2543_ = _res.v1;
}
if (v___y_2543_ == 0)
{
lean_object* v___x_2544_; 
v___x_2544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2544_, 0, v___y_2542_);
v___y_2494_ = v___x_2537_;
v___y_2495_ = v___y_2533_;
v_a_2496_ = v___x_2544_;
goto v___jp_2493_;
}
else
{
v___y_2510_ = v___x_2537_;
v___y_2511_ = v___y_2533_;
v_a_2512_ = v___y_2542_;
goto v___jp_2509_;
}
}
}
else
{
lean_del_object(v___x_2486_);
lean_dec_ref(v_cfg_2459_);
lean_dec_ref(v_ctx_2451_);
lean_dec(v_lemmas_2450_);
v___y_2510_ = v___x_2537_;
v___y_2511_ = v___y_2533_;
v_a_2512_ = v___y_2538_;
goto v___jp_2509_;
}
}
else
{
lean_object* v___x_2546_; lean_object* v___y_2547_; uint8_t v___y_2548_; 
v___x_2546_ = lean_io_get_num_heartbeats();
{
struct lean_results_1 _res = l_Lean_MVarId_exfalso(v_head_2484_, v_a_2453_, v_a_2454_, v_a_2455_, v_a_2456_);
v___y_2547_ = _res.v0;
v___y_2548_ = _res.v1;
}
if (v___y_2548_ == 0)
{
lean_object* v___x_2550_; 
if (v_isShared_2487_ == 0)
{
lean_ctor_set(v___x_2486_, 0, v___y_2547_);
v___x_2550_ = v___x_2486_;
goto v_reusejp_2549_;
}
else
{
lean_object* v_reuseFailAlloc_2554_; 
v_reuseFailAlloc_2554_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2554_, 0, v___y_2547_);
lean_ctor_set(v_reuseFailAlloc_2554_, 1, v_tail_2464_);
v___x_2550_ = v_reuseFailAlloc_2554_;
goto v_reusejp_2549_;
}
v_reusejp_2549_:
{
lean_object* v___y_2551_; uint8_t v___y_2552_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_solveByElim_run(v_lemmas_2450_, v_ctx_2451_, v_cfg_2459_, v___x_2550_, v_a_2453_, v_a_2454_, v_a_2455_, v_a_2456_);
v___y_2551_ = _res.v0;
v___y_2552_ = _res.v1;
}
if (v___y_2552_ == 0)
{
lean_object* v___x_2553_; 
v___x_2553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2553_, 0, v___y_2551_);
v___y_2515_ = v___y_2533_;
v___y_2516_ = v___x_2546_;
v_a_2517_ = v___x_2553_;
goto v___jp_2514_;
}
else
{
v___y_2528_ = v___y_2533_;
v___y_2529_ = v___x_2546_;
v_a_2530_ = v___y_2551_;
goto v___jp_2527_;
}
}
}
else
{
lean_del_object(v___x_2486_);
lean_dec_ref(v_cfg_2459_);
lean_dec_ref(v_ctx_2451_);
lean_dec(v_lemmas_2450_);
v___y_2528_ = v___y_2533_;
v___y_2529_ = v___x_2546_;
v_a_2530_ = v___y_2547_;
goto v___jp_2527_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_goals_2452_, 2);
lean_dec_ref(v_cfg_2459_);
lean_dec_ref(v_ctx_2451_);
lean_dec(v_lemmas_2450_);
struct lean_results_1 _res = {v___y_2460_, v___y_2461_};
return _res;
}
}
else
{
lean_dec(v_tail_2464_);
lean_dec_ref_known(v_goals_2452_, 2);
lean_dec_ref(v_cfg_2459_);
lean_dec_ref(v_ctx_2451_);
lean_dec(v_lemmas_2450_);
struct lean_results_1 _res = {v___y_2460_, v___y_2461_};
return _res;
}
}
else
{
lean_dec_ref(v_cfg_2459_);
lean_dec(v_goals_2452_);
lean_dec_ref(v_ctx_2451_);
lean_dec(v_lemmas_2450_);
struct lean_results_1 _res = {v___y_2460_, v___y_2461_};
return _res;
}
}
else
{
lean_dec_ref(v_cfg_2459_);
lean_dec(v_goals_2452_);
lean_dec_ref(v_ctx_2451_);
lean_dec(v_lemmas_2450_);
struct lean_results_1 _res = {v___y_2460_, v___y_2461_};
return _res;
}
}
else
{
lean_dec_ref(v_cfg_2459_);
lean_dec(v_goals_2452_);
lean_dec_ref(v_ctx_2451_);
lean_dec(v_lemmas_2450_);
struct lean_results_1 _res = {v___y_2460_, v___y_2461_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_solveByElim___boxed(lean_object* v_cfg_2565_, lean_object* v_lemmas_2566_, lean_object* v_ctx_2567_, lean_object* v_goals_2568_, lean_object* v_a_2569_, lean_object* v_a_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_){
_start:
{
lean_object* v_res_2574_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_solveByElim(v_cfg_2565_, v_lemmas_2566_, v_ctx_2567_, v_goals_2568_, v_a_2569_, v_a_2570_, v_a_2571_, v_a_2572_);
v_res_2574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2574_, 0, _res.v0);
}
lean_dec(v_a_2572_);
lean_dec_ref(v_a_2571_);
lean_dec(v_a_2570_);
lean_dec_ref(v_a_2569_);
return v_res_2574_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_filterMapM_loop___at___00Lean_Meta_SolveByElim_saturateSymm_spec__0(uint8_t v_symm_2575_, lean_object* v_x_2576_, lean_object* v_x_2577_, lean_object* v___y_2578_, lean_object* v___y_2579_, lean_object* v___y_2580_, lean_object* v___y_2581_){
_start:
{
if (!lean_is_scalar(v_x_2576_))
{
lean_object* v_head_2585_; lean_object* v_tail_2586_; lean_object* v___x_2588_; uint8_t v_isShared_2589_; uint8_t v_isSharedCheck_2603_; 
v_head_2585_ = lean_ctor_get(v_x_2576_, 0);
v_tail_2586_ = lean_ctor_get(v_x_2576_, 1);
v_isSharedCheck_2603_ = !lean_is_exclusive(v_x_2576_);
if (v_isSharedCheck_2603_ == 0)
{
v___x_2588_ = v_x_2576_;
v_isShared_2589_ = v_isSharedCheck_2603_;
goto v_resetjp_2587_;
}
else
{
lean_inc(v_tail_2586_);
lean_inc(v_head_2585_);
lean_dec(v_x_2576_);
v___x_2588_ = lean_box(0);
v_isShared_2589_ = v_isSharedCheck_2603_;
goto v_resetjp_2587_;
}
v_resetjp_2587_:
{
lean_object* v___y_2590_; uint8_t v___y_2591_; 
{
struct lean_results_1 _res = l_Lean_Expr_applySymm(v_head_2585_, v_symm_2575_, v___y_2578_, v___y_2579_, v___y_2580_, v___y_2581_);
v___y_2590_ = _res.v0;
v___y_2591_ = _res.v1;
}
if (v___y_2591_ == 0)
{
lean_object* v___x_2593_; 
if (v_isShared_2589_ == 0)
{
lean_ctor_set(v___x_2588_, 1, v_x_2577_);
lean_ctor_set(v___x_2588_, 0, v___y_2590_);
v___x_2593_ = v___x_2588_;
goto v_reusejp_2592_;
}
else
{
lean_object* v_reuseFailAlloc_2596_; 
v_reuseFailAlloc_2596_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2596_, 0, v___y_2590_);
lean_ctor_set(v_reuseFailAlloc_2596_, 1, v_x_2577_);
v___x_2593_ = v_reuseFailAlloc_2596_;
goto v_reusejp_2592_;
}
v_reusejp_2592_:
{
v_x_2576_ = v_tail_2586_;
v_x_2577_ = v___x_2593_;
goto _start;
}
}
else
{
uint8_t v___x_2597_; 
lean_del_object(v___x_2588_);
v___x_2597_ = l_Lean_Exception_isInterrupt(v___y_2590_);
if (v___x_2597_ == 0)
{
uint8_t v___x_2598_; 
lean_inc(v___y_2590_);
v___x_2598_ = l_Lean_Exception_isRuntime(v___y_2590_);
if (v___x_2598_ == 0)
{
lean_dec(v___y_2590_);
v_x_2576_ = v_tail_2586_;
goto _start;
}
else
{
uint8_t v_tag_2601_; 
lean_dec(v_tail_2586_);
lean_dec(v_x_2577_);
v_tag_2601_ = 1;
struct lean_results_1 _res = {v___y_2590_, v_tag_2601_};
return _res;
}
}
else
{
uint8_t v_tag_2602_; 
lean_dec(v_tail_2586_);
lean_dec(v_x_2577_);
v_tag_2602_ = 1;
struct lean_results_1 _res = {v___y_2590_, v_tag_2602_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2583_; uint8_t v_tag_2584_; 
v___x_2583_ = l_List_reverse___redArg(v_x_2577_);
v_tag_2584_ = 0;
struct lean_results_1 _res = {v___x_2583_, v_tag_2584_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_filterMapM_loop___at___00Lean_Meta_SolveByElim_saturateSymm_spec__0___boxed(lean_object* v_symm_2604_, lean_object* v_x_2605_, lean_object* v_x_2606_, lean_object* v___y_2607_, lean_object* v___y_2608_, lean_object* v___y_2609_, lean_object* v___y_2610_, lean_object* v___y_2611_){
_start:
{
uint8_t v_symm_boxed_2612_; lean_object* v_res_2613_; 
v_symm_boxed_2612_ = lean_unbox(v_symm_2604_);
{
struct lean_results_1 _res = l_List_filterMapM_loop___at___00Lean_Meta_SolveByElim_saturateSymm_spec__0(v_symm_boxed_2612_, v_x_2605_, v_x_2606_, v___y_2607_, v___y_2608_, v___y_2609_, v___y_2610_);
v_res_2613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2613_, 0, _res.v0);
}
lean_dec(v___y_2610_);
lean_dec_ref(v___y_2609_);
lean_dec(v___y_2608_);
lean_dec_ref(v___y_2607_);
return v_res_2613_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_saturateSymm(uint8_t v_symm_2614_, lean_object* v_hyps_2615_, lean_object* v_a_2616_, lean_object* v_a_2617_, lean_object* v_a_2618_, lean_object* v_a_2619_){
_start:
{
if (v_symm_2614_ == 0)
{
uint8_t v_tag_2621_; 
v_tag_2621_ = 0;
struct lean_results_1 _res = {v_hyps_2615_, v_tag_2621_};
return _res;
}
else
{
lean_object* v___x_2622_; lean_object* v___y_2623_; uint8_t v___y_2624_; 
v___x_2622_ = lean_box(0);
lean_inc(v_hyps_2615_);
{
struct lean_results_1 _res = l_List_filterMapM_loop___at___00Lean_Meta_SolveByElim_saturateSymm_spec__0(v_symm_2614_, v_hyps_2615_, v___x_2622_, v_a_2616_, v_a_2617_, v_a_2618_, v_a_2619_);
v___y_2623_ = _res.v0;
v___y_2624_ = _res.v1;
}
if (v___y_2624_ == 0)
{
lean_object* v___x_2625_; uint8_t v_tag_2626_; 
v___x_2625_ = l_List_appendTR___redArg(v_hyps_2615_, v___y_2623_);
v_tag_2626_ = 0;
struct lean_results_1 _res = {v___x_2625_, v_tag_2626_};
return _res;
}
else
{
lean_dec(v_hyps_2615_);
struct lean_results_1 _res = {v___y_2623_, v___y_2624_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_saturateSymm___boxed(lean_object* v_symm_2627_, lean_object* v_hyps_2628_, lean_object* v_a_2629_, lean_object* v_a_2630_, lean_object* v_a_2631_, lean_object* v_a_2632_, lean_object* v_a_2633_){
_start:
{
uint8_t v_symm_boxed_2634_; lean_object* v_res_2635_; 
v_symm_boxed_2634_ = lean_unbox(v_symm_2627_);
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_saturateSymm(v_symm_boxed_2634_, v_hyps_2628_, v_a_2629_, v_a_2630_, v_a_2631_, v_a_2632_);
v_res_2635_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2635_, 0, _res.v0);
}
lean_dec(v_a_2632_);
lean_dec_ref(v_a_2631_);
lean_dec(v_a_2630_);
lean_dec_ref(v_a_2629_);
return v_res_2635_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2_spec__5___redArg(lean_object* v_as_2636_, size_t v_sz_2637_, size_t v_i_2638_, lean_object* v_b_2639_){
_start:
{
uint8_t v___x_2641_; 
v___x_2641_ = lean_usize_dec_lt(v_i_2638_, v_sz_2637_);
if (v___x_2641_ == 0)
{
uint8_t v_tag_2642_; 
v_tag_2642_ = 0;
struct lean_results_1 _res = {v_b_2639_, v_tag_2642_};
return _res;
}
else
{
lean_object* v_snd_2643_; lean_object* v___x_2645_; uint8_t v_isShared_2646_; uint8_t v_isSharedCheck_2662_; 
v_snd_2643_ = lean_ctor_get(v_b_2639_, 1);
v_isSharedCheck_2662_ = !lean_is_exclusive(v_b_2639_);
if (v_isSharedCheck_2662_ == 0)
{
lean_object* v_unused_2663_; 
v_unused_2663_ = lean_ctor_get(v_b_2639_, 0);
lean_dec(v_unused_2663_);
v___x_2645_ = v_b_2639_;
v_isShared_2646_ = v_isSharedCheck_2662_;
goto v_resetjp_2644_;
}
else
{
lean_inc(v_snd_2643_);
lean_dec(v_b_2639_);
v___x_2645_ = lean_box(0);
v_isShared_2646_ = v_isSharedCheck_2662_;
goto v_resetjp_2644_;
}
v_resetjp_2644_:
{
lean_object* v___x_2647_; lean_object* v_a_2649_; lean_object* v_a_2657_; 
v___x_2647_ = lean_box(0);
v_a_2657_ = lean_array_uget_borrowed(v_as_2636_, v_i_2638_);
if (!lean_is_scalar(v_a_2657_))
{
lean_object* v_val_2658_; uint8_t v___x_2659_; 
v_val_2658_ = lean_ctor_get(v_a_2657_, 0);
v___x_2659_ = l_Lean_LocalDecl_isImplementationDetail(v_val_2658_);
if (v___x_2659_ == 0)
{
lean_object* v___x_2660_; lean_object* v___x_2661_; 
lean_inc(v_val_2658_);
v___x_2660_ = l_Lean_LocalDecl_toExpr(v_val_2658_);
v___x_2661_ = lean_array_push(v_snd_2643_, v___x_2660_);
v_a_2649_ = v___x_2661_;
goto v___jp_2648_;
}
else
{
v_a_2649_ = v_snd_2643_;
goto v___jp_2648_;
}
}
else
{
v_a_2649_ = v_snd_2643_;
goto v___jp_2648_;
}
v___jp_2648_:
{
lean_object* v___x_2651_; 
if (v_isShared_2646_ == 0)
{
lean_ctor_set(v___x_2645_, 1, v_a_2649_);
lean_ctor_set(v___x_2645_, 0, v___x_2647_);
v___x_2651_ = v___x_2645_;
goto v_reusejp_2650_;
}
else
{
lean_object* v_reuseFailAlloc_2656_; 
v_reuseFailAlloc_2656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2656_, 0, v___x_2647_);
lean_ctor_set(v_reuseFailAlloc_2656_, 1, v_a_2649_);
v___x_2651_ = v_reuseFailAlloc_2656_;
goto v_reusejp_2650_;
}
v_reusejp_2650_:
{
size_t v___x_2652_; size_t v___x_2653_; 
v___x_2652_ = ((size_t)1ULL);
v___x_2653_ = lean_usize_add(v_i_2638_, v___x_2652_);
v_i_2638_ = v___x_2653_;
v_b_2639_ = v___x_2651_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2_spec__5___redArg___boxed(lean_object* v_as_2664_, lean_object* v_sz_2665_, lean_object* v_i_2666_, lean_object* v_b_2667_, lean_object* v___y_2668_){
_start:
{
size_t v_sz_boxed_2669_; size_t v_i_boxed_2670_; lean_object* v_res_2671_; 
v_sz_boxed_2669_ = lean_unbox_usize(v_sz_2665_);
lean_dec(v_sz_2665_);
v_i_boxed_2670_ = lean_unbox_usize(v_i_2666_);
lean_dec(v_i_2666_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2_spec__5___redArg(v_as_2664_, v_sz_boxed_2669_, v_i_boxed_2670_, v_b_2667_);
v_res_2671_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2671_, 0, _res.v0);
}
lean_dec_ref(v_as_2664_);
return v_res_2671_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2(lean_object* v_as_2672_, size_t v_sz_2673_, size_t v_i_2674_, lean_object* v_b_2675_, lean_object* v___y_2676_, lean_object* v___y_2677_, lean_object* v___y_2678_, lean_object* v___y_2679_, lean_object* v___y_2680_, lean_object* v___y_2681_){
_start:
{
uint8_t v___x_2683_; 
v___x_2683_ = lean_usize_dec_lt(v_i_2674_, v_sz_2673_);
if (v___x_2683_ == 0)
{
uint8_t v_tag_2684_; 
v_tag_2684_ = 0;
struct lean_results_1 _res = {v_b_2675_, v_tag_2684_};
return _res;
}
else
{
lean_object* v_snd_2685_; lean_object* v___x_2687_; uint8_t v_isShared_2688_; uint8_t v_isSharedCheck_2704_; 
v_snd_2685_ = lean_ctor_get(v_b_2675_, 1);
v_isSharedCheck_2704_ = !lean_is_exclusive(v_b_2675_);
if (v_isSharedCheck_2704_ == 0)
{
lean_object* v_unused_2705_; 
v_unused_2705_ = lean_ctor_get(v_b_2675_, 0);
lean_dec(v_unused_2705_);
v___x_2687_ = v_b_2675_;
v_isShared_2688_ = v_isSharedCheck_2704_;
goto v_resetjp_2686_;
}
else
{
lean_inc(v_snd_2685_);
lean_dec(v_b_2675_);
v___x_2687_ = lean_box(0);
v_isShared_2688_ = v_isSharedCheck_2704_;
goto v_resetjp_2686_;
}
v_resetjp_2686_:
{
lean_object* v___x_2689_; lean_object* v_a_2691_; lean_object* v_a_2699_; 
v___x_2689_ = lean_box(0);
v_a_2699_ = lean_array_uget_borrowed(v_as_2672_, v_i_2674_);
if (!lean_is_scalar(v_a_2699_))
{
lean_object* v_val_2700_; uint8_t v___x_2701_; 
v_val_2700_ = lean_ctor_get(v_a_2699_, 0);
v___x_2701_ = l_Lean_LocalDecl_isImplementationDetail(v_val_2700_);
if (v___x_2701_ == 0)
{
lean_object* v___x_2702_; lean_object* v___x_2703_; 
lean_inc(v_val_2700_);
v___x_2702_ = l_Lean_LocalDecl_toExpr(v_val_2700_);
v___x_2703_ = lean_array_push(v_snd_2685_, v___x_2702_);
v_a_2691_ = v___x_2703_;
goto v___jp_2690_;
}
else
{
v_a_2691_ = v_snd_2685_;
goto v___jp_2690_;
}
}
else
{
v_a_2691_ = v_snd_2685_;
goto v___jp_2690_;
}
v___jp_2690_:
{
lean_object* v___x_2693_; 
if (v_isShared_2688_ == 0)
{
lean_ctor_set(v___x_2687_, 1, v_a_2691_);
lean_ctor_set(v___x_2687_, 0, v___x_2689_);
v___x_2693_ = v___x_2687_;
goto v_reusejp_2692_;
}
else
{
lean_object* v_reuseFailAlloc_2698_; 
v_reuseFailAlloc_2698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2698_, 0, v___x_2689_);
lean_ctor_set(v_reuseFailAlloc_2698_, 1, v_a_2691_);
v___x_2693_ = v_reuseFailAlloc_2698_;
goto v_reusejp_2692_;
}
v_reusejp_2692_:
{
size_t v___x_2694_; size_t v___x_2695_; 
v___x_2694_ = ((size_t)1ULL);
v___x_2695_ = lean_usize_add(v_i_2674_, v___x_2694_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2_spec__5___redArg(v_as_2672_, v_sz_2673_, v___x_2695_, v___x_2693_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2___boxed(lean_object* v_as_2706_, lean_object* v_sz_2707_, lean_object* v_i_2708_, lean_object* v_b_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_, lean_object* v___y_2713_, lean_object* v___y_2714_, lean_object* v___y_2715_, lean_object* v___y_2716_){
_start:
{
size_t v_sz_boxed_2717_; size_t v_i_boxed_2718_; lean_object* v_res_2719_; 
v_sz_boxed_2717_ = lean_unbox_usize(v_sz_2707_);
lean_dec(v_sz_2707_);
v_i_boxed_2718_ = lean_unbox_usize(v_i_2708_);
lean_dec(v_i_2708_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2(v_as_2706_, v_sz_boxed_2717_, v_i_boxed_2718_, v_b_2709_, v___y_2710_, v___y_2711_, v___y_2712_, v___y_2713_, v___y_2714_, v___y_2715_);
v_res_2719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2719_, 0, _res.v0);
}
lean_dec(v___y_2715_);
lean_dec_ref(v___y_2714_);
lean_dec(v___y_2713_);
lean_dec_ref(v___y_2712_);
lean_dec(v___y_2711_);
lean_dec_ref(v___y_2710_);
lean_dec_ref(v_as_2706_);
return v_res_2719_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(lean_object* v_as_2720_, size_t v_sz_2721_, size_t v_i_2722_, lean_object* v_b_2723_){
_start:
{
uint8_t v___x_2725_; 
v___x_2725_ = lean_usize_dec_lt(v_i_2722_, v_sz_2721_);
if (v___x_2725_ == 0)
{
uint8_t v_tag_2726_; 
v_tag_2726_ = 0;
struct lean_results_1 _res = {v_b_2723_, v_tag_2726_};
return _res;
}
else
{
lean_object* v_snd_2727_; lean_object* v___x_2729_; uint8_t v_isShared_2730_; uint8_t v_isSharedCheck_2746_; 
v_snd_2727_ = lean_ctor_get(v_b_2723_, 1);
v_isSharedCheck_2746_ = !lean_is_exclusive(v_b_2723_);
if (v_isSharedCheck_2746_ == 0)
{
lean_object* v_unused_2747_; 
v_unused_2747_ = lean_ctor_get(v_b_2723_, 0);
lean_dec(v_unused_2747_);
v___x_2729_ = v_b_2723_;
v_isShared_2730_ = v_isSharedCheck_2746_;
goto v_resetjp_2728_;
}
else
{
lean_inc(v_snd_2727_);
lean_dec(v_b_2723_);
v___x_2729_ = lean_box(0);
v_isShared_2730_ = v_isSharedCheck_2746_;
goto v_resetjp_2728_;
}
v_resetjp_2728_:
{
lean_object* v___x_2731_; lean_object* v_a_2733_; lean_object* v_a_2741_; 
v___x_2731_ = lean_box(0);
v_a_2741_ = lean_array_uget_borrowed(v_as_2720_, v_i_2722_);
if (!lean_is_scalar(v_a_2741_))
{
lean_object* v_val_2742_; uint8_t v___x_2743_; 
v_val_2742_ = lean_ctor_get(v_a_2741_, 0);
v___x_2743_ = l_Lean_LocalDecl_isImplementationDetail(v_val_2742_);
if (v___x_2743_ == 0)
{
lean_object* v___x_2744_; lean_object* v___x_2745_; 
lean_inc(v_val_2742_);
v___x_2744_ = l_Lean_LocalDecl_toExpr(v_val_2742_);
v___x_2745_ = lean_array_push(v_snd_2727_, v___x_2744_);
v_a_2733_ = v___x_2745_;
goto v___jp_2732_;
}
else
{
v_a_2733_ = v_snd_2727_;
goto v___jp_2732_;
}
}
else
{
v_a_2733_ = v_snd_2727_;
goto v___jp_2732_;
}
v___jp_2732_:
{
lean_object* v___x_2735_; 
if (v_isShared_2730_ == 0)
{
lean_ctor_set(v___x_2729_, 1, v_a_2733_);
lean_ctor_set(v___x_2729_, 0, v___x_2731_);
v___x_2735_ = v___x_2729_;
goto v_reusejp_2734_;
}
else
{
lean_object* v_reuseFailAlloc_2740_; 
v_reuseFailAlloc_2740_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2740_, 0, v___x_2731_);
lean_ctor_set(v_reuseFailAlloc_2740_, 1, v_a_2733_);
v___x_2735_ = v_reuseFailAlloc_2740_;
goto v_reusejp_2734_;
}
v_reusejp_2734_:
{
size_t v___x_2736_; size_t v___x_2737_; 
v___x_2736_ = ((size_t)1ULL);
v___x_2737_ = lean_usize_add(v_i_2722_, v___x_2736_);
v_i_2722_ = v___x_2737_;
v_b_2723_ = v___x_2735_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3_spec__4___redArg___boxed(lean_object* v_as_2748_, lean_object* v_sz_2749_, lean_object* v_i_2750_, lean_object* v_b_2751_, lean_object* v___y_2752_){
_start:
{
size_t v_sz_boxed_2753_; size_t v_i_boxed_2754_; lean_object* v_res_2755_; 
v_sz_boxed_2753_ = lean_unbox_usize(v_sz_2749_);
lean_dec(v_sz_2749_);
v_i_boxed_2754_ = lean_unbox_usize(v_i_2750_);
lean_dec(v_i_2750_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(v_as_2748_, v_sz_boxed_2753_, v_i_boxed_2754_, v_b_2751_);
v_res_2755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2755_, 0, _res.v0);
}
lean_dec_ref(v_as_2748_);
return v_res_2755_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3(lean_object* v_as_2756_, size_t v_sz_2757_, size_t v_i_2758_, lean_object* v_b_2759_, lean_object* v___y_2760_, lean_object* v___y_2761_, lean_object* v___y_2762_, lean_object* v___y_2763_, lean_object* v___y_2764_, lean_object* v___y_2765_){
_start:
{
uint8_t v___x_2767_; 
v___x_2767_ = lean_usize_dec_lt(v_i_2758_, v_sz_2757_);
if (v___x_2767_ == 0)
{
uint8_t v_tag_2768_; 
v_tag_2768_ = 0;
struct lean_results_1 _res = {v_b_2759_, v_tag_2768_};
return _res;
}
else
{
lean_object* v_snd_2769_; lean_object* v___x_2771_; uint8_t v_isShared_2772_; uint8_t v_isSharedCheck_2788_; 
v_snd_2769_ = lean_ctor_get(v_b_2759_, 1);
v_isSharedCheck_2788_ = !lean_is_exclusive(v_b_2759_);
if (v_isSharedCheck_2788_ == 0)
{
lean_object* v_unused_2789_; 
v_unused_2789_ = lean_ctor_get(v_b_2759_, 0);
lean_dec(v_unused_2789_);
v___x_2771_ = v_b_2759_;
v_isShared_2772_ = v_isSharedCheck_2788_;
goto v_resetjp_2770_;
}
else
{
lean_inc(v_snd_2769_);
lean_dec(v_b_2759_);
v___x_2771_ = lean_box(0);
v_isShared_2772_ = v_isSharedCheck_2788_;
goto v_resetjp_2770_;
}
v_resetjp_2770_:
{
lean_object* v___x_2773_; lean_object* v_a_2775_; lean_object* v_a_2783_; 
v___x_2773_ = lean_box(0);
v_a_2783_ = lean_array_uget_borrowed(v_as_2756_, v_i_2758_);
if (!lean_is_scalar(v_a_2783_))
{
lean_object* v_val_2784_; uint8_t v___x_2785_; 
v_val_2784_ = lean_ctor_get(v_a_2783_, 0);
v___x_2785_ = l_Lean_LocalDecl_isImplementationDetail(v_val_2784_);
if (v___x_2785_ == 0)
{
lean_object* v___x_2786_; lean_object* v___x_2787_; 
lean_inc(v_val_2784_);
v___x_2786_ = l_Lean_LocalDecl_toExpr(v_val_2784_);
v___x_2787_ = lean_array_push(v_snd_2769_, v___x_2786_);
v_a_2775_ = v___x_2787_;
goto v___jp_2774_;
}
else
{
v_a_2775_ = v_snd_2769_;
goto v___jp_2774_;
}
}
else
{
v_a_2775_ = v_snd_2769_;
goto v___jp_2774_;
}
v___jp_2774_:
{
lean_object* v___x_2777_; 
if (v_isShared_2772_ == 0)
{
lean_ctor_set(v___x_2771_, 1, v_a_2775_);
lean_ctor_set(v___x_2771_, 0, v___x_2773_);
v___x_2777_ = v___x_2771_;
goto v_reusejp_2776_;
}
else
{
lean_object* v_reuseFailAlloc_2782_; 
v_reuseFailAlloc_2782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2782_, 0, v___x_2773_);
lean_ctor_set(v_reuseFailAlloc_2782_, 1, v_a_2775_);
v___x_2777_ = v_reuseFailAlloc_2782_;
goto v_reusejp_2776_;
}
v_reusejp_2776_:
{
size_t v___x_2778_; size_t v___x_2779_; 
v___x_2778_ = ((size_t)1ULL);
v___x_2779_ = lean_usize_add(v_i_2758_, v___x_2778_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(v_as_2756_, v_sz_2757_, v___x_2779_, v___x_2777_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_as_2790_, lean_object* v_sz_2791_, lean_object* v_i_2792_, lean_object* v_b_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_, lean_object* v___y_2800_){
_start:
{
size_t v_sz_boxed_2801_; size_t v_i_boxed_2802_; lean_object* v_res_2803_; 
v_sz_boxed_2801_ = lean_unbox_usize(v_sz_2791_);
lean_dec(v_sz_2791_);
v_i_boxed_2802_ = lean_unbox_usize(v_i_2792_);
lean_dec(v_i_2792_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3(v_as_2790_, v_sz_boxed_2801_, v_i_boxed_2802_, v_b_2793_, v___y_2794_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_, v___y_2799_);
v_res_2803_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2803_, 0, _res.v0);
}
lean_dec(v___y_2799_);
lean_dec_ref(v___y_2798_);
lean_dec(v___y_2797_);
lean_dec_ref(v___y_2796_);
lean_dec(v___y_2795_);
lean_dec_ref(v___y_2794_);
lean_dec_ref(v_as_2790_);
return v_res_2803_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1(lean_object* v_init_2804_, lean_object* v_n_2805_, lean_object* v_b_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_, lean_object* v___y_2811_, lean_object* v___y_2812_){
_start:
{
if (lean_ptr_tag(v_n_2805_) == 0)
{
lean_object* v_cs_2814_; lean_object* v___x_2815_; lean_object* v___x_2816_; size_t v_sz_2817_; size_t v___x_2818_; lean_object* v___y_2819_; uint8_t v___y_2820_; 
v_cs_2814_ = lean_ctor_get(v_n_2805_, 0);
v___x_2815_ = lean_box(0);
v___x_2816_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2816_, 0, v___x_2815_);
lean_ctor_set(v___x_2816_, 1, v_b_2806_);
v_sz_2817_ = lean_array_size(v_cs_2814_);
v___x_2818_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__2(v_init_2804_, v_cs_2814_, v_sz_2817_, v___x_2818_, v___x_2816_, v___y_2807_, v___y_2808_, v___y_2809_, v___y_2810_, v___y_2811_, v___y_2812_);
v___y_2819_ = _res.v0;
v___y_2820_ = _res.v1;
}
if (v___y_2820_ == 0)
{
lean_object* v_fst_2821_; 
v_fst_2821_ = lean_ctor_get(v___y_2819_, 0);
if (!lean_is_scalar(v_fst_2821_))
{
lean_object* v_val_2825_; uint8_t v_tag_2826_; 
lean_inc_ref(v_fst_2821_);
lean_dec(v___y_2819_);
v_val_2825_ = lean_ctor_get(v_fst_2821_, 0);
lean_inc(v_val_2825_);
lean_dec_ref_known(v_fst_2821_, 1);
v_tag_2826_ = 0;
struct lean_results_1 _res = {v_val_2825_, v_tag_2826_};
return _res;
}
else
{
lean_object* v_snd_2822_; lean_object* v___x_2823_; uint8_t v_tag_2824_; 
v_snd_2822_ = lean_ctor_get(v___y_2819_, 1);
lean_inc(v_snd_2822_);
lean_dec(v___y_2819_);
v___x_2823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2823_, 0, v_snd_2822_);
v_tag_2824_ = 0;
struct lean_results_1 _res = {v___x_2823_, v_tag_2824_};
return _res;
}
}
else
{
uint8_t v_tag_2827_; 
v_tag_2827_ = 1;
struct lean_results_1 _res = {v___y_2819_, v_tag_2827_};
return _res;
}
}
else
{
lean_object* v_vs_2828_; lean_object* v___x_2829_; lean_object* v___x_2830_; size_t v_sz_2831_; size_t v___x_2832_; lean_object* v___y_2833_; uint8_t v___y_2834_; 
v_vs_2828_ = lean_ctor_get(v_n_2805_, 0);
v___x_2829_ = lean_box(0);
v___x_2830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2830_, 0, v___x_2829_);
lean_ctor_set(v___x_2830_, 1, v_b_2806_);
v_sz_2831_ = lean_array_size(v_vs_2828_);
v___x_2832_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3(v_vs_2828_, v_sz_2831_, v___x_2832_, v___x_2830_, v___y_2807_, v___y_2808_, v___y_2809_, v___y_2810_, v___y_2811_, v___y_2812_);
v___y_2833_ = _res.v0;
v___y_2834_ = _res.v1;
}
if (v___y_2834_ == 0)
{
lean_object* v_fst_2835_; 
v_fst_2835_ = lean_ctor_get(v___y_2833_, 0);
if (!lean_is_scalar(v_fst_2835_))
{
lean_object* v_val_2839_; uint8_t v_tag_2840_; 
lean_inc_ref(v_fst_2835_);
lean_dec(v___y_2833_);
v_val_2839_ = lean_ctor_get(v_fst_2835_, 0);
lean_inc(v_val_2839_);
lean_dec_ref_known(v_fst_2835_, 1);
v_tag_2840_ = 0;
struct lean_results_1 _res = {v_val_2839_, v_tag_2840_};
return _res;
}
else
{
lean_object* v_snd_2836_; lean_object* v___x_2837_; uint8_t v_tag_2838_; 
v_snd_2836_ = lean_ctor_get(v___y_2833_, 1);
lean_inc(v_snd_2836_);
lean_dec(v___y_2833_);
v___x_2837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2837_, 0, v_snd_2836_);
v_tag_2838_ = 0;
struct lean_results_1 _res = {v___x_2837_, v_tag_2838_};
return _res;
}
}
else
{
uint8_t v_tag_2841_; 
v_tag_2841_ = 1;
struct lean_results_1 _res = {v___y_2833_, v_tag_2841_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__2(lean_object* v_init_2842_, lean_object* v_as_2843_, size_t v_sz_2844_, size_t v_i_2845_, lean_object* v_b_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_, lean_object* v___y_2851_, lean_object* v___y_2852_){
_start:
{
uint8_t v___x_2854_; 
v___x_2854_ = lean_usize_dec_lt(v_i_2845_, v_sz_2844_);
if (v___x_2854_ == 0)
{
uint8_t v_tag_2855_; 
v_tag_2855_ = 0;
struct lean_results_1 _res = {v_b_2846_, v_tag_2855_};
return _res;
}
else
{
lean_object* v_snd_2856_; lean_object* v___x_2858_; uint8_t v_isShared_2859_; uint8_t v_isSharedCheck_2878_; 
v_snd_2856_ = lean_ctor_get(v_b_2846_, 1);
v_isSharedCheck_2878_ = !lean_is_exclusive(v_b_2846_);
if (v_isSharedCheck_2878_ == 0)
{
lean_object* v_unused_2879_; 
v_unused_2879_ = lean_ctor_get(v_b_2846_, 0);
lean_dec(v_unused_2879_);
v___x_2858_ = v_b_2846_;
v_isShared_2859_ = v_isSharedCheck_2878_;
goto v_resetjp_2857_;
}
else
{
lean_inc(v_snd_2856_);
lean_dec(v_b_2846_);
v___x_2858_ = lean_box(0);
v_isShared_2859_ = v_isSharedCheck_2878_;
goto v_resetjp_2857_;
}
v_resetjp_2857_:
{
lean_object* v___x_2860_; lean_object* v_a_2861_; lean_object* v___y_2862_; uint8_t v___y_2863_; 
v___x_2860_ = lean_box(0);
v_a_2861_ = lean_array_uget_borrowed(v_as_2843_, v_i_2845_);
lean_inc(v_snd_2856_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1(v_init_2842_, v_a_2861_, v_snd_2856_, v___y_2847_, v___y_2848_, v___y_2849_, v___y_2850_, v___y_2851_, v___y_2852_);
v___y_2862_ = _res.v0;
v___y_2863_ = _res.v1;
}
if (v___y_2863_ == 0)
{
if (lean_obj_tag(v___y_2862_) == 0)
{
lean_object* v___x_2864_; lean_object* v___x_2866_; 
v___x_2864_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2864_, 0, v___y_2862_);
if (v_isShared_2859_ == 0)
{
lean_ctor_set(v___x_2858_, 0, v___x_2864_);
v___x_2866_ = v___x_2858_;
goto v_reusejp_2865_;
}
else
{
lean_object* v_reuseFailAlloc_2868_; 
v_reuseFailAlloc_2868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2868_, 0, v___x_2864_);
lean_ctor_set(v_reuseFailAlloc_2868_, 1, v_snd_2856_);
v___x_2866_ = v_reuseFailAlloc_2868_;
goto v_reusejp_2865_;
}
v_reusejp_2865_:
{
uint8_t v_tag_2867_; 
v_tag_2867_ = 0;
struct lean_results_1 _res = {v___x_2866_, v_tag_2867_};
return _res;
}
}
else
{
lean_object* v_a_2869_; lean_object* v___x_2871_; 
lean_dec(v_snd_2856_);
v_a_2869_ = lean_ctor_get(v___y_2862_, 0);
lean_inc(v_a_2869_);
lean_dec_ref_known(v___y_2862_, 1);
if (v_isShared_2859_ == 0)
{
lean_ctor_set(v___x_2858_, 1, v_a_2869_);
lean_ctor_set(v___x_2858_, 0, v___x_2860_);
v___x_2871_ = v___x_2858_;
goto v_reusejp_2870_;
}
else
{
lean_object* v_reuseFailAlloc_2876_; 
v_reuseFailAlloc_2876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2876_, 0, v___x_2860_);
lean_ctor_set(v_reuseFailAlloc_2876_, 1, v_a_2869_);
v___x_2871_ = v_reuseFailAlloc_2876_;
goto v_reusejp_2870_;
}
v_reusejp_2870_:
{
size_t v___x_2872_; size_t v___x_2873_; 
v___x_2872_ = ((size_t)1ULL);
v___x_2873_ = lean_usize_add(v_i_2845_, v___x_2872_);
v_i_2845_ = v___x_2873_;
v_b_2846_ = v___x_2871_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2877_; 
lean_del_object(v___x_2858_);
lean_dec(v_snd_2856_);
v_tag_2877_ = 1;
struct lean_results_1 _res = {v___y_2862_, v_tag_2877_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_init_2880_, lean_object* v_as_2881_, lean_object* v_sz_2882_, lean_object* v_i_2883_, lean_object* v_b_2884_, lean_object* v___y_2885_, lean_object* v___y_2886_, lean_object* v___y_2887_, lean_object* v___y_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_){
_start:
{
size_t v_sz_boxed_2892_; size_t v_i_boxed_2893_; lean_object* v_res_2894_; 
v_sz_boxed_2892_ = lean_unbox_usize(v_sz_2882_);
lean_dec(v_sz_2882_);
v_i_boxed_2893_ = lean_unbox_usize(v_i_2883_);
lean_dec(v_i_2883_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__2(v_init_2880_, v_as_2881_, v_sz_boxed_2892_, v_i_boxed_2893_, v_b_2884_, v___y_2885_, v___y_2886_, v___y_2887_, v___y_2888_, v___y_2889_, v___y_2890_);
v_res_2894_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2894_, 0, _res.v0);
}
lean_dec(v___y_2890_);
lean_dec_ref(v___y_2889_);
lean_dec(v___y_2888_);
lean_dec_ref(v___y_2887_);
lean_dec(v___y_2886_);
lean_dec_ref(v___y_2885_);
lean_dec_ref(v_as_2881_);
lean_dec_ref(v_init_2880_);
return v_res_2894_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1___boxed(lean_object* v_init_2895_, lean_object* v_n_2896_, lean_object* v_b_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_, lean_object* v___y_2902_, lean_object* v___y_2903_, lean_object* v___y_2904_){
_start:
{
lean_object* v_res_2905_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1(v_init_2895_, v_n_2896_, v_b_2897_, v___y_2898_, v___y_2899_, v___y_2900_, v___y_2901_, v___y_2902_, v___y_2903_);
v_res_2905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2905_, 0, _res.v0);
}
lean_dec(v___y_2903_);
lean_dec_ref(v___y_2902_);
lean_dec(v___y_2901_);
lean_dec_ref(v___y_2900_);
lean_dec(v___y_2899_);
lean_dec_ref(v___y_2898_);
lean_dec_ref(v_n_2896_);
lean_dec_ref(v_init_2895_);
return v_res_2905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0(lean_object* v_t_2906_, lean_object* v_init_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_){
_start:
{
lean_object* v_root_2915_; lean_object* v_tail_2916_; lean_object* v___y_2917_; uint8_t v___y_2918_; 
v_root_2915_ = lean_ctor_get(v_t_2906_, 0);
v_tail_2916_ = lean_ctor_get(v_t_2906_, 1);
lean_inc_ref(v_init_2907_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1(v_init_2907_, v_root_2915_, v_init_2907_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_, v___y_2912_, v___y_2913_);
v___y_2917_ = _res.v0;
v___y_2918_ = _res.v1;
}
lean_dec_ref(v_init_2907_);
if (v___y_2918_ == 0)
{
if (lean_obj_tag(v___y_2917_) == 0)
{
lean_object* v_a_2919_; uint8_t v_tag_2920_; 
v_a_2919_ = lean_ctor_get(v___y_2917_, 0);
lean_inc(v_a_2919_);
lean_dec_ref_known(v___y_2917_, 1);
v_tag_2920_ = 0;
struct lean_results_1 _res = {v_a_2919_, v_tag_2920_};
return _res;
}
else
{
lean_object* v_a_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; size_t v_sz_2924_; size_t v___x_2925_; lean_object* v___y_2926_; uint8_t v___y_2927_; 
v_a_2921_ = lean_ctor_get(v___y_2917_, 0);
lean_inc(v_a_2921_);
lean_dec_ref_known(v___y_2917_, 1);
v___x_2922_ = lean_box(0);
v___x_2923_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2923_, 0, v___x_2922_);
lean_ctor_set(v___x_2923_, 1, v_a_2921_);
v_sz_2924_ = lean_array_size(v_tail_2916_);
v___x_2925_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2(v_tail_2916_, v_sz_2924_, v___x_2925_, v___x_2923_, v___y_2908_, v___y_2909_, v___y_2910_, v___y_2911_, v___y_2912_, v___y_2913_);
v___y_2926_ = _res.v0;
v___y_2927_ = _res.v1;
}
if (v___y_2927_ == 0)
{
lean_object* v_fst_2928_; 
v_fst_2928_ = lean_ctor_get(v___y_2926_, 0);
if (!lean_is_scalar(v_fst_2928_))
{
lean_object* v_val_2931_; uint8_t v_tag_2932_; 
lean_inc_ref(v_fst_2928_);
lean_dec(v___y_2926_);
v_val_2931_ = lean_ctor_get(v_fst_2928_, 0);
lean_inc(v_val_2931_);
lean_dec_ref_known(v_fst_2928_, 1);
v_tag_2932_ = 0;
struct lean_results_1 _res = {v_val_2931_, v_tag_2932_};
return _res;
}
else
{
lean_object* v_snd_2929_; uint8_t v_tag_2930_; 
v_snd_2929_ = lean_ctor_get(v___y_2926_, 1);
lean_inc(v_snd_2929_);
lean_dec(v___y_2926_);
v_tag_2930_ = 0;
struct lean_results_1 _res = {v_snd_2929_, v_tag_2930_};
return _res;
}
}
else
{
uint8_t v_tag_2933_; 
v_tag_2933_ = 1;
struct lean_results_1 _res = {v___y_2926_, v_tag_2933_};
return _res;
}
}
}
else
{
uint8_t v_tag_2934_; 
v_tag_2934_ = 1;
struct lean_results_1 _res = {v___y_2917_, v_tag_2934_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0___boxed(lean_object* v_t_2935_, lean_object* v_init_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_, lean_object* v___y_2940_, lean_object* v___y_2941_, lean_object* v___y_2942_, lean_object* v___y_2943_){
_start:
{
lean_object* v_res_2944_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0(v_t_2935_, v_init_2936_, v___y_2937_, v___y_2938_, v___y_2939_, v___y_2940_, v___y_2941_, v___y_2942_);
v_res_2944_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2944_, 0, _res.v0);
}
lean_dec(v___y_2942_);
lean_dec_ref(v___y_2941_);
lean_dec(v___y_2940_);
lean_dec_ref(v___y_2939_);
lean_dec(v___y_2938_);
lean_dec_ref(v___y_2937_);
lean_dec_ref(v_t_2935_);
return v_res_2944_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0(lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_){
_start:
{
lean_object* v_lctx_2954_; lean_object* v_decls_2955_; lean_object* v_hs_2956_; 
v_lctx_2954_ = lean_ctor_get(v___y_2949_, 2);
v_decls_2955_ = lean_ctor_get(v_lctx_2954_, 1);
v_hs_2956_ = ((lean_object*)(l_Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0___closed__0));
return l_Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0(v_decls_2955_, v_hs_2956_, v___y_2947_, v___y_2948_, v___y_2949_, v___y_2950_, v___y_2951_, v___y_2952_);
}
}
LEAN_EXPORT lean_object* l_Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0___boxed(lean_object* v___y_2959_, lean_object* v___y_2960_, lean_object* v___y_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_){
_start:
{
lean_object* v_res_2966_; 
{
struct lean_results_1 _res = l_Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0(v___y_2959_, v___y_2960_, v___y_2961_, v___y_2962_, v___y_2963_, v___y_2964_);
v_res_2966_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2966_, 0, _res.v0);
}
lean_dec(v___y_2964_);
lean_dec_ref(v___y_2963_);
lean_dec(v___y_2962_);
lean_dec_ref(v___y_2961_);
lean_dec(v___y_2960_);
lean_dec_ref(v___y_2959_);
return v_res_2966_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_applyRules___lam__0(uint8_t v_only_2967_, lean_object* v_cfg_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_, lean_object* v___y_2971_, lean_object* v___y_2972_, lean_object* v___y_2973_, lean_object* v___y_2974_){
_start:
{
if (v_only_2967_ == 0)
{
lean_object* v___y_2976_; uint8_t v___y_2977_; 
{
struct lean_results_1 _res = l_Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0(v___y_2969_, v___y_2970_, v___y_2971_, v___y_2972_, v___y_2973_, v___y_2974_);
v___y_2976_ = _res.v0;
v___y_2977_ = _res.v1;
}
if (v___y_2977_ == 0)
{
lean_object* v_toApplyRulesConfig_2978_; uint8_t v_symm_2979_; lean_object* v___x_2980_; 
v_toApplyRulesConfig_2978_ = lean_ctor_get(v_cfg_2968_, 0);
v_symm_2979_ = lean_ctor_get_uint8(v_toApplyRulesConfig_2978_, sizeof(void*)*2 + 1);
v___x_2980_ = lean_array_to_list(v___y_2976_);
return l_Lean_Meta_SolveByElim_saturateSymm(v_symm_2979_, v___x_2980_, v___y_2971_, v___y_2972_, v___y_2973_, v___y_2974_);
}
else
{
uint8_t v_tag_2983_; 
v_tag_2983_ = 1;
struct lean_results_1 _res = {v___y_2976_, v_tag_2983_};
return _res;
}
}
else
{
lean_object* v___x_2984_; uint8_t v_tag_2985_; 
v___x_2984_ = lean_box(0);
v_tag_2985_ = 0;
struct lean_results_1 _res = {v___x_2984_, v_tag_2985_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_applyRules___lam__0___boxed(lean_object* v_only_2986_, lean_object* v_cfg_2987_, lean_object* v___y_2988_, lean_object* v___y_2989_, lean_object* v___y_2990_, lean_object* v___y_2991_, lean_object* v___y_2992_, lean_object* v___y_2993_, lean_object* v___y_2994_){
_start:
{
uint8_t v_only_boxed_2995_; lean_object* v_res_2996_; 
v_only_boxed_2995_ = lean_unbox(v_only_2986_);
{
struct lean_results_1 _res = l_Lean_MVarId_applyRules___lam__0(v_only_boxed_2995_, v_cfg_2987_, v___y_2988_, v___y_2989_, v___y_2990_, v___y_2991_, v___y_2992_, v___y_2993_);
v_res_2996_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2996_, 0, _res.v0);
}
lean_dec(v___y_2993_);
lean_dec_ref(v___y_2992_);
lean_dec(v___y_2991_);
lean_dec_ref(v___y_2990_);
lean_dec(v___y_2989_);
lean_dec_ref(v___y_2988_);
lean_dec_ref(v_cfg_2987_);
return v_res_2996_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_applyRules(lean_object* v_cfg_2997_, lean_object* v_lemmas_2998_, uint8_t v_only_2999_, lean_object* v_g_3000_, lean_object* v_a_3001_, lean_object* v_a_3002_, lean_object* v_a_3003_, lean_object* v_a_3004_){
_start:
{
lean_object* v_toApplyRulesConfig_3006_; uint8_t v_intro_3007_; uint8_t v_constructor_3008_; uint8_t v_suggestions_3009_; lean_object* v___x_3011_; uint8_t v_isShared_3012_; uint8_t v_isSharedCheck_3023_; 
v_toApplyRulesConfig_3006_ = lean_ctor_get(v_cfg_2997_, 0);
v_intro_3007_ = lean_ctor_get_uint8(v_cfg_2997_, sizeof(void*)*1 + 1);
v_constructor_3008_ = lean_ctor_get_uint8(v_cfg_2997_, sizeof(void*)*1 + 2);
v_suggestions_3009_ = lean_ctor_get_uint8(v_cfg_2997_, sizeof(void*)*1 + 3);
v_isSharedCheck_3023_ = !lean_is_exclusive(v_cfg_2997_);
if (v_isSharedCheck_3023_ == 0)
{
v___x_3011_ = v_cfg_2997_;
v_isShared_3012_ = v_isSharedCheck_3023_;
goto v_resetjp_3010_;
}
else
{
lean_inc(v_toApplyRulesConfig_3006_);
lean_dec(v_cfg_2997_);
v___x_3011_ = lean_box(0);
v_isShared_3012_ = v_isSharedCheck_3023_;
goto v_resetjp_3010_;
}
v_resetjp_3010_:
{
lean_object* v___x_3013_; lean_object* v_ctx_3014_; uint8_t v___x_3015_; lean_object* v___x_3017_; 
v___x_3013_ = lean_box(v_only_2999_);
v_ctx_3014_ = lean_alloc_closure((void*)(l_Lean_MVarId_applyRules___lam__0___boxed), 9, 1);
lean_closure_set(v_ctx_3014_, 0, v___x_3013_);
v___x_3015_ = 0;
if (v_isShared_3012_ == 0)
{
v___x_3017_ = v___x_3011_;
goto v_reusejp_3016_;
}
else
{
lean_object* v_reuseFailAlloc_3022_; 
v_reuseFailAlloc_3022_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v_reuseFailAlloc_3022_, 0, v_toApplyRulesConfig_3006_);
lean_ctor_set_uint8(v_reuseFailAlloc_3022_, sizeof(void*)*1 + 1, v_intro_3007_);
lean_ctor_set_uint8(v_reuseFailAlloc_3022_, sizeof(void*)*1 + 2, v_constructor_3008_);
lean_ctor_set_uint8(v_reuseFailAlloc_3022_, sizeof(void*)*1 + 3, v_suggestions_3009_);
v___x_3017_ = v_reuseFailAlloc_3022_;
goto v_reusejp_3016_;
}
v_reusejp_3016_:
{
lean_object* v___x_3018_; lean_object* v___x_3019_; 
lean_ctor_set_uint8(v___x_3017_, sizeof(void*)*1, v___x_3015_);
v___x_3018_ = lean_box(0);
v___x_3019_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3019_, 0, v_g_3000_);
lean_ctor_set(v___x_3019_, 1, v___x_3018_);
return l_Lean_Meta_SolveByElim_solveByElim(v___x_3017_, v_lemmas_2998_, v_ctx_3014_, v___x_3019_, v_a_3001_, v_a_3002_, v_a_3003_, v_a_3004_);
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_applyRules___boxed(lean_object* v_cfg_3024_, lean_object* v_lemmas_3025_, lean_object* v_only_3026_, lean_object* v_g_3027_, lean_object* v_a_3028_, lean_object* v_a_3029_, lean_object* v_a_3030_, lean_object* v_a_3031_, lean_object* v_a_3032_){
_start:
{
uint8_t v_only_boxed_3033_; lean_object* v_res_3034_; 
v_only_boxed_3033_ = lean_unbox(v_only_3026_);
{
struct lean_results_1 _res = l_Lean_MVarId_applyRules(v_cfg_3024_, v_lemmas_3025_, v_only_boxed_3033_, v_g_3027_, v_a_3028_, v_a_3029_, v_a_3030_, v_a_3031_);
v_res_3034_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3034_, 0, _res.v0);
}
lean_dec(v_a_3031_);
lean_dec_ref(v_a_3030_);
lean_dec(v_a_3029_);
lean_dec_ref(v_a_3028_);
return v_res_3034_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2_spec__5(lean_object* v_as_3035_, size_t v_sz_3036_, size_t v_i_3037_, lean_object* v_b_3038_, lean_object* v___y_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_, lean_object* v___y_3044_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2_spec__5___redArg(v_as_3035_, v_sz_3036_, v_i_3037_, v_b_3038_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2_spec__5___boxed(lean_object* v_as_3048_, lean_object* v_sz_3049_, lean_object* v_i_3050_, lean_object* v_b_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_){
_start:
{
size_t v_sz_boxed_3059_; size_t v_i_boxed_3060_; lean_object* v_res_3061_; 
v_sz_boxed_3059_ = lean_unbox_usize(v_sz_3049_);
lean_dec(v_sz_3049_);
v_i_boxed_3060_ = lean_unbox_usize(v_i_3050_);
lean_dec(v_i_3050_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__2_spec__5(v_as_3048_, v_sz_boxed_3059_, v_i_boxed_3060_, v_b_3051_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_, v___y_3056_, v___y_3057_);
v_res_3061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3061_, 0, _res.v0);
}
lean_dec(v___y_3057_);
lean_dec_ref(v___y_3056_);
lean_dec(v___y_3055_);
lean_dec_ref(v___y_3054_);
lean_dec(v___y_3053_);
lean_dec_ref(v___y_3052_);
lean_dec_ref(v_as_3048_);
return v_res_3061_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3_spec__4(lean_object* v_as_3062_, size_t v_sz_3063_, size_t v_i_3064_, lean_object* v_b_3065_, lean_object* v___y_3066_, lean_object* v___y_3067_, lean_object* v___y_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_, lean_object* v___y_3071_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3_spec__4___redArg(v_as_3062_, v_sz_3063_, v_i_3064_, v_b_3065_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3_spec__4___boxed(lean_object* v_as_3075_, lean_object* v_sz_3076_, lean_object* v_i_3077_, lean_object* v_b_3078_, lean_object* v___y_3079_, lean_object* v___y_3080_, lean_object* v___y_3081_, lean_object* v___y_3082_, lean_object* v___y_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_){
_start:
{
size_t v_sz_boxed_3086_; size_t v_i_boxed_3087_; lean_object* v_res_3088_; 
v_sz_boxed_3086_ = lean_unbox_usize(v_sz_3076_);
lean_dec(v_sz_3076_);
v_i_boxed_3087_ = lean_unbox_usize(v_i_3077_);
lean_dec(v_i_3077_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0_spec__0_spec__1_spec__3_spec__4(v_as_3075_, v_sz_boxed_3086_, v_i_boxed_3087_, v_b_3078_, v___y_3079_, v___y_3080_, v___y_3081_, v___y_3082_, v___y_3083_, v___y_3084_);
v_res_3088_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3088_, 0, _res.v0);
}
lean_dec(v___y_3084_);
lean_dec_ref(v___y_3083_);
lean_dec(v___y_3082_);
lean_dec_ref(v___y_3081_);
lean_dec(v___y_3080_);
lean_dec_ref(v___y_3079_);
lean_dec_ref(v_as_3075_);
return v_res_3088_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_mkAssumptionSet_elab_x27(lean_object* v_t_3089_, lean_object* v_a_3090_, lean_object* v_a_3091_, lean_object* v_a_3092_, lean_object* v_a_3093_, lean_object* v_a_3094_, lean_object* v_a_3095_){
_start:
{
lean_object* v___x_3097_; uint8_t v___x_3098_; 
v___x_3097_ = lean_box(0);
v___x_3098_ = 1;
return l_Lean_Elab_Term_elabTerm(v_t_3089_, v___x_3097_, v___x_3098_, v___x_3098_, v_a_3090_, v_a_3091_, v_a_3092_, v_a_3093_, v_a_3094_, v_a_3095_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_mkAssumptionSet_elab_x27___boxed(lean_object* v_t_3101_, lean_object* v_a_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_){
_start:
{
lean_object* v_res_3109_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_mkAssumptionSet_elab_x27(v_t_3101_, v_a_3102_, v_a_3103_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_);
v_res_3109_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3109_, 0, _res.v0);
}
lean_dec(v_a_3107_);
lean_dec_ref(v_a_3106_);
lean_dec(v_a_3105_);
lean_dec_ref(v_a_3104_);
lean_dec(v_a_3103_);
lean_dec_ref(v_a_3102_);
return v_res_3109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_mkAssumptionSet___lam__0(lean_object* v___y_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_){
_start:
{
lean_object* v_ref_3115_; uint8_t v___x_3116_; lean_object* v___x_3117_; uint8_t v_tag_3118_; 
v_ref_3115_ = lean_ctor_get(v___y_3112_, 2);
v___x_3116_ = 0;
v___x_3117_ = l_Lean_SourceInfo_fromRef(v_ref_3115_, v___x_3116_);
v_tag_3118_ = 0;
struct lean_results_1 _res = {v___x_3117_, v_tag_3118_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___lam__0___boxed(lean_object* v___y_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_){
_start:
{
lean_object* v_res_3124_; 
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_mkAssumptionSet___lam__0(v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_);
v_res_3124_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3124_, 0, _res.v0);
}
lean_dec(v___y_3122_);
lean_dec_ref(v___y_3121_);
lean_dec(v___y_3120_);
lean_dec_ref(v___y_3119_);
return v_res_3124_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1_spec__1(lean_object* v_a_3125_, lean_object* v_x_3126_){
_start:
{
if (!lean_is_scalar(v_x_3126_))
{
lean_object* v_head_3128_; lean_object* v_tail_3129_; uint8_t v___x_3130_; 
v_head_3128_ = lean_ctor_get(v_x_3126_, 0);
v_tail_3129_ = lean_ctor_get(v_x_3126_, 1);
v___x_3130_ = lean_expr_eqv(v_a_3125_, v_head_3128_);
if (v___x_3130_ == 0)
{
v_x_3126_ = v_tail_3129_;
goto _start;
}
else
{
return v___x_3130_;
}
}
else
{
uint8_t v___x_3127_; 
v___x_3127_ = 0;
return v___x_3127_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1_spec__1___boxed(lean_object* v_a_3132_, lean_object* v_x_3133_){
_start:
{
uint8_t v_res_3134_; lean_object* v_r_3135_; 
v_res_3134_ = l_List_elem___at___00List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1_spec__1(v_a_3132_, v_x_3133_);
lean_dec(v_x_3133_);
lean_dec_ref(v_a_3132_);
v_r_3135_ = lean_box(v_res_3134_);
return v_r_3135_;
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1_spec__2(lean_object* v_ys_3136_, lean_object* v_a_3137_, lean_object* v_a_3138_){
_start:
{
if (!lean_is_scalar(v_a_3137_))
{
lean_object* v_head_3140_; lean_object* v_tail_3141_; lean_object* v___x_3143_; uint8_t v_isShared_3144_; uint8_t v_isSharedCheck_3151_; 
v_head_3140_ = lean_ctor_get(v_a_3137_, 0);
v_tail_3141_ = lean_ctor_get(v_a_3137_, 1);
v_isSharedCheck_3151_ = !lean_is_exclusive(v_a_3137_);
if (v_isSharedCheck_3151_ == 0)
{
v___x_3143_ = v_a_3137_;
v_isShared_3144_ = v_isSharedCheck_3151_;
goto v_resetjp_3142_;
}
else
{
lean_inc(v_tail_3141_);
lean_inc(v_head_3140_);
lean_dec(v_a_3137_);
v___x_3143_ = lean_box(0);
v_isShared_3144_ = v_isSharedCheck_3151_;
goto v_resetjp_3142_;
}
v_resetjp_3142_:
{
uint8_t v___x_3145_; 
v___x_3145_ = l_List_elem___at___00List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1_spec__1(v_head_3140_, v_ys_3136_);
if (v___x_3145_ == 0)
{
lean_object* v___x_3147_; 
if (v_isShared_3144_ == 0)
{
lean_ctor_set(v___x_3143_, 1, v_a_3138_);
v___x_3147_ = v___x_3143_;
goto v_reusejp_3146_;
}
else
{
lean_object* v_reuseFailAlloc_3149_; 
v_reuseFailAlloc_3149_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3149_, 0, v_head_3140_);
lean_ctor_set(v_reuseFailAlloc_3149_, 1, v_a_3138_);
v___x_3147_ = v_reuseFailAlloc_3149_;
goto v_reusejp_3146_;
}
v_reusejp_3146_:
{
v_a_3137_ = v_tail_3141_;
v_a_3138_ = v___x_3147_;
goto _start;
}
}
else
{
lean_del_object(v___x_3143_);
lean_dec(v_head_3140_);
v_a_3137_ = v_tail_3141_;
goto _start;
}
}
}
else
{
lean_object* v___x_3139_; 
v___x_3139_ = l_List_reverse___redArg(v_a_3138_);
return v___x_3139_;
}
}
}
LEAN_EXPORT lean_object* l_List_filterTR_loop___at___00List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1_spec__2___boxed(lean_object* v_ys_3152_, lean_object* v_a_3153_, lean_object* v_a_3154_){
_start:
{
lean_object* v_res_3155_; 
v_res_3155_ = l_List_filterTR_loop___at___00List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1_spec__2(v_ys_3152_, v_a_3153_, v_a_3154_);
lean_dec(v_ys_3152_);
return v_res_3155_;
}
}
LEAN_EXPORT lean_object* l_List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1(lean_object* v_xs_3156_, lean_object* v_ys_3157_){
_start:
{
lean_object* v___x_3158_; lean_object* v___x_3159_; 
v___x_3158_ = lean_box(0);
v___x_3159_ = l_List_filterTR_loop___at___00List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1_spec__2(v_ys_3157_, v_xs_3156_, v___x_3158_);
return v___x_3159_;
}
}
LEAN_EXPORT lean_object* l_List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1___boxed(lean_object* v_xs_3160_, lean_object* v_ys_3161_){
_start:
{
lean_object* v_res_3162_; 
v_res_3162_ = l_List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1(v_xs_3160_, v_ys_3161_);
lean_dec(v_ys_3161_);
return v_res_3162_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__0(lean_object* v_x_3163_, lean_object* v_x_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_){
_start:
{
if (!lean_is_scalar(v_x_3163_))
{
lean_object* v_head_3174_; lean_object* v_tail_3175_; lean_object* v___x_3177_; uint8_t v_isShared_3178_; uint8_t v_isSharedCheck_3187_; 
v_head_3174_ = lean_ctor_get(v_x_3163_, 0);
v_tail_3175_ = lean_ctor_get(v_x_3163_, 1);
v_isSharedCheck_3187_ = !lean_is_exclusive(v_x_3163_);
if (v_isSharedCheck_3187_ == 0)
{
v___x_3177_ = v_x_3163_;
v_isShared_3178_ = v_isSharedCheck_3187_;
goto v_resetjp_3176_;
}
else
{
lean_inc(v_tail_3175_);
lean_inc(v_head_3174_);
lean_dec(v_x_3163_);
v___x_3177_ = lean_box(0);
v_isShared_3178_ = v_isSharedCheck_3187_;
goto v_resetjp_3176_;
}
v_resetjp_3176_:
{
lean_object* v___y_3179_; uint8_t v___y_3180_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_mkAssumptionSet_elab_x27(v_head_3174_, v___y_3165_, v___y_3166_, v___y_3167_, v___y_3168_, v___y_3169_, v___y_3170_);
v___y_3179_ = _res.v0;
v___y_3180_ = _res.v1;
}
if (v___y_3180_ == 0)
{
lean_object* v___x_3182_; 
if (v_isShared_3178_ == 0)
{
lean_ctor_set(v___x_3177_, 1, v_x_3164_);
lean_ctor_set(v___x_3177_, 0, v___y_3179_);
v___x_3182_ = v___x_3177_;
goto v_reusejp_3181_;
}
else
{
lean_object* v_reuseFailAlloc_3185_; 
v_reuseFailAlloc_3185_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3185_, 0, v___y_3179_);
lean_ctor_set(v_reuseFailAlloc_3185_, 1, v_x_3164_);
v___x_3182_ = v_reuseFailAlloc_3185_;
goto v_reusejp_3181_;
}
v_reusejp_3181_:
{
v_x_3163_ = v_tail_3175_;
v_x_3164_ = v___x_3182_;
goto _start;
}
}
else
{
uint8_t v_tag_3186_; 
lean_del_object(v___x_3177_);
lean_dec(v_tail_3175_);
lean_dec(v_x_3164_);
v_tag_3186_ = 1;
struct lean_results_1 _res = {v___y_3179_, v_tag_3186_};
return _res;
}
}
}
else
{
lean_object* v___x_3172_; uint8_t v_tag_3173_; 
v___x_3172_ = l_List_reverse___redArg(v_x_3164_);
v_tag_3173_ = 0;
struct lean_results_1 _res = {v___x_3172_, v_tag_3173_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__0___boxed(lean_object* v_x_3188_, lean_object* v_x_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_, lean_object* v___y_3192_, lean_object* v___y_3193_, lean_object* v___y_3194_, lean_object* v___y_3195_, lean_object* v___y_3196_){
_start:
{
lean_object* v_res_3197_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__0(v_x_3188_, v_x_3189_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_, v___y_3194_, v___y_3195_);
v_res_3197_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3197_, 0, _res.v0);
}
lean_dec(v___y_3195_);
lean_dec_ref(v___y_3194_);
lean_dec(v___y_3193_);
lean_dec_ref(v___y_3192_);
lean_dec(v___y_3191_);
lean_dec_ref(v___y_3190_);
return v_res_3197_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_mkAssumptionSet___lam__1(lean_object* v_remove_3198_, uint8_t v_noDefaults_3199_, uint8_t v_star_3200_, lean_object* v_cfg_3201_, lean_object* v___y_3202_, lean_object* v___y_3203_, lean_object* v___y_3204_, lean_object* v___y_3205_, lean_object* v___y_3206_, lean_object* v___y_3207_){
_start:
{
if (v_noDefaults_3199_ == 0)
{
goto v___jp_3209_;
}
else
{
if (v_star_3200_ == 0)
{
lean_object* v___x_3222_; uint8_t v_tag_3223_; 
lean_dec(v_remove_3198_);
v___x_3222_ = lean_box(0);
v_tag_3223_ = 0;
struct lean_results_1 _res = {v___x_3222_, v_tag_3223_};
return _res;
}
else
{
goto v___jp_3209_;
}
}
v___jp_3209_:
{
lean_object* v___y_3210_; uint8_t v___y_3211_; 
{
struct lean_results_1 _res = l_Lean_getLocalHyps___at___00Lean_MVarId_applyRules_spec__0(v___y_3202_, v___y_3203_, v___y_3204_, v___y_3205_, v___y_3206_, v___y_3207_);
v___y_3210_ = _res.v0;
v___y_3211_ = _res.v1;
}
if (v___y_3211_ == 0)
{
lean_object* v___x_3212_; lean_object* v___y_3213_; uint8_t v___y_3214_; 
v___x_3212_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__0(v_remove_3198_, v___x_3212_, v___y_3202_, v___y_3203_, v___y_3204_, v___y_3205_, v___y_3206_, v___y_3207_);
v___y_3213_ = _res.v0;
v___y_3214_ = _res.v1;
}
if (v___y_3214_ == 0)
{
lean_object* v_toApplyRulesConfig_3215_; uint8_t v_symm_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; 
v_toApplyRulesConfig_3215_ = lean_ctor_get(v_cfg_3201_, 0);
v_symm_3216_ = lean_ctor_get_uint8(v_toApplyRulesConfig_3215_, sizeof(void*)*2 + 1);
v___x_3217_ = lean_array_to_list(v___y_3210_);
v___x_3218_ = l_List_removeAll___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__1(v___x_3217_, v___y_3213_);
lean_dec(v___y_3213_);
return l_Lean_Meta_SolveByElim_saturateSymm(v_symm_3216_, v___x_3218_, v___y_3204_, v___y_3205_, v___y_3206_, v___y_3207_);
}
else
{
lean_dec(v___y_3210_);
struct lean_results_1 _res = {v___y_3213_, v___y_3214_};
return _res;
}
}
else
{
uint8_t v_tag_3221_; 
lean_dec(v_remove_3198_);
v_tag_3221_ = 1;
struct lean_results_1 _res = {v___y_3210_, v_tag_3221_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___lam__1___boxed(lean_object* v_remove_3224_, lean_object* v_noDefaults_3225_, lean_object* v_star_3226_, lean_object* v_cfg_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_){
_start:
{
uint8_t v_noDefaults_boxed_3235_; uint8_t v_star_boxed_3236_; lean_object* v_res_3237_; 
v_noDefaults_boxed_3235_ = lean_unbox(v_noDefaults_3225_);
v_star_boxed_3236_ = lean_unbox(v_star_3226_);
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_mkAssumptionSet___lam__1(v_remove_3224_, v_noDefaults_boxed_3235_, v_star_boxed_3236_, v_cfg_3227_, v___y_3228_, v___y_3229_, v___y_3230_, v___y_3231_, v___y_3232_, v___y_3233_);
v_res_3237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3237_, 0, _res.v0);
}
lean_dec(v___y_3233_);
lean_dec_ref(v___y_3232_);
lean_dec(v___y_3231_);
lean_dec_ref(v___y_3230_);
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3228_);
lean_dec_ref(v_cfg_3227_);
return v_res_3237_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__3___redArg(size_t v_sz_3238_, size_t v_i_3239_, lean_object* v_bs_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_){
_start:
{
uint8_t v___x_3244_; 
v___x_3244_ = lean_usize_dec_lt(v_i_3239_, v_sz_3238_);
if (v___x_3244_ == 0)
{
uint8_t v_tag_3245_; 
v_tag_3245_ = 0;
struct lean_results_1 _res = {v_bs_3240_, v_tag_3245_};
return _res;
}
else
{
lean_object* v_v_3246_; lean_object* v___x_3247_; lean_object* v_bs_x27_3248_; lean_object* v___x_3249_; lean_object* v___y_3250_; uint8_t v___y_3251_; 
v_v_3246_ = lean_array_uget(v_bs_3240_, v_i_3239_);
v___x_3247_ = lean_unsigned_to_nat(0u);
v_bs_x27_3248_ = lean_array_uset(v_bs_3240_, v_i_3239_, v___x_3247_);
v___x_3249_ = l_Lean_Syntax_getId(v_v_3246_);
lean_dec(v_v_3246_);
{
struct lean_results_1 _res = l_Lean_labelled(v___x_3249_, v___y_3241_, v___y_3242_);
v___y_3250_ = _res.v0;
v___y_3251_ = _res.v1;
}
if (v___y_3251_ == 0)
{
size_t v___x_3252_; size_t v___x_3253_; lean_object* v___x_3254_; 
v___x_3252_ = ((size_t)1ULL);
v___x_3253_ = lean_usize_add(v_i_3239_, v___x_3252_);
v___x_3254_ = lean_array_uset(v_bs_x27_3248_, v_i_3239_, v___y_3250_);
v_i_3239_ = v___x_3253_;
v_bs_3240_ = v___x_3254_;
goto _start;
}
else
{
uint8_t v_tag_3257_; 
lean_dec_ref(v_bs_x27_3248_);
v_tag_3257_ = 1;
struct lean_results_1 _res = {v___y_3250_, v_tag_3257_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__3___redArg___boxed(lean_object* v_sz_3258_, lean_object* v_i_3259_, lean_object* v_bs_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_){
_start:
{
size_t v_sz_boxed_3264_; size_t v_i_boxed_3265_; lean_object* v_res_3266_; 
v_sz_boxed_3264_ = lean_unbox_usize(v_sz_3258_);
lean_dec(v_sz_3258_);
v_i_boxed_3265_ = lean_unbox_usize(v_i_3259_);
lean_dec(v_i_3259_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__3___redArg(v_sz_boxed_3264_, v_i_boxed_3265_, v_bs_3260_, v___y_3261_, v___y_3262_);
v_res_3266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3266_, 0, _res.v0);
}
lean_dec(v___y_3262_);
lean_dec_ref(v___y_3261_);
return v_res_3266_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__5(lean_object* v_as_3267_, size_t v_i_3268_, size_t v_stop_3269_, lean_object* v_b_3270_){
_start:
{
uint8_t v___x_3271_; 
v___x_3271_ = lean_usize_dec_eq(v_i_3268_, v_stop_3269_);
if (v___x_3271_ == 0)
{
lean_object* v___x_3272_; lean_object* v___x_3273_; size_t v___x_3274_; size_t v___x_3275_; 
v___x_3272_ = lean_array_uget_borrowed(v_as_3267_, v_i_3268_);
v___x_3273_ = l_Array_append___redArg(v_b_3270_, v___x_3272_);
v___x_3274_ = ((size_t)1ULL);
v___x_3275_ = lean_usize_add(v_i_3268_, v___x_3274_);
v_i_3268_ = v___x_3275_;
v_b_3270_ = v___x_3273_;
goto _start;
}
else
{
return v_b_3270_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__5___boxed(lean_object* v_as_3277_, lean_object* v_i_3278_, lean_object* v_stop_3279_, lean_object* v_b_3280_){
_start:
{
size_t v_i_boxed_3281_; size_t v_stop_boxed_3282_; lean_object* v_res_3283_; 
v_i_boxed_3281_ = lean_unbox_usize(v_i_3278_);
lean_dec(v_i_3278_);
v_stop_boxed_3282_ = lean_unbox_usize(v_stop_3279_);
lean_dec(v_stop_3279_);
v_res_3283_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__5(v_as_3277_, v_i_boxed_3281_, v_stop_boxed_3282_, v_b_3280_);
lean_dec_ref(v_as_3277_);
return v_res_3283_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapTR_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__4___lam__0(lean_object* v_head_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_, lean_object* v___y_3289_, lean_object* v___y_3290_){
_start:
{
return l_Lean_Meta_mkConstWithFreshMVarLevels(v_head_3284_, v___y_3287_, v___y_3288_, v___y_3289_, v___y_3290_);
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__4___lam__0___boxed(lean_object* v_head_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_){
_start:
{
lean_object* v_res_3302_; 
{
struct lean_results_1 _res = l_List_mapTR_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__4___lam__0(v_head_3294_, v___y_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_);
v_res_3302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3302_, 0, _res.v0);
}
lean_dec(v___y_3300_);
lean_dec_ref(v___y_3299_);
lean_dec(v___y_3298_);
lean_dec_ref(v___y_3297_);
lean_dec(v___y_3296_);
lean_dec_ref(v___y_3295_);
return v_res_3302_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__4(lean_object* v_a_3303_, lean_object* v_a_3304_){
_start:
{
if (!lean_is_scalar(v_a_3303_))
{
lean_object* v_head_3306_; lean_object* v_tail_3307_; lean_object* v___x_3309_; uint8_t v_isShared_3310_; uint8_t v_isSharedCheck_3316_; 
v_head_3306_ = lean_ctor_get(v_a_3303_, 0);
v_tail_3307_ = lean_ctor_get(v_a_3303_, 1);
v_isSharedCheck_3316_ = !lean_is_exclusive(v_a_3303_);
if (v_isSharedCheck_3316_ == 0)
{
v___x_3309_ = v_a_3303_;
v_isShared_3310_ = v_isSharedCheck_3316_;
goto v_resetjp_3308_;
}
else
{
lean_inc(v_tail_3307_);
lean_inc(v_head_3306_);
lean_dec(v_a_3303_);
v___x_3309_ = lean_box(0);
v_isShared_3310_ = v_isSharedCheck_3316_;
goto v_resetjp_3308_;
}
v_resetjp_3308_:
{
lean_object* v___f_3311_; lean_object* v___x_3313_; 
v___f_3311_ = lean_alloc_closure((void*)(l_List_mapTR_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__4___lam__0___boxed), 8, 1);
lean_closure_set(v___f_3311_, 0, v_head_3306_);
if (v_isShared_3310_ == 0)
{
lean_ctor_set(v___x_3309_, 1, v_a_3304_);
lean_ctor_set(v___x_3309_, 0, v___f_3311_);
v___x_3313_ = v___x_3309_;
goto v_reusejp_3312_;
}
else
{
lean_object* v_reuseFailAlloc_3315_; 
v_reuseFailAlloc_3315_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3315_, 0, v___f_3311_);
lean_ctor_set(v_reuseFailAlloc_3315_, 1, v_a_3304_);
v___x_3313_ = v_reuseFailAlloc_3315_;
goto v_reusejp_3312_;
}
v_reusejp_3312_:
{
v_a_3303_ = v_tail_3307_;
v_a_3304_ = v___x_3313_;
goto _start;
}
}
}
else
{
lean_object* v___x_3305_; 
v___x_3305_ = l_List_reverse___redArg(v_a_3304_);
return v___x_3305_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__2(lean_object* v_a_3317_, lean_object* v_a_3318_){
_start:
{
if (!lean_is_scalar(v_a_3317_))
{
lean_object* v_head_3320_; lean_object* v_tail_3321_; lean_object* v___x_3323_; uint8_t v_isShared_3324_; uint8_t v_isSharedCheck_3330_; 
v_head_3320_ = lean_ctor_get(v_a_3317_, 0);
v_tail_3321_ = lean_ctor_get(v_a_3317_, 1);
v_isSharedCheck_3330_ = !lean_is_exclusive(v_a_3317_);
if (v_isSharedCheck_3330_ == 0)
{
v___x_3323_ = v_a_3317_;
v_isShared_3324_ = v_isSharedCheck_3330_;
goto v_resetjp_3322_;
}
else
{
lean_inc(v_tail_3321_);
lean_inc(v_head_3320_);
lean_dec(v_a_3317_);
v___x_3323_ = lean_box(0);
v_isShared_3324_ = v_isSharedCheck_3330_;
goto v_resetjp_3322_;
}
v_resetjp_3322_:
{
lean_object* v___x_3325_; lean_object* v___x_3327_; 
v___x_3325_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_mkAssumptionSet_elab_x27___boxed), 8, 1);
lean_closure_set(v___x_3325_, 0, v_head_3320_);
if (v_isShared_3324_ == 0)
{
lean_ctor_set(v___x_3323_, 1, v_a_3318_);
lean_ctor_set(v___x_3323_, 0, v___x_3325_);
v___x_3327_ = v___x_3323_;
goto v_reusejp_3326_;
}
else
{
lean_object* v_reuseFailAlloc_3329_; 
v_reuseFailAlloc_3329_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3329_, 0, v___x_3325_);
lean_ctor_set(v_reuseFailAlloc_3329_, 1, v_a_3318_);
v___x_3327_ = v_reuseFailAlloc_3329_;
goto v_reusejp_3326_;
}
v_reusejp_3326_:
{
v_a_3317_ = v_tail_3321_;
v_a_3318_ = v___x_3327_;
goto _start;
}
}
}
else
{
lean_object* v___x_3319_; 
v___x_3319_ = l_List_reverse___redArg(v_a_3318_);
return v___x_3319_;
}
}
}
static lean_object* _init_l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__1(void){
_start:
{
lean_object* v___x_3332_; lean_object* v___x_3333_; 
v___x_3332_ = ((lean_object*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__0));
v___x_3333_ = l_Lean_stringToMessageData(v___x_3332_);
return v___x_3333_;
}
}
static lean_object* _init_l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__3(void){
_start:
{
lean_object* v___x_3335_; lean_object* v___x_3336_; 
v___x_3335_ = ((lean_object*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__2));
v___x_3336_ = l_String_toRawSubstring_x27(v___x_3335_);
return v___x_3336_;
}
}
static lean_object* _init_l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__8(void){
_start:
{
lean_object* v___x_3346_; lean_object* v___x_3347_; 
v___x_3346_ = ((lean_object*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__7));
v___x_3347_ = l_String_toRawSubstring_x27(v___x_3346_);
return v___x_3347_;
}
}
static lean_object* _init_l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__13(void){
_start:
{
lean_object* v___x_3357_; lean_object* v___x_3358_; 
v___x_3357_ = ((lean_object*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__12));
v___x_3358_ = l_String_toRawSubstring_x27(v___x_3357_);
return v___x_3358_;
}
}
static lean_object* _init_l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__18(void){
_start:
{
lean_object* v___x_3368_; lean_object* v___x_3369_; 
v___x_3368_ = ((lean_object*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__17));
v___x_3369_ = l_String_toRawSubstring_x27(v___x_3368_);
return v___x_3369_;
}
}
static lean_object* _init_l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__24(void){
_start:
{
lean_object* v___x_3381_; lean_object* v___x_3382_; 
v___x_3381_ = ((lean_object*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__23));
v___x_3382_ = l_Lean_stringToMessageData(v___x_3381_);
return v___x_3382_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_SolveByElim_mkAssumptionSet(uint8_t v_noDefaults_3383_, uint8_t v_star_3384_, lean_object* v_add_3385_, lean_object* v_remove_3386_, lean_object* v_use_3387_, lean_object* v_a_3388_, lean_object* v_a_3389_, lean_object* v_a_3390_, lean_object* v_a_3391_){
_start:
{
lean_object* v___y_3394_; lean_object* v___y_3395_; lean_object* v___y_3399_; lean_object* v___y_3400_; lean_object* v___y_3401_; lean_object* v___y_3402_; lean_object* v___y_3403_; lean_object* v___y_3404_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___f_3412_; lean_object* v___y_3414_; lean_object* v___y_3415_; lean_object* v___y_3416_; lean_object* v___y_3417_; lean_object* v___y_3418_; lean_object* v___y_3419_; lean_object* v___y_3420_; lean_object* v___y_3429_; lean_object* v___y_3430_; lean_object* v___y_3431_; lean_object* v___y_3432_; 
v___x_3410_ = lean_box(v_noDefaults_3383_);
v___x_3411_ = lean_box(v_star_3384_);
lean_inc(v_remove_3386_);
v___f_3412_ = lean_alloc_closure((void*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___lam__1___boxed), 11, 3);
lean_closure_set(v___f_3412_, 0, v_remove_3386_);
lean_closure_set(v___f_3412_, 1, v___x_3410_);
lean_closure_set(v___f_3412_, 2, v___x_3411_);
if (v_star_3384_ == 0)
{
v___y_3429_ = v_a_3388_;
v___y_3430_ = v_a_3389_;
v___y_3431_ = v_a_3390_;
v___y_3432_ = v_a_3391_;
goto v___jp_3428_;
}
else
{
if (v_noDefaults_3383_ == 0)
{
lean_object* v___x_3482_; lean_object* v___y_3483_; uint8_t v___y_3484_; uint8_t v_tag_3485_; 
lean_dec_ref(v___f_3412_);
lean_dec_ref(v_use_3387_);
lean_dec(v_remove_3386_);
lean_dec(v_add_3385_);
v___x_3482_ = lean_obj_once(&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__24, &l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__24_once, _init_l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__24);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__3___redArg(v___x_3482_, v_a_3388_, v_a_3389_, v_a_3390_, v_a_3391_);
v___y_3483_ = _res.v0;
v___y_3484_ = _res.v1;
}
v_tag_3485_ = 1;
struct lean_results_1 _res = {v___y_3483_, v_tag_3485_};
return _res;
}
else
{
v___y_3429_ = v_a_3388_;
v___y_3430_ = v_a_3389_;
v___y_3431_ = v_a_3390_;
v___y_3432_ = v_a_3391_;
goto v___jp_3428_;
}
}
v___jp_3393_:
{
lean_object* v___x_3396_; uint8_t v_tag_3397_; 
v___x_3396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3396_, 0, v___y_3395_);
lean_ctor_set(v___x_3396_, 1, v___y_3394_);
v_tag_3397_ = 0;
struct lean_results_1 _res = {v___x_3396_, v_tag_3397_};
return _res;
}
v___jp_3398_:
{
uint8_t v___x_3405_; 
v___x_3405_ = l_List_isEmpty___redArg(v_remove_3386_);
lean_dec(v_remove_3386_);
if (v___x_3405_ == 0)
{
if (v_noDefaults_3383_ == 0)
{
v___y_3394_ = v___y_3403_;
v___y_3395_ = v___y_3404_;
goto v___jp_3393_;
}
else
{
if (v_star_3384_ == 0)
{
lean_object* v___x_3406_; lean_object* v___y_3407_; uint8_t v___y_3408_; uint8_t v_tag_3409_; 
lean_dec(v___y_3404_);
lean_dec_ref(v___y_3403_);
v___x_3406_ = lean_obj_once(&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__1, &l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__1_once, _init_l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_SolveByElim_SolveByElimConfig_testPartialSolutions_spec__3___redArg(v___x_3406_, v___y_3402_, v___y_3401_, v___y_3400_, v___y_3399_);
v___y_3407_ = _res.v0;
v___y_3408_ = _res.v1;
}
v_tag_3409_ = 1;
struct lean_results_1 _res = {v___y_3407_, v_tag_3409_};
return _res;
}
else
{
v___y_3394_ = v___y_3403_;
v___y_3395_ = v___y_3404_;
goto v___jp_3393_;
}
}
}
else
{
v___y_3394_ = v___y_3403_;
v___y_3395_ = v___y_3404_;
goto v___jp_3393_;
}
}
v___jp_3413_:
{
lean_object* v___x_3421_; lean_object* v___x_3422_; 
v___x_3421_ = lean_array_to_list(v___y_3420_);
lean_inc(v___y_3415_);
v___x_3422_ = l_List_mapTR_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__4(v___x_3421_, v___y_3415_);
if (v_noDefaults_3383_ == 0)
{
lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; 
v___x_3423_ = l_List_mapTR_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__2(v_add_3385_, v___y_3415_);
v___x_3424_ = l_List_appendTR___redArg(v___x_3423_, v___x_3422_);
v___x_3425_ = l_List_appendTR___redArg(v___x_3424_, v___y_3419_);
v___y_3399_ = v___y_3414_;
v___y_3400_ = v___y_3416_;
v___y_3401_ = v___y_3417_;
v___y_3402_ = v___y_3418_;
v___y_3403_ = v___f_3412_;
v___y_3404_ = v___x_3425_;
goto v___jp_3398_;
}
else
{
lean_object* v___x_3426_; lean_object* v___x_3427_; 
lean_dec(v___y_3419_);
v___x_3426_ = l_List_mapTR_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__2(v_add_3385_, v___y_3415_);
v___x_3427_ = l_List_appendTR___redArg(v___x_3426_, v___x_3422_);
v___y_3399_ = v___y_3414_;
v___y_3400_ = v___y_3416_;
v___y_3401_ = v___y_3417_;
v___y_3402_ = v___y_3418_;
v___y_3403_ = v___f_3412_;
v___y_3404_ = v___x_3427_;
goto v___jp_3398_;
}
}
v___jp_3428_:
{
lean_object* v_toCold_3433_; lean_object* v_ref_3434_; lean_object* v_quotContext_3435_; lean_object* v_currMacroScope_3436_; uint8_t v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___x_3442_; lean_object* v___x_3443_; lean_object* v___x_3444_; lean_object* v___y_3445_; uint8_t v___y_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; lean_object* v___y_3452_; uint8_t v___y_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; lean_object* v___x_3457_; lean_object* v___x_3458_; lean_object* v___y_3459_; uint8_t v___y_3460_; lean_object* v___x_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; lean_object* v___x_3464_; lean_object* v___x_3465_; lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; size_t v_sz_3471_; size_t v___x_3472_; lean_object* v___y_3473_; uint8_t v___y_3474_; 
v_toCold_3433_ = lean_ctor_get(v___y_3431_, 0);
v_ref_3434_ = lean_ctor_get(v___y_3431_, 2);
v_quotContext_3435_ = lean_ctor_get(v_toCold_3433_, 8);
v_currMacroScope_3436_ = lean_ctor_get(v_toCold_3433_, 9);
v___x_3437_ = 0;
v___x_3438_ = l_Lean_SourceInfo_fromRef(v_ref_3434_, v___x_3437_);
v___x_3439_ = lean_obj_once(&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__3, &l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__3_once, _init_l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__3);
v___x_3440_ = ((lean_object*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__4));
lean_inc_n(v_currMacroScope_3436_, 4);
lean_inc_n(v_quotContext_3435_, 4);
v___x_3441_ = l_Lean_addMacroScope(v_quotContext_3435_, v___x_3440_, v_currMacroScope_3436_);
v___x_3442_ = lean_box(0);
v___x_3443_ = ((lean_object*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__6));
v___x_3444_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3444_, 0, v___x_3438_);
lean_ctor_set(v___x_3444_, 1, v___x_3439_);
lean_ctor_set(v___x_3444_, 2, v___x_3441_);
lean_ctor_set(v___x_3444_, 3, v___x_3443_);
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_mkAssumptionSet___lam__0(v___y_3429_, v___y_3430_, v___y_3431_, v___y_3432_);
v___y_3445_ = _res.v0;
v___y_3446_ = _res.v1;
}
v___x_3447_ = lean_obj_once(&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__8, &l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__8_once, _init_l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__8);
v___x_3448_ = ((lean_object*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__9));
v___x_3449_ = l_Lean_addMacroScope(v_quotContext_3435_, v___x_3448_, v_currMacroScope_3436_);
v___x_3450_ = ((lean_object*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__11));
v___x_3451_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3451_, 0, v___y_3445_);
lean_ctor_set(v___x_3451_, 1, v___x_3447_);
lean_ctor_set(v___x_3451_, 2, v___x_3449_);
lean_ctor_set(v___x_3451_, 3, v___x_3450_);
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_mkAssumptionSet___lam__0(v___y_3429_, v___y_3430_, v___y_3431_, v___y_3432_);
v___y_3452_ = _res.v0;
v___y_3453_ = _res.v1;
}
v___x_3454_ = lean_obj_once(&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__13, &l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__13_once, _init_l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__13);
v___x_3455_ = ((lean_object*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__14));
v___x_3456_ = l_Lean_addMacroScope(v_quotContext_3435_, v___x_3455_, v_currMacroScope_3436_);
v___x_3457_ = ((lean_object*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__16));
v___x_3458_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3458_, 0, v___y_3452_);
lean_ctor_set(v___x_3458_, 1, v___x_3454_);
lean_ctor_set(v___x_3458_, 2, v___x_3456_);
lean_ctor_set(v___x_3458_, 3, v___x_3457_);
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_mkAssumptionSet___lam__0(v___y_3429_, v___y_3430_, v___y_3431_, v___y_3432_);
v___y_3459_ = _res.v0;
v___y_3460_ = _res.v1;
}
v___x_3461_ = lean_obj_once(&l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__18, &l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__18_once, _init_l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__18);
v___x_3462_ = ((lean_object*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__19));
v___x_3463_ = l_Lean_addMacroScope(v_quotContext_3435_, v___x_3462_, v_currMacroScope_3436_);
v___x_3464_ = ((lean_object*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__21));
v___x_3465_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_3465_, 0, v___y_3459_);
lean_ctor_set(v___x_3465_, 1, v___x_3461_);
lean_ctor_set(v___x_3465_, 2, v___x_3463_);
lean_ctor_set(v___x_3465_, 3, v___x_3464_);
v___x_3466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3466_, 0, v___x_3465_);
lean_ctor_set(v___x_3466_, 1, v___x_3442_);
v___x_3467_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3467_, 0, v___x_3458_);
lean_ctor_set(v___x_3467_, 1, v___x_3466_);
v___x_3468_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3468_, 0, v___x_3451_);
lean_ctor_set(v___x_3468_, 1, v___x_3467_);
v___x_3469_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3469_, 0, v___x_3444_);
lean_ctor_set(v___x_3469_, 1, v___x_3468_);
v___x_3470_ = l_List_mapTR_loop___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__2(v___x_3469_, v___x_3442_);
v_sz_3471_ = lean_array_size(v_use_3387_);
v___x_3472_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__3___redArg(v_sz_3471_, v___x_3472_, v_use_3387_, v___y_3431_, v___y_3432_);
v___y_3473_ = _res.v0;
v___y_3474_ = _res.v1;
}
if (v___y_3474_ == 0)
{
lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; uint8_t v___x_3478_; 
v___x_3475_ = lean_unsigned_to_nat(0u);
v___x_3476_ = ((lean_object*)(l_Lean_Meta_SolveByElim_mkAssumptionSet___closed__22));
v___x_3477_ = lean_array_get_size(v___y_3473_);
v___x_3478_ = lean_nat_dec_lt(v___x_3475_, v___x_3477_);
if (v___x_3478_ == 0)
{
lean_dec(v___y_3473_);
v___y_3414_ = v___y_3432_;
v___y_3415_ = v___x_3442_;
v___y_3416_ = v___y_3431_;
v___y_3417_ = v___y_3430_;
v___y_3418_ = v___y_3429_;
v___y_3419_ = v___x_3470_;
v___y_3420_ = v___x_3476_;
goto v___jp_3413_;
}
else
{
size_t v___x_3479_; lean_object* v___x_3480_; 
v___x_3479_ = lean_usize_of_nat(v___x_3477_);
v___x_3480_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__5(v___y_3473_, v___x_3472_, v___x_3479_, v___x_3476_);
lean_dec(v___y_3473_);
v___y_3414_ = v___y_3432_;
v___y_3415_ = v___x_3442_;
v___y_3416_ = v___y_3431_;
v___y_3417_ = v___y_3430_;
v___y_3418_ = v___y_3429_;
v___y_3419_ = v___x_3470_;
v___y_3420_ = v___x_3480_;
goto v___jp_3413_;
}
}
else
{
uint8_t v_tag_3481_; 
lean_dec(v___x_3470_);
lean_dec_ref(v___f_3412_);
lean_dec(v_remove_3386_);
lean_dec(v_add_3385_);
v_tag_3481_ = 1;
struct lean_results_1 _res = {v___y_3473_, v_tag_3481_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_SolveByElim_mkAssumptionSet___boxed(lean_object* v_noDefaults_3486_, lean_object* v_star_3487_, lean_object* v_add_3488_, lean_object* v_remove_3489_, lean_object* v_use_3490_, lean_object* v_a_3491_, lean_object* v_a_3492_, lean_object* v_a_3493_, lean_object* v_a_3494_, lean_object* v_a_3495_){
_start:
{
uint8_t v_noDefaults_boxed_3496_; uint8_t v_star_boxed_3497_; lean_object* v_res_3498_; 
v_noDefaults_boxed_3496_ = lean_unbox(v_noDefaults_3486_);
v_star_boxed_3497_ = lean_unbox(v_star_3487_);
{
struct lean_results_1 _res = l_Lean_Meta_SolveByElim_mkAssumptionSet(v_noDefaults_boxed_3496_, v_star_boxed_3497_, v_add_3488_, v_remove_3489_, v_use_3490_, v_a_3491_, v_a_3492_, v_a_3493_, v_a_3494_);
v_res_3498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3498_, 0, _res.v0);
}
lean_dec(v_a_3494_);
lean_dec_ref(v_a_3493_);
lean_dec(v_a_3492_);
lean_dec_ref(v_a_3491_);
return v_res_3498_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__3(size_t v_sz_3499_, size_t v_i_3500_, lean_object* v_bs_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__3___redArg(v_sz_3499_, v_i_3500_, v_bs_3501_, v___y_3504_, v___y_3505_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__3___boxed(lean_object* v_sz_3509_, lean_object* v_i_3510_, lean_object* v_bs_3511_, lean_object* v___y_3512_, lean_object* v___y_3513_, lean_object* v___y_3514_, lean_object* v___y_3515_, lean_object* v___y_3516_){
_start:
{
size_t v_sz_boxed_3517_; size_t v_i_boxed_3518_; lean_object* v_res_3519_; 
v_sz_boxed_3517_ = lean_unbox_usize(v_sz_3509_);
lean_dec(v_sz_3509_);
v_i_boxed_3518_ = lean_unbox_usize(v_i_3510_);
lean_dec(v_i_3510_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Meta_SolveByElim_mkAssumptionSet_spec__3(v_sz_boxed_3517_, v_i_boxed_3518_, v_bs_3511_, v___y_3512_, v___y_3513_, v___y_3514_, v___y_3515_);
v_res_3519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3519_, 0, _res.v0);
}
lean_dec(v___y_3515_);
lean_dec_ref(v___y_3514_);
lean_dec(v___y_3513_);
lean_dec_ref(v___y_3512_);
return v_res_3519_;
}
}
lean_object* runtime_initialize_Init_Data_Sum(uint8_t builtin);
lean_object* runtime_initialize_Lean_LabelAttribute(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Backtrack(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Constructor(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Repeat(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Symm(uint8_t builtin);
lean_object* runtime_initialize_Lean_Elab_Term(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_SolveByElim(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Sum(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_LabelAttribute(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Backtrack(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Constructor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Repeat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Symm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_SolveByElim_0__Lean_Meta_SolveByElim_initFn_00___x40_Lean_Meta_Tactic_SolveByElim_1979843508____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_SolveByElim(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Sum(uint8_t builtin);
lean_object* initialize_Lean_LabelAttribute(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Backtrack(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Constructor(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Repeat(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Symm(uint8_t builtin);
lean_object* initialize_Lean_Elab_Term(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_SolveByElim(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Sum(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_LabelAttribute(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Backtrack(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Constructor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Repeat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Symm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Elab_Term(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_SolveByElim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_SolveByElim(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_SolveByElim(builtin);
}
#ifdef __cplusplus
}
#endif
