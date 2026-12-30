// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.PropagateInj
// Imports: public import Lean.Meta.Tactic.Grind.Types import Init.Grind.Propagator import Init.Grind.Injective import Lean.Meta.Tactic.Grind.PropagatorAttr import Lean.Meta.Tactic.Grind.Simp import Lean.Meta.Sym.AlphaShareBuilder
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
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_HeadIndex_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
uint8_t l_Lean_instBEqHeadIndex_beq(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
uint64_t lean_usize_to_uint64(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Expr_toHeadIndex(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_preprocessLight___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqTrueProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_constLevels_x21(lean_object*);
lean_object* l_Lean_Meta_mkOfEqTrueCore(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_eta(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__6___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2___redArg(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Lean.Meta.Tactic.Grind.PropagateInj"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 74, .m_capacity = 74, .m_length = 73, .m_data = "_private.Lean.Meta.Tactic.Grind.PropagateInj.0.Lean.Meta.Grind.getInvFor\?"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Nonempty"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "intro"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(142, 191, 110, 220, 210, 100, 152, 183)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(113, 209, 180, 93, 84, 117, 67, 110)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "leftInv"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__10_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__9_value),LEAN_SCALAR_PTR_LITERAL(125, 193, 128, 144, 122, 197, 27, 63)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "leftInv_eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__12_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__12_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__11_value),LEAN_SCALAR_PTR_LITERAL(247, 98, 181, 128, 57, 3, 90, 161)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__12_value;
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__13_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__6(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Grind_mkInjEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Grind_mkInjEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Grind_mkInjEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Grind_mkInjEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_mkInjEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Meta_Grind_mkInjEq___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_mkInjEq___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_mkInjEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "inj"};
static const lean_object* l_Lean_Meta_Grind_mkInjEq___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_mkInjEq___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_mkInjEq___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "assert"};
static const lean_object* l_Lean_Meta_Grind_mkInjEq___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_mkInjEq___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_mkInjEq___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_mkInjEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkInjEq___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkInjEq___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_mkInjEq___closed__1_value),LEAN_SCALAR_PTR_LITERAL(178, 139, 26, 158, 27, 86, 65, 26)}};
static const lean_ctor_object l_Lean_Meta_Grind_mkInjEq___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_mkInjEq___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_mkInjEq___closed__2_value),LEAN_SCALAR_PTR_LITERAL(212, 213, 49, 65, 20, 205, 188, 235)}};
static const lean_object* l_Lean_Meta_Grind_mkInjEq___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_mkInjEq___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_mkInjEq___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Grind_mkInjEq___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_mkInjEq___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_mkInjEq___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_mkInjEq___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Grind_mkInjEq___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_mkInjEq___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_mkInjEq___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mkInjEq___closed__6;
static const lean_string_object l_Lean_Meta_Grind_mkInjEq___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_Meta_Grind_mkInjEq___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_mkInjEq___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Grind_mkInjEq___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_mkInjEq___closed__8;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkInjEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkInjEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Function"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Injective"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___closed__0_value),LEAN_SCALAR_PTR_LITERAL(225, 8, 186, 189, 152, 89, 197, 12)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___closed__1_value),LEAN_SCALAR_PTR_LITERAL(52, 162, 25, 76, 92, 227, 14, 201)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___closed__2_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___regBuiltin___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateInj_3930705876____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___regBuiltin___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateInj_3930705876____hygCtx___hyg_9____boxed(lean_object*);
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__0___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
return v___x_1_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__0(lean_object* v_msg_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_){
_start:
{
lean_object* v___x_14_; lean_object* v___x_8997__overap_15_; lean_object* v___x_16_; 
v___x_14_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__0___closed__0);
v___x_8997__overap_15_ = lean_panic_fn_borrowed(v___x_14_, v_msg_2_);
lean_inc(v___y_12_);
lean_inc_ref(v___y_11_);
lean_inc(v___y_10_);
lean_inc_ref(v___y_9_);
lean_inc(v___y_8_);
lean_inc_ref(v___y_7_);
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
lean_inc(v___y_4_);
lean_inc(v___y_3_);
v___x_16_ = lean_apply_11(v___x_8997__overap_15_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, v___y_12_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_16_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_16_);
lean_dec_ref(v___x_16_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__0___boxed(lean_object* v_msg_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
lean_object* v_res_29_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__0(v_msg_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_);
v_res_29_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_29_, 0, _res.v0);
}
lean_dec(v___y_27_);
lean_dec_ref(v___y_26_);
lean_dec(v___y_25_);
lean_dec_ref(v___y_24_);
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
lean_dec(v___y_21_);
lean_dec_ref(v___y_20_);
lean_dec(v___y_19_);
lean_dec(v___y_18_);
return v_res_29_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1_spec__2___redArg(lean_object* v_keys_30_, lean_object* v_vals_31_, lean_object* v_k_32_, lean_object* v_miss_33_, size_t v_i_34_){
_start:
{
size_t v___x_35_; uint8_t v___x_36_; 
v___x_35_ = lean_array_size(v_keys_30_);
v___x_36_ = lean_usize_dec_lt(v_i_34_, v___x_35_);
if (v___x_36_ == 0)
{
lean_inc(v_miss_33_);
return v_miss_33_;
}
else
{
lean_object* v_key_37_; size_t v___x_38_; size_t v___x_39_; uint8_t v___x_40_; 
v_key_37_ = lean_array_uget_borrowed(v_keys_30_, v_i_34_);
v___x_38_ = lean_ptr_addr(v_k_32_);
v___x_39_ = lean_ptr_addr(v_key_37_);
v___x_40_ = lean_usize_dec_eq(v___x_38_, v___x_39_);
if (v___x_40_ == 0)
{
size_t v___x_41_; size_t v___x_42_; 
v___x_41_ = ((size_t)1ULL);
v___x_42_ = lean_usize_add(v_i_34_, v___x_41_);
v_i_34_ = v___x_42_;
goto _start;
}
else
{
lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_44_ = lean_array_uget_borrowed(v_vals_31_, v_i_34_);
lean_inc(v___x_44_);
v___x_45_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_45_, 0, v___x_44_);
return v___x_45_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_keys_46_, lean_object* v_vals_47_, lean_object* v_k_48_, lean_object* v_miss_49_, lean_object* v_i_50_){
_start:
{
size_t v_i_boxed_51_; lean_object* v_res_52_; 
v_i_boxed_51_ = lean_unbox_usize(v_i_50_);
lean_dec(v_i_50_);
v_res_52_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1_spec__2___redArg(v_keys_46_, v_vals_47_, v_k_48_, v_miss_49_, v_i_boxed_51_);
lean_dec(v_miss_49_);
lean_dec_ref(v_k_48_);
lean_dec_ref(v_vals_47_);
lean_dec_ref(v_keys_46_);
return v_res_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1___redArg(lean_object* v_x_53_, size_t v_x_54_, lean_object* v_x_55_){
_start:
{
if (lean_ptr_tag(v_x_53_) == 0)
{
lean_object* v_es_56_; lean_object* v___x_57_; size_t v___x_58_; size_t v___x_59_; lean_object* v_j_60_; lean_object* v___x_61_; 
v_es_56_ = lean_ctor_get(v_x_53_, 0);
v___x_57_ = lean_box(2);
v___x_58_ = ((size_t)31ULL);
v___x_59_ = lean_usize_land(v_x_54_, v___x_58_);
v_j_60_ = lean_usize_to_nat(v___x_59_);
v___x_61_ = lean_array_get_borrowed(v___x_57_, v_es_56_, v_j_60_);
lean_dec(v_j_60_);
switch(lean_obj_tag(v___x_61_))
{
case 0:
{
lean_object* v_key_62_; lean_object* v_val_63_; size_t v___x_64_; size_t v___x_65_; uint8_t v___x_66_; 
v_key_62_ = lean_ctor_get(v___x_61_, 0);
v_val_63_ = lean_ctor_get(v___x_61_, 1);
v___x_64_ = lean_ptr_addr(v_x_55_);
v___x_65_ = lean_ptr_addr(v_key_62_);
v___x_66_ = lean_usize_dec_eq(v___x_64_, v___x_65_);
if (v___x_66_ == 0)
{
lean_object* v___x_67_; 
v___x_67_ = lean_box(0);
return v___x_67_;
}
else
{
lean_object* v___x_68_; 
lean_inc(v_val_63_);
v___x_68_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_68_, 0, v_val_63_);
return v___x_68_;
}
}
case 1:
{
lean_object* v_node_69_; size_t v___x_70_; size_t v___x_71_; 
v_node_69_ = lean_ctor_get(v___x_61_, 0);
v___x_70_ = ((size_t)5ULL);
v___x_71_ = lean_usize_shift_right(v_x_54_, v___x_70_);
v_x_53_ = v_node_69_;
v_x_54_ = v___x_71_;
goto _start;
}
case 2:
{
lean_object* v___x_73_; 
v___x_73_ = lean_box(0);
return v___x_73_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_74_; lean_object* v_vs_75_; lean_object* v___x_76_; size_t v_i_77_; lean_object* v___x_78_; 
v_ks_74_ = lean_ctor_get(v_x_53_, 0);
v_vs_75_ = lean_ctor_get(v_x_53_, 1);
v___x_76_ = lean_box(0);
v_i_77_ = ((size_t)0ULL);
v___x_78_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1_spec__2___redArg(v_ks_74_, v_vs_75_, v_x_55_, v___x_76_, v_i_77_);
return v___x_78_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1___redArg___boxed(lean_object* v_x_79_, lean_object* v_x_80_, lean_object* v_x_81_){
_start:
{
size_t v_x_9564__boxed_82_; lean_object* v_res_83_; 
v_x_9564__boxed_82_ = lean_unbox_usize(v_x_80_);
lean_dec(v_x_80_);
v_res_83_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1___redArg(v_x_79_, v_x_9564__boxed_82_, v_x_81_);
lean_dec_ref(v_x_81_);
lean_dec_ref(v_x_79_);
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1___redArg(lean_object* v_x_84_, lean_object* v_x_85_){
_start:
{
size_t v___x_86_; size_t v___x_87_; size_t v___x_88_; uint64_t v___x_89_; size_t v___x_90_; lean_object* v___x_91_; 
v___x_86_ = lean_ptr_addr(v_x_85_);
v___x_87_ = ((size_t)3ULL);
v___x_88_ = lean_usize_shift_right(v___x_86_, v___x_87_);
v___x_89_ = lean_usize_to_uint64(v___x_88_);
v___x_90_ = lean_uint64_to_usize(v___x_89_);
v___x_91_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1___redArg(v_x_84_, v___x_90_, v_x_85_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1___redArg___boxed(lean_object* v_x_92_, lean_object* v_x_93_){
_start:
{
lean_object* v_res_94_; 
v_res_94_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1___redArg(v_x_92_, v_x_93_);
lean_dec_ref(v_x_93_);
lean_dec_ref(v_x_92_);
return v_res_94_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__5_spec__6___redArg(lean_object* v_x_95_, lean_object* v_x_96_, lean_object* v_x_97_, lean_object* v_x_98_){
_start:
{
lean_object* v_ks_99_; lean_object* v_vs_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_126_; 
v_ks_99_ = lean_ctor_get(v_x_95_, 0);
v_vs_100_ = lean_ctor_get(v_x_95_, 1);
v_isSharedCheck_126_ = !lean_is_exclusive(v_x_95_);
if (v_isSharedCheck_126_ == 0)
{
v___x_102_ = v_x_95_;
v_isShared_103_ = v_isSharedCheck_126_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_vs_100_);
lean_inc(v_ks_99_);
lean_dec(v_x_95_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_126_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
lean_object* v___x_104_; uint8_t v___x_105_; 
v___x_104_ = lean_array_get_size(v_ks_99_);
v___x_105_ = lean_nat_dec_lt(v_x_96_, v___x_104_);
if (v___x_105_ == 0)
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_109_; 
lean_dec(v_x_96_);
v___x_106_ = lean_array_push(v_ks_99_, v_x_97_);
v___x_107_ = lean_array_push(v_vs_100_, v_x_98_);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 1, v___x_107_);
lean_ctor_set(v___x_102_, 0, v___x_106_);
v___x_109_ = v___x_102_;
goto v_reusejp_108_;
}
else
{
lean_object* v_reuseFailAlloc_110_; 
v_reuseFailAlloc_110_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_110_, 0, v___x_106_);
lean_ctor_set(v_reuseFailAlloc_110_, 1, v___x_107_);
v___x_109_ = v_reuseFailAlloc_110_;
goto v_reusejp_108_;
}
v_reusejp_108_:
{
return v___x_109_;
}
}
else
{
lean_object* v_k_x27_111_; size_t v___x_112_; size_t v___x_113_; uint8_t v___x_114_; 
v_k_x27_111_ = lean_array_fget_borrowed(v_ks_99_, v_x_96_);
v___x_112_ = lean_ptr_addr(v_x_97_);
v___x_113_ = lean_ptr_addr(v_k_x27_111_);
v___x_114_ = lean_usize_dec_eq(v___x_112_, v___x_113_);
if (v___x_114_ == 0)
{
lean_object* v___x_116_; 
if (v_isShared_103_ == 0)
{
v___x_116_ = v___x_102_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_120_; 
v_reuseFailAlloc_120_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_120_, 0, v_ks_99_);
lean_ctor_set(v_reuseFailAlloc_120_, 1, v_vs_100_);
v___x_116_ = v_reuseFailAlloc_120_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
lean_object* v___x_117_; lean_object* v___x_118_; 
v___x_117_ = lean_unsigned_to_nat(1u);
v___x_118_ = lean_nat_add(v_x_96_, v___x_117_);
lean_dec(v_x_96_);
v_x_95_ = v___x_116_;
v_x_96_ = v___x_118_;
goto _start;
}
}
else
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_124_; 
v___x_121_ = lean_array_fset(v_ks_99_, v_x_96_, v_x_97_);
v___x_122_ = lean_array_fset(v_vs_100_, v_x_96_, v_x_98_);
lean_dec(v_x_96_);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 1, v___x_122_);
lean_ctor_set(v___x_102_, 0, v___x_121_);
v___x_124_ = v___x_102_;
goto v_reusejp_123_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v___x_121_);
lean_ctor_set(v_reuseFailAlloc_125_, 1, v___x_122_);
v___x_124_ = v_reuseFailAlloc_125_;
goto v_reusejp_123_;
}
v_reusejp_123_:
{
return v___x_124_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__5___redArg(lean_object* v_n_127_, lean_object* v_k_128_, lean_object* v_v_129_){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_130_ = lean_unsigned_to_nat(0u);
v___x_131_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__5_spec__6___redArg(v_n_127_, v___x_130_, v_k_128_, v_v_129_);
return v___x_131_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___redArg___closed__0(void){
_start:
{
lean_object* v___x_132_; 
v___x_132_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_132_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___redArg(lean_object* v_x_133_, size_t v_x_134_, size_t v_x_135_, lean_object* v_x_136_, lean_object* v_x_137_){
_start:
{
if (lean_ptr_tag(v_x_133_) == 0)
{
lean_object* v_es_138_; size_t v___x_139_; size_t v___x_140_; lean_object* v_j_141_; lean_object* v___x_142_; uint8_t v___x_143_; 
v_es_138_ = lean_ctor_get(v_x_133_, 0);
v___x_139_ = ((size_t)31ULL);
v___x_140_ = lean_usize_land(v_x_134_, v___x_139_);
v_j_141_ = lean_usize_to_nat(v___x_140_);
v___x_142_ = lean_array_get_size(v_es_138_);
v___x_143_ = lean_nat_dec_lt(v_j_141_, v___x_142_);
if (v___x_143_ == 0)
{
lean_dec(v_j_141_);
lean_dec(v_x_137_);
lean_dec_ref(v_x_136_);
return v_x_133_;
}
else
{
lean_object* v___x_145_; uint8_t v_isShared_146_; uint8_t v_isSharedCheck_185_; 
lean_inc_ref(v_es_138_);
v_isSharedCheck_185_ = !lean_is_exclusive(v_x_133_);
if (v_isSharedCheck_185_ == 0)
{
lean_object* v_unused_186_; 
v_unused_186_ = lean_ctor_get(v_x_133_, 0);
lean_dec(v_unused_186_);
v___x_145_ = v_x_133_;
v_isShared_146_ = v_isSharedCheck_185_;
goto v_resetjp_144_;
}
else
{
lean_dec(v_x_133_);
v___x_145_ = lean_box(0);
v_isShared_146_ = v_isSharedCheck_185_;
goto v_resetjp_144_;
}
v_resetjp_144_:
{
lean_object* v_xs_147_; lean_object* v_v_148_; lean_object* v___x_149_; lean_object* v_xs_x27_150_; lean_object* v___y_152_; 
v_xs_147_ = lean_ensure_exclusive_array(v_es_138_);
v_v_148_ = lean_array_fget_borrowed(v_xs_147_, v_j_141_);
v___x_149_ = lean_box(0);
v_xs_x27_150_ = lean_array_fset_exclusive_no_dec(v_xs_147_, v_j_141_, v___x_149_);
switch(lean_obj_tag(v_v_148_))
{
case 0:
{
lean_object* v_key_157_; lean_object* v_val_158_; lean_object* v___x_160_; uint8_t v_isShared_161_; uint8_t v_isSharedCheck_170_; 
v_key_157_ = lean_ctor_get(v_v_148_, 0);
v_val_158_ = lean_ctor_get(v_v_148_, 1);
v_isSharedCheck_170_ = !lean_is_exclusive(v_v_148_);
if (v_isSharedCheck_170_ == 0)
{
v___x_160_ = v_v_148_;
v_isShared_161_ = v_isSharedCheck_170_;
goto v_resetjp_159_;
}
else
{
lean_inc(v_val_158_);
lean_inc(v_key_157_);
lean_dec(v_v_148_);
v___x_160_ = lean_box(0);
v_isShared_161_ = v_isSharedCheck_170_;
goto v_resetjp_159_;
}
v_resetjp_159_:
{
size_t v___x_162_; size_t v___x_163_; uint8_t v___x_164_; 
v___x_162_ = lean_ptr_addr(v_x_136_);
v___x_163_ = lean_ptr_addr(v_key_157_);
v___x_164_ = lean_usize_dec_eq(v___x_162_, v___x_163_);
if (v___x_164_ == 0)
{
lean_object* v___x_165_; lean_object* v___x_166_; 
lean_del_object(v___x_160_);
v___x_165_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_157_, v_val_158_, v_x_136_, v_x_137_);
v___x_166_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_166_, 0, v___x_165_);
v___y_152_ = v___x_166_;
goto v___jp_151_;
}
else
{
lean_object* v___x_168_; 
lean_dec(v_val_158_);
lean_dec(v_key_157_);
if (v_isShared_161_ == 0)
{
lean_ctor_set(v___x_160_, 1, v_x_137_);
lean_ctor_set(v___x_160_, 0, v_x_136_);
v___x_168_ = v___x_160_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v_x_136_);
lean_ctor_set(v_reuseFailAlloc_169_, 1, v_x_137_);
v___x_168_ = v_reuseFailAlloc_169_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
v___y_152_ = v___x_168_;
goto v___jp_151_;
}
}
}
}
case 1:
{
lean_object* v_node_171_; lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_183_; 
v_node_171_ = lean_ctor_get(v_v_148_, 0);
v_isSharedCheck_183_ = !lean_is_exclusive(v_v_148_);
if (v_isSharedCheck_183_ == 0)
{
v___x_173_ = v_v_148_;
v_isShared_174_ = v_isSharedCheck_183_;
goto v_resetjp_172_;
}
else
{
lean_inc(v_node_171_);
lean_dec(v_v_148_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_183_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
size_t v___x_175_; size_t v___x_176_; size_t v___x_177_; size_t v___x_178_; lean_object* v___x_179_; lean_object* v___x_181_; 
v___x_175_ = ((size_t)5ULL);
v___x_176_ = lean_usize_shift_right(v_x_134_, v___x_175_);
v___x_177_ = ((size_t)1ULL);
v___x_178_ = lean_usize_add(v_x_135_, v___x_177_);
v___x_179_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___redArg(v_node_171_, v___x_176_, v___x_178_, v_x_136_, v_x_137_);
if (v_isShared_174_ == 0)
{
lean_ctor_set(v___x_173_, 0, v___x_179_);
v___x_181_ = v___x_173_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_182_; 
v_reuseFailAlloc_182_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_182_, 0, v___x_179_);
v___x_181_ = v_reuseFailAlloc_182_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
v___y_152_ = v___x_181_;
goto v___jp_151_;
}
}
}
case 2:
{
lean_object* v___x_184_; 
v___x_184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_184_, 0, v_x_136_);
lean_ctor_set(v___x_184_, 1, v_x_137_);
v___y_152_ = v___x_184_;
goto v___jp_151_;
}
default: LEAN_UNREACHABLE();
}
v___jp_151_:
{
lean_object* v___x_153_; lean_object* v___x_155_; 
v___x_153_ = lean_array_fset(v_xs_x27_150_, v_j_141_, v___y_152_);
lean_dec(v_j_141_);
if (v_isShared_146_ == 0)
{
lean_ctor_set(v___x_145_, 0, v___x_153_);
v___x_155_ = v___x_145_;
goto v_reusejp_154_;
}
else
{
lean_object* v_reuseFailAlloc_156_; 
v_reuseFailAlloc_156_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_156_, 0, v___x_153_);
v___x_155_ = v_reuseFailAlloc_156_;
goto v_reusejp_154_;
}
v_reusejp_154_:
{
return v___x_155_;
}
}
}
}
}
else
{
lean_object* v_ks_187_; lean_object* v_vs_188_; lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_206_; 
v_ks_187_ = lean_ctor_get(v_x_133_, 0);
v_vs_188_ = lean_ctor_get(v_x_133_, 1);
v_isSharedCheck_206_ = !lean_is_exclusive(v_x_133_);
if (v_isSharedCheck_206_ == 0)
{
v___x_190_ = v_x_133_;
v_isShared_191_ = v_isSharedCheck_206_;
goto v_resetjp_189_;
}
else
{
lean_inc(v_vs_188_);
lean_inc(v_ks_187_);
lean_dec(v_x_133_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_206_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
lean_object* v___x_193_; 
if (v_isShared_191_ == 0)
{
v___x_193_ = v___x_190_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v_ks_187_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v_vs_188_);
v___x_193_ = v_reuseFailAlloc_205_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
lean_object* v_newNode_194_; size_t v___x_195_; uint8_t v___x_196_; 
v_newNode_194_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__5___redArg(v___x_193_, v_x_136_, v_x_137_);
v___x_195_ = ((size_t)7ULL);
v___x_196_ = lean_usize_dec_le(v___x_195_, v_x_135_);
if (v___x_196_ == 0)
{
lean_object* v___x_197_; lean_object* v___x_198_; uint8_t v___x_199_; 
v___x_197_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_194_);
v___x_198_ = lean_unsigned_to_nat(4u);
v___x_199_ = lean_nat_dec_lt(v___x_197_, v___x_198_);
lean_dec(v___x_197_);
if (v___x_199_ == 0)
{
lean_object* v_ks_200_; lean_object* v_vs_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; 
v_ks_200_ = lean_ctor_get(v_newNode_194_, 0);
lean_inc_ref(v_ks_200_);
v_vs_201_ = lean_ctor_get(v_newNode_194_, 1);
lean_inc_ref(v_vs_201_);
lean_dec_ref(v_newNode_194_);
v___x_202_ = lean_unsigned_to_nat(0u);
v___x_203_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___redArg___closed__0);
v___x_204_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__6___redArg(v_x_135_, v_ks_200_, v_vs_201_, v___x_202_, v___x_203_);
lean_dec_ref(v_vs_201_);
lean_dec_ref(v_ks_200_);
return v___x_204_;
}
else
{
return v_newNode_194_;
}
}
else
{
return v_newNode_194_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__6___redArg(size_t v_depth_207_, lean_object* v_keys_208_, lean_object* v_vals_209_, lean_object* v_i_210_, lean_object* v_entries_211_){
_start:
{
lean_object* v___x_212_; uint8_t v___x_213_; 
v___x_212_ = lean_array_get_size(v_keys_208_);
v___x_213_ = lean_nat_dec_lt(v_i_210_, v___x_212_);
if (v___x_213_ == 0)
{
lean_dec(v_i_210_);
return v_entries_211_;
}
else
{
lean_object* v_k_214_; lean_object* v_v_215_; size_t v___x_216_; size_t v___x_217_; size_t v___x_218_; uint64_t v___x_219_; size_t v_h_220_; size_t v___x_221_; lean_object* v___x_222_; size_t v___x_223_; size_t v___x_224_; size_t v___x_225_; size_t v_h_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v_k_214_ = lean_array_fget_borrowed(v_keys_208_, v_i_210_);
v_v_215_ = lean_array_fget_borrowed(v_vals_209_, v_i_210_);
v___x_216_ = lean_ptr_addr(v_k_214_);
v___x_217_ = ((size_t)3ULL);
v___x_218_ = lean_usize_shift_right(v___x_216_, v___x_217_);
v___x_219_ = lean_usize_to_uint64(v___x_218_);
v_h_220_ = lean_uint64_to_usize(v___x_219_);
v___x_221_ = ((size_t)5ULL);
v___x_222_ = lean_unsigned_to_nat(1u);
v___x_223_ = ((size_t)1ULL);
v___x_224_ = lean_usize_sub(v_depth_207_, v___x_223_);
v___x_225_ = lean_usize_mul(v___x_221_, v___x_224_);
v_h_226_ = lean_usize_shift_right(v_h_220_, v___x_225_);
v___x_227_ = lean_nat_add(v_i_210_, v___x_222_);
lean_dec(v_i_210_);
lean_inc(v_v_215_);
lean_inc(v_k_214_);
v___x_228_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___redArg(v_entries_211_, v_h_226_, v_depth_207_, v_k_214_, v_v_215_);
v_i_210_ = v___x_227_;
v_entries_211_ = v___x_228_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__6___redArg___boxed(lean_object* v_depth_230_, lean_object* v_keys_231_, lean_object* v_vals_232_, lean_object* v_i_233_, lean_object* v_entries_234_){
_start:
{
size_t v_depth_boxed_235_; lean_object* v_res_236_; 
v_depth_boxed_235_ = lean_unbox_usize(v_depth_230_);
lean_dec(v_depth_230_);
v_res_236_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__6___redArg(v_depth_boxed_235_, v_keys_231_, v_vals_232_, v_i_233_, v_entries_234_);
lean_dec_ref(v_vals_232_);
lean_dec_ref(v_keys_231_);
return v_res_236_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___redArg___boxed(lean_object* v_x_237_, lean_object* v_x_238_, lean_object* v_x_239_, lean_object* v_x_240_, lean_object* v_x_241_){
_start:
{
size_t v_x_9716__boxed_242_; size_t v_x_9717__boxed_243_; lean_object* v_res_244_; 
v_x_9716__boxed_242_ = lean_unbox_usize(v_x_238_);
lean_dec(v_x_238_);
v_x_9717__boxed_243_ = lean_unbox_usize(v_x_239_);
lean_dec(v_x_239_);
v_res_244_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___redArg(v_x_237_, v_x_9716__boxed_242_, v_x_9717__boxed_243_, v_x_240_, v_x_241_);
return v_res_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2___redArg(lean_object* v_x_245_, lean_object* v_x_246_, lean_object* v_x_247_){
_start:
{
size_t v___x_248_; size_t v___x_249_; size_t v___x_250_; uint64_t v___x_251_; size_t v___x_252_; size_t v___x_253_; lean_object* v___x_254_; 
v___x_248_ = lean_ptr_addr(v_x_246_);
v___x_249_ = ((size_t)3ULL);
v___x_250_ = lean_usize_shift_right(v___x_248_, v___x_249_);
v___x_251_ = lean_usize_to_uint64(v___x_250_);
v___x_252_ = lean_uint64_to_usize(v___x_251_);
v___x_253_ = ((size_t)1ULL);
v___x_254_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___redArg(v_x_245_, v___x_252_, v___x_253_, v_x_246_, v_x_247_);
return v___x_254_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__3(void){
_start:
{
lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_258_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__2));
v___x_259_ = lean_unsigned_to_nat(26u);
v___x_260_ = lean_unsigned_to_nat(20u);
v___x_261_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__1));
v___x_262_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__0));
v___x_263_ = l_mkPanicMessageWithDecl(v___x_262_, v___x_261_, v___x_260_, v___x_259_, v___x_258_);
return v___x_263_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f(lean_object* v_f_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_){
_start:
{
lean_object* v___y_297_; lean_object* v___y_298_; lean_object* v___y_299_; lean_object* v___y_300_; lean_object* v___y_301_; lean_object* v___y_302_; lean_object* v___y_303_; lean_object* v___y_304_; lean_object* v___y_305_; lean_object* v___y_306_; lean_object* v___x_310_; lean_object* v_toGoalState_311_; lean_object* v_inj_312_; lean_object* v_fns_313_; lean_object* v___x_315_; uint8_t v_isShared_316_; uint8_t v_isSharedCheck_430_; 
v___x_310_ = lean_st_ref_get(v_a_285_);
v_toGoalState_311_ = lean_ctor_get(v___x_310_, 0);
lean_inc_ref(v_toGoalState_311_);
lean_dec(v___x_310_);
v_inj_312_ = lean_ctor_get(v_toGoalState_311_, 15);
lean_inc_ref(v_inj_312_);
lean_dec_ref(v_toGoalState_311_);
v_fns_313_ = lean_ctor_get(v_inj_312_, 1);
v_isSharedCheck_430_ = !lean_is_exclusive(v_inj_312_);
if (v_isSharedCheck_430_ == 0)
{
lean_object* v_unused_431_; 
v_unused_431_ = lean_ctor_get(v_inj_312_, 0);
lean_dec(v_unused_431_);
v___x_315_ = v_inj_312_;
v_isShared_316_ = v_isSharedCheck_430_;
goto v_resetjp_314_;
}
else
{
lean_inc(v_fns_313_);
lean_dec(v_inj_312_);
v___x_315_ = lean_box(0);
v_isShared_316_ = v_isSharedCheck_430_;
goto v_resetjp_314_;
}
v___jp_296_:
{
lean_object* v___x_307_; 
v___x_307_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__3, &l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__3);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__0(v___x_307_, v___y_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_);
}
v_resetjp_314_:
{
lean_object* v___x_317_; 
v___x_317_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1___redArg(v_fns_313_, v_f_283_);
lean_dec_ref(v_fns_313_);
if (lean_obj_tag(v___x_317_) == 1)
{
lean_object* v_val_318_; lean_object* v___x_320_; uint8_t v_isShared_321_; uint8_t v_isSharedCheck_427_; 
v_val_318_ = lean_ctor_get(v___x_317_, 0);
v_isSharedCheck_427_ = !lean_is_exclusive(v___x_317_);
if (v_isSharedCheck_427_ == 0)
{
v___x_320_ = v___x_317_;
v_isShared_321_ = v_isSharedCheck_427_;
goto v_resetjp_319_;
}
else
{
lean_inc(v_val_318_);
lean_dec(v___x_317_);
v___x_320_ = lean_box(0);
v_isShared_321_ = v_isSharedCheck_427_;
goto v_resetjp_319_;
}
v_resetjp_319_:
{
lean_object* v_inv_x3f_322_; 
v_inv_x3f_322_ = lean_ctor_get(v_val_318_, 4);
if (lean_obj_tag(v_inv_x3f_322_) == 1)
{
uint8_t v_tag_323_; 
lean_inc_ref(v_inv_x3f_322_);
lean_del_object(v___x_320_);
lean_dec(v_val_318_);
lean_del_object(v___x_315_);
lean_dec_ref(v_a_284_);
lean_dec_ref(v_f_283_);
v_tag_323_ = 0;
struct lean_results_1 _res = {v_inv_x3f_322_, v_tag_323_};
return _res;
}
else
{
lean_object* v_us_324_; 
v_us_324_ = lean_ctor_get(v_val_318_, 0);
lean_inc(v_us_324_);
if (lean_obj_tag(v_us_324_) == 1)
{
lean_object* v_tail_325_; 
v_tail_325_ = lean_ctor_get(v_us_324_, 1);
lean_inc(v_tail_325_);
if (lean_obj_tag(v_tail_325_) == 1)
{
lean_object* v_tail_326_; lean_object* v___x_328_; uint8_t v_isShared_329_; uint8_t v_isSharedCheck_425_; 
v_tail_326_ = lean_ctor_get(v_tail_325_, 1);
v_isSharedCheck_425_ = !lean_is_exclusive(v_tail_325_);
if (v_isSharedCheck_425_ == 0)
{
lean_object* v_unused_426_; 
v_unused_426_ = lean_ctor_get(v_tail_325_, 0);
lean_dec(v_unused_426_);
v___x_328_ = v_tail_325_;
v_isShared_329_ = v_isSharedCheck_425_;
goto v_resetjp_327_;
}
else
{
lean_inc(v_tail_326_);
lean_dec(v_tail_325_);
v___x_328_ = lean_box(0);
v_isShared_329_ = v_isSharedCheck_425_;
goto v_resetjp_327_;
}
v_resetjp_327_:
{
if (lean_obj_tag(v_tail_326_) == 0)
{
lean_object* v_00_u03b1_330_; lean_object* v_00_u03b2_331_; lean_object* v_h_332_; lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_422_; 
v_00_u03b1_330_ = lean_ctor_get(v_val_318_, 1);
v_00_u03b2_331_ = lean_ctor_get(v_val_318_, 2);
v_h_332_ = lean_ctor_get(v_val_318_, 3);
v_isSharedCheck_422_ = !lean_is_exclusive(v_val_318_);
if (v_isSharedCheck_422_ == 0)
{
lean_object* v_unused_423_; lean_object* v_unused_424_; 
v_unused_423_ = lean_ctor_get(v_val_318_, 4);
lean_dec(v_unused_423_);
v_unused_424_ = lean_ctor_get(v_val_318_, 0);
lean_dec(v_unused_424_);
v___x_334_ = v_val_318_;
v_isShared_335_ = v_isSharedCheck_422_;
goto v_resetjp_333_;
}
else
{
lean_inc(v_h_332_);
lean_inc(v_00_u03b2_331_);
lean_inc(v_00_u03b1_330_);
lean_dec(v_val_318_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_422_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
lean_object* v_head_336_; lean_object* v___x_337_; lean_object* v___x_339_; 
v_head_336_ = lean_ctor_get(v_us_324_, 0);
v___x_337_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__6));
lean_inc(v_head_336_);
if (v_isShared_329_ == 0)
{
lean_ctor_set(v___x_328_, 0, v_head_336_);
v___x_339_ = v___x_328_;
goto v_reusejp_338_;
}
else
{
lean_object* v_reuseFailAlloc_421_; 
v_reuseFailAlloc_421_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_421_, 0, v_head_336_);
lean_ctor_set(v_reuseFailAlloc_421_, 1, v_tail_326_);
v___x_339_ = v_reuseFailAlloc_421_;
goto v_reusejp_338_;
}
v_reusejp_338_:
{
lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___y_345_; uint8_t v___y_346_; 
v___x_340_ = l_Lean_mkConst(v___x_337_, v___x_339_);
lean_inc_ref_n(v_00_u03b1_330_, 2);
v___x_341_ = l_Lean_mkAppB(v___x_340_, v_00_u03b1_330_, v_a_284_);
v___x_342_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__10));
lean_inc_ref(v_us_324_);
v___x_343_ = l_Lean_mkConst(v___x_342_, v_us_324_);
lean_inc_ref(v_h_332_);
lean_inc_ref(v_f_283_);
lean_inc_ref(v_00_u03b2_331_);
v___x_344_ = l_Lean_mkApp5(v___x_343_, v_00_u03b1_330_, v_00_u03b2_331_, v_f_283_, v_h_332_, v___x_341_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_preprocessLight___redArg(v___x_344_, v_a_286_, v_a_287_, v_a_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_, v_a_293_, v_a_294_);
v___y_345_ = _res.v0;
v___y_346_ = _res.v1;
}
if (v___y_346_ == 0)
{
lean_object* v___y_348_; uint8_t v___x_416_; 
v___x_416_ = l_Lean_Expr_isApp(v___y_345_);
if (v___x_416_ == 0)
{
lean_object* v___x_417_; 
v___x_417_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__13));
v___y_348_ = v___x_417_;
goto v___jp_347_;
}
else
{
lean_object* v___x_418_; lean_object* v___x_419_; 
v___x_418_ = l_Lean_Expr_getAppNumArgs(v___y_345_);
v___x_419_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_418_, v___y_345_);
lean_dec(v___x_418_);
v___y_348_ = v___x_419_;
goto v___jp_347_;
}
v___jp_347_:
{
lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_353_; 
v___x_349_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___closed__12));
lean_inc_ref(v_us_324_);
v___x_350_ = l_Lean_mkConst(v___x_349_, v_us_324_);
v___x_351_ = l_Lean_mkAppN(v___x_350_, v___y_348_);
lean_dec_ref(v___y_348_);
if (v_isShared_316_ == 0)
{
lean_ctor_set(v___x_315_, 1, v___x_351_);
lean_ctor_set(v___x_315_, 0, v___y_345_);
v___x_353_ = v___x_315_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_415_; 
v_reuseFailAlloc_415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_415_, 0, v___y_345_);
lean_ctor_set(v_reuseFailAlloc_415_, 1, v___x_351_);
v___x_353_ = v_reuseFailAlloc_415_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
lean_object* v___x_355_; 
if (v_isShared_321_ == 0)
{
lean_ctor_set(v___x_320_, 0, v___x_353_);
v___x_355_ = v___x_320_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_414_; 
v_reuseFailAlloc_414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_414_, 0, v___x_353_);
v___x_355_ = v_reuseFailAlloc_414_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
lean_object* v___x_357_; 
lean_inc_ref(v___x_355_);
if (v_isShared_335_ == 0)
{
lean_ctor_set(v___x_334_, 4, v___x_355_);
v___x_357_ = v___x_334_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_413_; 
v_reuseFailAlloc_413_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_413_, 0, v_us_324_);
lean_ctor_set(v_reuseFailAlloc_413_, 1, v_00_u03b1_330_);
lean_ctor_set(v_reuseFailAlloc_413_, 2, v_00_u03b2_331_);
lean_ctor_set(v_reuseFailAlloc_413_, 3, v_h_332_);
lean_ctor_set(v_reuseFailAlloc_413_, 4, v___x_355_);
v___x_357_ = v_reuseFailAlloc_413_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
lean_object* v___x_358_; lean_object* v_toGoalState_359_; lean_object* v_inj_360_; lean_object* v_mvarId_361_; lean_object* v___x_363_; uint8_t v_isShared_364_; uint8_t v_isSharedCheck_411_; 
v___x_358_ = lean_st_ref_take(v_a_285_);
v_toGoalState_359_ = lean_ctor_get(v___x_358_, 0);
lean_inc_ref(v_toGoalState_359_);
v_inj_360_ = lean_ctor_get(v_toGoalState_359_, 15);
lean_inc_ref(v_inj_360_);
v_mvarId_361_ = lean_ctor_get(v___x_358_, 1);
v_isSharedCheck_411_ = !lean_is_exclusive(v___x_358_);
if (v_isSharedCheck_411_ == 0)
{
lean_object* v_unused_412_; 
v_unused_412_ = lean_ctor_get(v___x_358_, 0);
lean_dec(v_unused_412_);
v___x_363_ = v___x_358_;
v_isShared_364_ = v_isSharedCheck_411_;
goto v_resetjp_362_;
}
else
{
lean_inc(v_mvarId_361_);
lean_dec(v___x_358_);
v___x_363_ = lean_box(0);
v_isShared_364_ = v_isSharedCheck_411_;
goto v_resetjp_362_;
}
v_resetjp_362_:
{
lean_object* v_nextDeclIdx_365_; lean_object* v_enodeMap_366_; lean_object* v_exprs_367_; lean_object* v_parents_368_; lean_object* v_congrTable_369_; lean_object* v_appMap_370_; lean_object* v_indicesFound_371_; lean_object* v_toProcess_372_; lean_object* v_internalizing_373_; uint8_t v_inconsistent_374_; lean_object* v_nextIdx_375_; lean_object* v_newRawFacts_376_; lean_object* v_facts_377_; lean_object* v_extThms_378_; lean_object* v_numExtInstances_379_; lean_object* v_ematch_380_; lean_object* v_split_381_; lean_object* v_clean_382_; lean_object* v_sstates_383_; lean_object* v_goalStack_384_; uint64_t v_introBase_385_; lean_object* v_numIntros_386_; lean_object* v_relevance_387_; lean_object* v___x_389_; uint8_t v_isShared_390_; uint8_t v_isSharedCheck_409_; 
v_nextDeclIdx_365_ = lean_ctor_get(v_toGoalState_359_, 0);
v_enodeMap_366_ = lean_ctor_get(v_toGoalState_359_, 1);
v_exprs_367_ = lean_ctor_get(v_toGoalState_359_, 2);
v_parents_368_ = lean_ctor_get(v_toGoalState_359_, 3);
v_congrTable_369_ = lean_ctor_get(v_toGoalState_359_, 4);
v_appMap_370_ = lean_ctor_get(v_toGoalState_359_, 5);
v_indicesFound_371_ = lean_ctor_get(v_toGoalState_359_, 6);
v_toProcess_372_ = lean_ctor_get(v_toGoalState_359_, 7);
v_internalizing_373_ = lean_ctor_get(v_toGoalState_359_, 8);
v_inconsistent_374_ = lean_ctor_get_uint8(v_toGoalState_359_, sizeof(void*)*22 + 8);
v_nextIdx_375_ = lean_ctor_get(v_toGoalState_359_, 9);
v_newRawFacts_376_ = lean_ctor_get(v_toGoalState_359_, 10);
v_facts_377_ = lean_ctor_get(v_toGoalState_359_, 11);
v_extThms_378_ = lean_ctor_get(v_toGoalState_359_, 12);
v_numExtInstances_379_ = lean_ctor_get(v_toGoalState_359_, 13);
v_ematch_380_ = lean_ctor_get(v_toGoalState_359_, 14);
v_split_381_ = lean_ctor_get(v_toGoalState_359_, 16);
v_clean_382_ = lean_ctor_get(v_toGoalState_359_, 17);
v_sstates_383_ = lean_ctor_get(v_toGoalState_359_, 18);
v_goalStack_384_ = lean_ctor_get(v_toGoalState_359_, 19);
v_introBase_385_ = lean_ctor_get_uint64(v_toGoalState_359_, sizeof(void*)*22);
v_numIntros_386_ = lean_ctor_get(v_toGoalState_359_, 20);
v_relevance_387_ = lean_ctor_get(v_toGoalState_359_, 21);
v_isSharedCheck_409_ = !lean_is_exclusive(v_toGoalState_359_);
if (v_isSharedCheck_409_ == 0)
{
lean_object* v_unused_410_; 
v_unused_410_ = lean_ctor_get(v_toGoalState_359_, 15);
lean_dec(v_unused_410_);
v___x_389_ = v_toGoalState_359_;
v_isShared_390_ = v_isSharedCheck_409_;
goto v_resetjp_388_;
}
else
{
lean_inc(v_relevance_387_);
lean_inc(v_numIntros_386_);
lean_inc(v_goalStack_384_);
lean_inc(v_sstates_383_);
lean_inc(v_clean_382_);
lean_inc(v_split_381_);
lean_inc(v_ematch_380_);
lean_inc(v_numExtInstances_379_);
lean_inc(v_extThms_378_);
lean_inc(v_facts_377_);
lean_inc(v_newRawFacts_376_);
lean_inc(v_nextIdx_375_);
lean_inc(v_internalizing_373_);
lean_inc(v_toProcess_372_);
lean_inc(v_indicesFound_371_);
lean_inc(v_appMap_370_);
lean_inc(v_congrTable_369_);
lean_inc(v_parents_368_);
lean_inc(v_exprs_367_);
lean_inc(v_enodeMap_366_);
lean_inc(v_nextDeclIdx_365_);
lean_dec(v_toGoalState_359_);
v___x_389_ = lean_box(0);
v_isShared_390_ = v_isSharedCheck_409_;
goto v_resetjp_388_;
}
v_resetjp_388_:
{
lean_object* v_thms_391_; lean_object* v_fns_392_; lean_object* v___x_394_; uint8_t v_isShared_395_; uint8_t v_isSharedCheck_408_; 
v_thms_391_ = lean_ctor_get(v_inj_360_, 0);
v_fns_392_ = lean_ctor_get(v_inj_360_, 1);
v_isSharedCheck_408_ = !lean_is_exclusive(v_inj_360_);
if (v_isSharedCheck_408_ == 0)
{
v___x_394_ = v_inj_360_;
v_isShared_395_ = v_isSharedCheck_408_;
goto v_resetjp_393_;
}
else
{
lean_inc(v_fns_392_);
lean_inc(v_thms_391_);
lean_dec(v_inj_360_);
v___x_394_ = lean_box(0);
v_isShared_395_ = v_isSharedCheck_408_;
goto v_resetjp_393_;
}
v_resetjp_393_:
{
lean_object* v___x_396_; lean_object* v___x_398_; 
v___x_396_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2___redArg(v_fns_392_, v_f_283_, v___x_357_);
if (v_isShared_395_ == 0)
{
lean_ctor_set(v___x_394_, 1, v___x_396_);
v___x_398_ = v___x_394_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_407_; 
v_reuseFailAlloc_407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_407_, 0, v_thms_391_);
lean_ctor_set(v_reuseFailAlloc_407_, 1, v___x_396_);
v___x_398_ = v_reuseFailAlloc_407_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
lean_object* v___x_400_; 
if (v_isShared_390_ == 0)
{
lean_ctor_set(v___x_389_, 15, v___x_398_);
v___x_400_ = v___x_389_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_406_; 
v_reuseFailAlloc_406_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_406_, 0, v_nextDeclIdx_365_);
lean_ctor_set(v_reuseFailAlloc_406_, 1, v_enodeMap_366_);
lean_ctor_set(v_reuseFailAlloc_406_, 2, v_exprs_367_);
lean_ctor_set(v_reuseFailAlloc_406_, 3, v_parents_368_);
lean_ctor_set(v_reuseFailAlloc_406_, 4, v_congrTable_369_);
lean_ctor_set(v_reuseFailAlloc_406_, 5, v_appMap_370_);
lean_ctor_set(v_reuseFailAlloc_406_, 6, v_indicesFound_371_);
lean_ctor_set(v_reuseFailAlloc_406_, 7, v_toProcess_372_);
lean_ctor_set(v_reuseFailAlloc_406_, 8, v_internalizing_373_);
lean_ctor_set(v_reuseFailAlloc_406_, 9, v_nextIdx_375_);
lean_ctor_set(v_reuseFailAlloc_406_, 10, v_newRawFacts_376_);
lean_ctor_set(v_reuseFailAlloc_406_, 11, v_facts_377_);
lean_ctor_set(v_reuseFailAlloc_406_, 12, v_extThms_378_);
lean_ctor_set(v_reuseFailAlloc_406_, 13, v_numExtInstances_379_);
lean_ctor_set(v_reuseFailAlloc_406_, 14, v_ematch_380_);
lean_ctor_set(v_reuseFailAlloc_406_, 15, v___x_398_);
lean_ctor_set(v_reuseFailAlloc_406_, 16, v_split_381_);
lean_ctor_set(v_reuseFailAlloc_406_, 17, v_clean_382_);
lean_ctor_set(v_reuseFailAlloc_406_, 18, v_sstates_383_);
lean_ctor_set(v_reuseFailAlloc_406_, 19, v_goalStack_384_);
lean_ctor_set(v_reuseFailAlloc_406_, 20, v_numIntros_386_);
lean_ctor_set(v_reuseFailAlloc_406_, 21, v_relevance_387_);
lean_ctor_set_uint8(v_reuseFailAlloc_406_, sizeof(void*)*22 + 8, v_inconsistent_374_);
lean_ctor_set_uint64(v_reuseFailAlloc_406_, sizeof(void*)*22, v_introBase_385_);
v___x_400_ = v_reuseFailAlloc_406_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
lean_object* v___x_402_; 
if (v_isShared_364_ == 0)
{
lean_ctor_set(v___x_363_, 0, v___x_400_);
v___x_402_ = v___x_363_;
goto v_reusejp_401_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v___x_400_);
lean_ctor_set(v_reuseFailAlloc_405_, 1, v_mvarId_361_);
v___x_402_ = v_reuseFailAlloc_405_;
goto v_reusejp_401_;
}
v_reusejp_401_:
{
lean_object* v___x_403_; uint8_t v_tag_404_; 
v___x_403_ = lean_st_ref_put(v_a_285_, v___x_402_);
v_tag_404_ = 0;
struct lean_results_1 _res = {v___x_355_, v_tag_404_};
return _res;
}
}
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
uint8_t v_tag_420_; 
lean_del_object(v___x_334_);
lean_dec_ref(v_h_332_);
lean_dec_ref(v_00_u03b2_331_);
lean_dec_ref(v_00_u03b1_330_);
lean_dec_ref_known(v_us_324_, 2);
lean_del_object(v___x_320_);
lean_del_object(v___x_315_);
lean_dec_ref(v_f_283_);
v_tag_420_ = 1;
struct lean_results_1 _res = {v___y_345_, v_tag_420_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_328_);
lean_dec(v_tail_326_);
lean_dec_ref_known(v_us_324_, 2);
lean_del_object(v___x_320_);
lean_dec(v_val_318_);
lean_del_object(v___x_315_);
lean_dec_ref(v_a_284_);
lean_dec_ref(v_f_283_);
v___y_297_ = v_a_285_;
v___y_298_ = v_a_286_;
v___y_299_ = v_a_287_;
v___y_300_ = v_a_288_;
v___y_301_ = v_a_289_;
v___y_302_ = v_a_290_;
v___y_303_ = v_a_291_;
v___y_304_ = v_a_292_;
v___y_305_ = v_a_293_;
v___y_306_ = v_a_294_;
goto v___jp_296_;
}
}
}
else
{
lean_dec(v_tail_325_);
lean_dec_ref_known(v_us_324_, 2);
lean_del_object(v___x_320_);
lean_dec(v_val_318_);
lean_del_object(v___x_315_);
lean_dec_ref(v_a_284_);
lean_dec_ref(v_f_283_);
v___y_297_ = v_a_285_;
v___y_298_ = v_a_286_;
v___y_299_ = v_a_287_;
v___y_300_ = v_a_288_;
v___y_301_ = v_a_289_;
v___y_302_ = v_a_290_;
v___y_303_ = v_a_291_;
v___y_304_ = v_a_292_;
v___y_305_ = v_a_293_;
v___y_306_ = v_a_294_;
goto v___jp_296_;
}
}
else
{
lean_dec(v_us_324_);
lean_del_object(v___x_320_);
lean_dec(v_val_318_);
lean_del_object(v___x_315_);
lean_dec_ref(v_a_284_);
lean_dec_ref(v_f_283_);
v___y_297_ = v_a_285_;
v___y_298_ = v_a_286_;
v___y_299_ = v_a_287_;
v___y_300_ = v_a_288_;
v___y_301_ = v_a_289_;
v___y_302_ = v_a_290_;
v___y_303_ = v_a_291_;
v___y_304_ = v_a_292_;
v___y_305_ = v_a_293_;
v___y_306_ = v_a_294_;
goto v___jp_296_;
}
}
}
}
else
{
lean_object* v___x_428_; uint8_t v_tag_429_; 
lean_dec(v___x_317_);
lean_del_object(v___x_315_);
lean_dec_ref(v_a_284_);
lean_dec_ref(v_f_283_);
v___x_428_ = lean_box(0);
v_tag_429_ = 0;
struct lean_results_1 _res = {v___x_428_, v_tag_429_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f___boxed(lean_object* v_f_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_){
_start:
{
lean_object* v_res_445_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f(v_f_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_, v_a_437_, v_a_438_, v_a_439_, v_a_440_, v_a_441_, v_a_442_, v_a_443_);
v_res_445_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_445_, 0, _res.v0);
}
lean_dec(v_a_443_);
lean_dec_ref(v_a_442_);
lean_dec(v_a_441_);
lean_dec_ref(v_a_440_);
lean_dec(v_a_439_);
lean_dec_ref(v_a_438_);
lean_dec(v_a_437_);
lean_dec_ref(v_a_436_);
lean_dec(v_a_435_);
lean_dec(v_a_434_);
return v_res_445_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1(lean_object* v_00_u03b2_446_, lean_object* v_x_447_, lean_object* v_x_448_){
_start:
{
lean_object* v___x_449_; 
v___x_449_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1___redArg(v_x_447_, v_x_448_);
return v___x_449_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1___boxed(lean_object* v_00_u03b2_450_, lean_object* v_x_451_, lean_object* v_x_452_){
_start:
{
lean_object* v_res_453_; 
v_res_453_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1(v_00_u03b2_450_, v_x_451_, v_x_452_);
lean_dec_ref(v_x_452_);
lean_dec_ref(v_x_451_);
return v_res_453_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2(lean_object* v_00_u03b2_454_, lean_object* v_x_455_, lean_object* v_x_456_, lean_object* v_x_457_){
_start:
{
lean_object* v___x_458_; 
v___x_458_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2___redArg(v_x_455_, v_x_456_, v_x_457_);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1(lean_object* v_00_u03b2_459_, lean_object* v_x_460_, size_t v_x_461_, lean_object* v_x_462_){
_start:
{
lean_object* v___x_463_; 
v___x_463_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1___redArg(v_x_460_, v_x_461_, v_x_462_);
return v___x_463_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1___boxed(lean_object* v_00_u03b2_464_, lean_object* v_x_465_, lean_object* v_x_466_, lean_object* v_x_467_){
_start:
{
size_t v_x_10209__boxed_468_; lean_object* v_res_469_; 
v_x_10209__boxed_468_ = lean_unbox_usize(v_x_466_);
lean_dec(v_x_466_);
v_res_469_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1(v_00_u03b2_464_, v_x_465_, v_x_10209__boxed_468_, v_x_467_);
lean_dec_ref(v_x_467_);
lean_dec_ref(v_x_465_);
return v_res_469_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3(lean_object* v_00_u03b2_470_, lean_object* v_x_471_, size_t v_x_472_, size_t v_x_473_, lean_object* v_x_474_, lean_object* v_x_475_){
_start:
{
lean_object* v___x_476_; 
v___x_476_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___redArg(v_x_471_, v_x_472_, v_x_473_, v_x_474_, v_x_475_);
return v___x_476_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3___boxed(lean_object* v_00_u03b2_477_, lean_object* v_x_478_, lean_object* v_x_479_, lean_object* v_x_480_, lean_object* v_x_481_, lean_object* v_x_482_){
_start:
{
size_t v_x_10220__boxed_483_; size_t v_x_10221__boxed_484_; lean_object* v_res_485_; 
v_x_10220__boxed_483_ = lean_unbox_usize(v_x_479_);
lean_dec(v_x_479_);
v_x_10221__boxed_484_ = lean_unbox_usize(v_x_480_);
lean_dec(v_x_480_);
v_res_485_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3(v_00_u03b2_477_, v_x_478_, v_x_10220__boxed_483_, v_x_10221__boxed_484_, v_x_481_, v_x_482_);
return v_res_485_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_486_, lean_object* v_keys_487_, lean_object* v_vals_488_, lean_object* v_heq_489_, lean_object* v_k_490_, lean_object* v_miss_491_, size_t v_i_492_){
_start:
{
lean_object* v___x_493_; 
v___x_493_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1_spec__2___redArg(v_keys_487_, v_vals_488_, v_k_490_, v_miss_491_, v_i_492_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_494_, lean_object* v_keys_495_, lean_object* v_vals_496_, lean_object* v_heq_497_, lean_object* v_k_498_, lean_object* v_miss_499_, lean_object* v_i_500_){
_start:
{
size_t v_i_boxed_501_; lean_object* v_res_502_; 
v_i_boxed_501_ = lean_unbox_usize(v_i_500_);
lean_dec(v_i_500_);
v_res_502_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__1_spec__1_spec__2(v_00_u03b2_494_, v_keys_495_, v_vals_496_, v_heq_497_, v_k_498_, v_miss_499_, v_i_boxed_501_);
lean_dec(v_miss_499_);
lean_dec_ref(v_k_498_);
lean_dec_ref(v_vals_496_);
lean_dec_ref(v_keys_495_);
return v_res_502_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_503_, lean_object* v_n_504_, lean_object* v_k_505_, lean_object* v_v_506_){
_start:
{
lean_object* v___x_507_; 
v___x_507_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__5___redArg(v_n_504_, v_k_505_, v_v_506_);
return v___x_507_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__6(lean_object* v_00_u03b2_508_, size_t v_depth_509_, lean_object* v_keys_510_, lean_object* v_vals_511_, lean_object* v_heq_512_, lean_object* v_i_513_, lean_object* v_entries_514_){
_start:
{
lean_object* v___x_515_; 
v___x_515_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__6___redArg(v_depth_509_, v_keys_510_, v_vals_511_, v_i_513_, v_entries_514_);
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__6___boxed(lean_object* v_00_u03b2_516_, lean_object* v_depth_517_, lean_object* v_keys_518_, lean_object* v_vals_519_, lean_object* v_heq_520_, lean_object* v_i_521_, lean_object* v_entries_522_){
_start:
{
size_t v_depth_boxed_523_; lean_object* v_res_524_; 
v_depth_boxed_523_ = lean_unbox_usize(v_depth_517_);
lean_dec(v_depth_517_);
v_res_524_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__6(v_00_u03b2_516_, v_depth_boxed_523_, v_keys_518_, v_vals_519_, v_heq_520_, v_i_521_, v_entries_522_);
lean_dec_ref(v_vals_519_);
lean_dec_ref(v_keys_518_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__5_spec__6(lean_object* v_00_u03b2_525_, lean_object* v_x_526_, lean_object* v_x_527_, lean_object* v_x_528_, lean_object* v_x_529_){
_start:
{
lean_object* v___x_530_; 
v___x_530_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2_spec__3_spec__5_spec__6___redArg(v_x_526_, v_x_527_, v_x_528_, v_x_529_);
return v___x_530_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Grind_mkInjEq_spec__0___redArg(lean_object* v_f_531_, lean_object* v_a_532_, lean_object* v___y_533_, lean_object* v___y_534_, lean_object* v___y_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_){
_start:
{
lean_object* v___y_541_; lean_object* v___x_545_; uint8_t v_debug_546_; 
v___x_545_ = lean_st_ref_get(v___y_534_);
v_debug_546_ = lean_ctor_get_uint8(v___x_545_, sizeof(void*)*13);
lean_dec(v___x_545_);
if (v_debug_546_ == 0)
{
v___y_541_ = v___y_534_;
goto v___jp_540_;
}
else
{
lean_object* v___y_547_; uint8_t v___y_548_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_531_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_);
v___y_547_ = _res.v0;
v___y_548_ = _res.v1;
}
if (v___y_548_ == 0)
{
lean_object* v___y_549_; uint8_t v___y_550_; 
lean_dec(v___y_547_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_);
v___y_549_ = _res.v0;
v___y_550_ = _res.v1;
}
if (v___y_550_ == 0)
{
lean_dec(v___y_549_);
v___y_541_ = v___y_534_;
goto v___jp_540_;
}
else
{
uint8_t v_tag_551_; 
lean_dec_ref(v_a_532_);
lean_dec_ref(v_f_531_);
v_tag_551_ = 1;
struct lean_results_1 _res = {v___y_549_, v_tag_551_};
return _res;
}
}
else
{
uint8_t v_tag_552_; 
lean_dec_ref(v_a_532_);
lean_dec_ref(v_f_531_);
v_tag_552_ = 1;
struct lean_results_1 _res = {v___y_547_, v_tag_552_};
return _res;
}
}
v___jp_540_:
{
lean_object* v___x_542_; 
v___x_542_ = l_Lean_Expr_app___override(v_f_531_, v_a_532_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_542_, v___y_541_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Grind_mkInjEq_spec__0___redArg___boxed(lean_object* v_f_553_, lean_object* v_a_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_){
_start:
{
lean_object* v_res_562_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Grind_mkInjEq_spec__0___redArg(v_f_553_, v_a_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_);
v_res_562_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_562_, 0, _res.v0);
}
lean_dec(v___y_560_);
lean_dec_ref(v___y_559_);
lean_dec(v___y_558_);
lean_dec_ref(v___y_557_);
lean_dec(v___y_556_);
lean_dec_ref(v___y_555_);
return v_res_562_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Grind_mkInjEq_spec__0(lean_object* v_f_563_, lean_object* v_a_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Grind_mkInjEq_spec__0___redArg(v_f_563_, v_a_564_, v___y_569_, v___y_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Grind_mkInjEq_spec__0___boxed(lean_object* v_f_578_, lean_object* v_a_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_){
_start:
{
lean_object* v_res_591_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Grind_mkInjEq_spec__0(v_f_578_, v_a_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_);
v_res_591_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_591_, 0, _res.v0);
}
lean_dec(v___y_589_);
lean_dec_ref(v___y_588_);
lean_dec(v___y_587_);
lean_dec_ref(v___y_586_);
lean_dec(v___y_585_);
lean_dec_ref(v___y_584_);
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v___y_581_);
lean_dec(v___y_580_);
return v_res_591_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1_spec__1(lean_object* v_msgData_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_){
_start:
{
lean_object* v___x_598_; lean_object* v_env_599_; uint8_t v___x_600_; lean_object* v_env_601_; lean_object* v___x_602_; lean_object* v_toCold_603_; lean_object* v_mctx_604_; lean_object* v_lctx_605_; lean_object* v_options_606_; lean_object* v___x_607_; lean_object* v___x_608_; uint8_t v_tag_609_; 
v___x_598_ = lean_st_ref_get(v___y_596_);
v_env_599_ = lean_ctor_get(v___x_598_, 0);
lean_inc_ref(v_env_599_);
lean_dec(v___x_598_);
v___x_600_ = 0;
v_env_601_ = l_Lean_Environment_setRecordingDeps(v_env_599_, v___x_600_);
v___x_602_ = lean_st_ref_get(v___y_594_);
v_toCold_603_ = lean_ctor_get(v___y_595_, 0);
v_mctx_604_ = lean_ctor_get(v___x_602_, 0);
lean_inc_ref(v_mctx_604_);
lean_dec(v___x_602_);
v_lctx_605_ = lean_ctor_get(v___y_593_, 2);
v_options_606_ = lean_ctor_get(v_toCold_603_, 2);
lean_inc_ref(v_options_606_);
lean_inc_ref(v_lctx_605_);
v___x_607_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_607_, 0, v_env_601_);
lean_ctor_set(v___x_607_, 1, v_mctx_604_);
lean_ctor_set(v___x_607_, 2, v_lctx_605_);
lean_ctor_set(v___x_607_, 3, v_options_606_);
v___x_608_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_608_, 0, v___x_607_);
lean_ctor_set(v___x_608_, 1, v_msgData_592_);
v_tag_609_ = 0;
struct lean_results_1 _res = {v___x_608_, v_tag_609_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1_spec__1___boxed(lean_object* v_msgData_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_){
_start:
{
lean_object* v_res_616_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1_spec__1(v_msgData_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_);
v_res_616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_616_, 0, _res.v0);
}
lean_dec(v___y_614_);
lean_dec_ref(v___y_613_);
lean_dec(v___y_612_);
lean_dec_ref(v___y_611_);
return v_res_616_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___redArg(lean_object* v_cls_620_, lean_object* v_msg_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_){
_start:
{
lean_object* v_ref_627_; lean_object* v___y_628_; uint8_t v___y_629_; lean_object* v___x_630_; lean_object* v_traceState_631_; lean_object* v_env_632_; lean_object* v_nextMacroScope_633_; lean_object* v_ngen_634_; lean_object* v_auxDeclNGen_635_; lean_object* v_cache_636_; lean_object* v_recordedDeps_637_; lean_object* v_messages_638_; lean_object* v_infoState_639_; lean_object* v_snapshotTasks_640_; lean_object* v___x_642_; uint8_t v_isShared_643_; uint8_t v_isSharedCheck_668_; 
v_ref_627_ = lean_ctor_get(v___y_624_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1_spec__1(v_msg_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_);
v___y_628_ = _res.v0;
v___y_629_ = _res.v1;
}
v___x_630_ = lean_st_ref_take(v___y_625_);
v_traceState_631_ = lean_ctor_get(v___x_630_, 4);
v_env_632_ = lean_ctor_get(v___x_630_, 0);
v_nextMacroScope_633_ = lean_ctor_get(v___x_630_, 1);
v_ngen_634_ = lean_ctor_get(v___x_630_, 2);
v_auxDeclNGen_635_ = lean_ctor_get(v___x_630_, 3);
v_cache_636_ = lean_ctor_get(v___x_630_, 5);
v_recordedDeps_637_ = lean_ctor_get(v___x_630_, 6);
v_messages_638_ = lean_ctor_get(v___x_630_, 7);
v_infoState_639_ = lean_ctor_get(v___x_630_, 8);
v_snapshotTasks_640_ = lean_ctor_get(v___x_630_, 9);
v_isSharedCheck_668_ = !lean_is_exclusive(v___x_630_);
if (v_isSharedCheck_668_ == 0)
{
v___x_642_ = v___x_630_;
v_isShared_643_ = v_isSharedCheck_668_;
goto v_resetjp_641_;
}
else
{
lean_inc(v_snapshotTasks_640_);
lean_inc(v_infoState_639_);
lean_inc(v_messages_638_);
lean_inc(v_recordedDeps_637_);
lean_inc(v_cache_636_);
lean_inc(v_traceState_631_);
lean_inc(v_auxDeclNGen_635_);
lean_inc(v_ngen_634_);
lean_inc(v_nextMacroScope_633_);
lean_inc(v_env_632_);
lean_dec(v___x_630_);
v___x_642_ = lean_box(0);
v_isShared_643_ = v_isSharedCheck_668_;
goto v_resetjp_641_;
}
v_resetjp_641_:
{
uint64_t v_tid_644_; lean_object* v_traces_645_; lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_667_; 
v_tid_644_ = lean_ctor_get_uint64(v_traceState_631_, sizeof(void*)*1);
v_traces_645_ = lean_ctor_get(v_traceState_631_, 0);
v_isSharedCheck_667_ = !lean_is_exclusive(v_traceState_631_);
if (v_isSharedCheck_667_ == 0)
{
v___x_647_ = v_traceState_631_;
v_isShared_648_ = v_isSharedCheck_667_;
goto v_resetjp_646_;
}
else
{
lean_inc(v_traces_645_);
lean_dec(v_traceState_631_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_667_;
goto v_resetjp_646_;
}
v_resetjp_646_:
{
lean_object* v___x_649_; lean_object* v___x_650_; double v___x_651_; uint8_t v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_660_; 
v___x_649_ = lean_box(0);
v___x_650_ = lean_box(0);
v___x_651_ = lean_float_of_bits(0ULL);
v___x_652_ = 0;
v___x_653_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___redArg___closed__0));
v___x_654_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_654_, 0, v_cls_620_);
lean_ctor_set(v___x_654_, 1, v___x_650_);
lean_ctor_set(v___x_654_, 2, v___x_653_);
lean_ctor_set_float(v___x_654_, sizeof(void*)*3, v___x_651_);
lean_ctor_set_float(v___x_654_, sizeof(void*)*3 + 8, v___x_651_);
lean_ctor_set_uint8(v___x_654_, sizeof(void*)*3 + 16, v___x_652_);
v___x_655_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___redArg___closed__1));
v___x_656_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_656_, 0, v___x_654_);
lean_ctor_set(v___x_656_, 1, v___y_628_);
lean_ctor_set(v___x_656_, 2, v___x_655_);
lean_inc(v_ref_627_);
v___x_657_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_657_, 0, v_ref_627_);
lean_ctor_set(v___x_657_, 1, v___x_656_);
v___x_658_ = l_Lean_PersistentArray_push___redArg(v_traces_645_, v___x_657_);
if (v_isShared_648_ == 0)
{
lean_ctor_set(v___x_647_, 0, v___x_658_);
v___x_660_ = v___x_647_;
goto v_reusejp_659_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v___x_658_);
lean_ctor_set_uint64(v_reuseFailAlloc_666_, sizeof(void*)*1, v_tid_644_);
v___x_660_ = v_reuseFailAlloc_666_;
goto v_reusejp_659_;
}
v_reusejp_659_:
{
lean_object* v___x_662_; 
if (v_isShared_643_ == 0)
{
lean_ctor_set(v___x_642_, 4, v___x_660_);
v___x_662_ = v___x_642_;
goto v_reusejp_661_;
}
else
{
lean_object* v_reuseFailAlloc_665_; 
v_reuseFailAlloc_665_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_665_, 0, v_env_632_);
lean_ctor_set(v_reuseFailAlloc_665_, 1, v_nextMacroScope_633_);
lean_ctor_set(v_reuseFailAlloc_665_, 2, v_ngen_634_);
lean_ctor_set(v_reuseFailAlloc_665_, 3, v_auxDeclNGen_635_);
lean_ctor_set(v_reuseFailAlloc_665_, 4, v___x_660_);
lean_ctor_set(v_reuseFailAlloc_665_, 5, v_cache_636_);
lean_ctor_set(v_reuseFailAlloc_665_, 6, v_recordedDeps_637_);
lean_ctor_set(v_reuseFailAlloc_665_, 7, v_messages_638_);
lean_ctor_set(v_reuseFailAlloc_665_, 8, v_infoState_639_);
lean_ctor_set(v_reuseFailAlloc_665_, 9, v_snapshotTasks_640_);
v___x_662_ = v_reuseFailAlloc_665_;
goto v_reusejp_661_;
}
v_reusejp_661_:
{
lean_object* v___x_663_; uint8_t v_tag_664_; 
v___x_663_ = lean_st_ref_put(v___y_625_, v___x_662_);
v_tag_664_ = 0;
struct lean_results_1 _res = {v___x_649_, v_tag_664_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___redArg___boxed(lean_object* v_cls_669_, lean_object* v_msg_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_){
_start:
{
lean_object* v_res_676_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___redArg(v_cls_669_, v_msg_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_);
v_res_676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_676_, 0, _res.v0);
}
lean_dec(v___y_674_);
lean_dec_ref(v___y_673_);
lean_dec(v___y_672_);
lean_dec_ref(v___y_671_);
return v_res_676_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mkInjEq___closed__6(void){
_start:
{
lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; 
v___x_687_ = ((lean_object*)(l_Lean_Meta_Grind_mkInjEq___closed__3));
v___x_688_ = ((lean_object*)(l_Lean_Meta_Grind_mkInjEq___closed__5));
v___x_689_ = l_Lean_Name_append(v___x_688_, v___x_687_);
return v___x_689_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_mkInjEq___closed__8(void){
_start:
{
lean_object* v___x_691_; lean_object* v___x_692_; 
v___x_691_ = ((lean_object*)(l_Lean_Meta_Grind_mkInjEq___closed__7));
v___x_692_ = l_Lean_stringToMessageData(v___x_691_);
return v___x_692_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkInjEq(lean_object* v_e_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_, lean_object* v_a_701_, lean_object* v_a_702_, lean_object* v_a_703_){
_start:
{
if (lean_ptr_tag(v_e_693_) == 5)
{
lean_object* v_fn_705_; lean_object* v_arg_706_; lean_object* v___y_707_; uint8_t v___y_708_; 
v_fn_705_ = lean_ctor_get(v_e_693_, 0);
v_arg_706_ = lean_ctor_get(v_e_693_, 1);
lean_inc_ref_n(v_arg_706_, 2);
lean_inc_ref(v_fn_705_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f(v_fn_705_, v_arg_706_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_, v_a_703_);
v___y_707_ = _res.v0;
v___y_708_ = _res.v1;
}
if (v___y_708_ == 0)
{
if (lean_obj_tag(v___y_707_) == 1)
{
lean_object* v_val_709_; lean_object* v_fst_710_; lean_object* v_snd_711_; lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_750_; 
v_val_709_ = lean_ctor_get(v___y_707_, 0);
lean_inc(v_val_709_);
lean_dec_ref_known(v___y_707_, 1);
v_fst_710_ = lean_ctor_get(v_val_709_, 0);
v_snd_711_ = lean_ctor_get(v_val_709_, 1);
v_isSharedCheck_750_ = !lean_is_exclusive(v_val_709_);
if (v_isSharedCheck_750_ == 0)
{
v___x_713_ = v_val_709_;
v_isShared_714_ = v_isSharedCheck_750_;
goto v_resetjp_712_;
}
else
{
lean_inc(v_snd_711_);
lean_inc(v_fst_710_);
lean_dec(v_val_709_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_750_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
lean_object* v___y_715_; uint8_t v___y_716_; 
lean_inc_ref(v_e_693_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00Lean_Meta_Grind_mkInjEq_spec__0___redArg(v_fst_710_, v_e_693_, v_a_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_, v_a_703_);
v___y_715_ = _res.v0;
v___y_716_ = _res.v1;
}
if (v___y_716_ == 0)
{
lean_object* v___y_718_; lean_object* v___y_719_; lean_object* v___y_720_; lean_object* v___y_721_; lean_object* v___y_722_; lean_object* v___y_723_; lean_object* v___y_728_; uint8_t v___y_729_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_693_, v_a_694_);
v___y_728_ = _res.v0;
v___y_729_ = _res.v1;
}
lean_dec_ref_known(v_e_693_, 2);
if (v___y_729_ == 0)
{
lean_object* v___x_730_; lean_object* v___x_731_; 
v___x_730_ = lean_box(0);
lean_inc(v___y_715_);
v___x_731_ = lean_grind_internalize(v___y_715_, v___y_728_, v___x_730_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_, v_a_699_, v_a_700_, v_a_701_, v_a_702_, v_a_703_);
if (lean_ptr_tag(v___x_731_) == 0)
{
lean_object* v_toCold_732_; lean_object* v_options_733_; uint8_t v_hasTrace_734_; 
lean_dec_ref_known(v___x_731_, 1);
v_toCold_732_ = lean_ctor_get(v_a_702_, 0);
v_options_733_ = lean_ctor_get(v_toCold_732_, 2);
v_hasTrace_734_ = lean_ctor_get_uint8(v_options_733_, sizeof(void*)*1);
if (v_hasTrace_734_ == 0)
{
lean_del_object(v___x_713_);
v___y_718_ = v_a_694_;
v___y_719_ = v_a_696_;
v___y_720_ = v_a_700_;
v___y_721_ = v_a_701_;
v___y_722_ = v_a_702_;
v___y_723_ = v_a_703_;
goto v___jp_717_;
}
else
{
lean_object* v_inheritedTraceOptions_735_; lean_object* v___x_736_; lean_object* v___x_737_; uint8_t v___x_738_; 
v_inheritedTraceOptions_735_ = lean_ctor_get(v_toCold_732_, 11);
v___x_736_ = ((lean_object*)(l_Lean_Meta_Grind_mkInjEq___closed__3));
v___x_737_ = lean_obj_once(&l_Lean_Meta_Grind_mkInjEq___closed__6, &l_Lean_Meta_Grind_mkInjEq___closed__6_once, _init_l_Lean_Meta_Grind_mkInjEq___closed__6);
v___x_738_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_735_, v_options_733_, v___x_737_);
if (v___x_738_ == 0)
{
lean_del_object(v___x_713_);
v___y_718_ = v_a_694_;
v___y_719_ = v_a_696_;
v___y_720_ = v_a_700_;
v___y_721_ = v_a_701_;
v___y_722_ = v_a_702_;
v___y_723_ = v_a_703_;
goto v___jp_717_;
}
else
{
lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_742_; 
lean_inc(v___y_715_);
v___x_739_ = l_Lean_MessageData_ofExpr(v___y_715_);
v___x_740_ = lean_obj_once(&l_Lean_Meta_Grind_mkInjEq___closed__8, &l_Lean_Meta_Grind_mkInjEq___closed__8_once, _init_l_Lean_Meta_Grind_mkInjEq___closed__8);
if (v_isShared_714_ == 0)
{
lean_ctor_set_tag(v___x_713_, 8);
lean_ctor_set(v___x_713_, 1, v___x_740_);
lean_ctor_set(v___x_713_, 0, v___x_739_);
v___x_742_ = v___x_713_;
goto v_reusejp_741_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v___x_739_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v___x_740_);
v___x_742_ = v_reuseFailAlloc_747_;
goto v_reusejp_741_;
}
v_reusejp_741_:
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___y_745_; uint8_t v___y_746_; 
lean_inc_ref(v_arg_706_);
v___x_743_ = l_Lean_MessageData_ofExpr(v_arg_706_);
v___x_744_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_744_, 0, v___x_742_);
lean_ctor_set(v___x_744_, 1, v___x_743_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___redArg(v___x_736_, v___x_744_, v_a_700_, v_a_701_, v_a_702_, v_a_703_);
v___y_745_ = _res.v0;
v___y_746_ = _res.v1;
}
if (v___y_746_ == 0)
{
lean_dec(v___y_745_);
v___y_718_ = v_a_694_;
v___y_719_ = v_a_696_;
v___y_720_ = v_a_700_;
v___y_721_ = v_a_701_;
v___y_722_ = v_a_702_;
v___y_723_ = v_a_703_;
goto v___jp_717_;
}
else
{
lean_dec(v___y_715_);
lean_dec(v_snd_711_);
lean_dec_ref(v_arg_706_);
struct lean_results_1 _res = {v___y_745_, v___y_746_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___y_715_);
lean_del_object(v___x_713_);
lean_dec(v_snd_711_);
lean_dec_ref(v_arg_706_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_731_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_731_);
lean_dec_ref(v___x_731_);
return _res;
}
}
else
{
uint8_t v_tag_748_; 
lean_dec(v___y_715_);
lean_del_object(v___x_713_);
lean_dec(v_snd_711_);
lean_dec_ref(v_arg_706_);
v_tag_748_ = 1;
struct lean_results_1 _res = {v___y_728_, v_tag_748_};
return _res;
}
v___jp_717_:
{
lean_object* v___x_724_; uint8_t v___x_725_; 
lean_inc_ref(v_arg_706_);
v___x_724_ = l_Lean_Expr_app___override(v_snd_711_, v_arg_706_);
v___x_725_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v___y_715_, v_arg_706_, v___x_724_, v___x_725_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_);
}
}
else
{
uint8_t v_tag_749_; 
lean_del_object(v___x_713_);
lean_dec(v_snd_711_);
lean_dec_ref(v_arg_706_);
lean_dec_ref_known(v_e_693_, 2);
v_tag_749_ = 1;
struct lean_results_1 _res = {v___y_715_, v_tag_749_};
return _res;
}
}
}
else
{
lean_object* v___x_751_; uint8_t v_tag_752_; 
lean_dec(v___y_707_);
lean_dec_ref(v_arg_706_);
lean_dec_ref_known(v_e_693_, 2);
v___x_751_ = lean_box(0);
v_tag_752_ = 0;
struct lean_results_1 _res = {v___x_751_, v_tag_752_};
return _res;
}
}
else
{
uint8_t v_tag_753_; 
lean_dec_ref(v_arg_706_);
lean_dec_ref_known(v_e_693_, 2);
v_tag_753_ = 1;
struct lean_results_1 _res = {v___y_707_, v_tag_753_};
return _res;
}
}
else
{
lean_object* v___x_754_; uint8_t v_tag_755_; 
lean_dec_ref(v_e_693_);
v___x_754_ = lean_box(0);
v_tag_755_ = 0;
struct lean_results_1 _res = {v___x_754_, v_tag_755_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkInjEq___boxed(lean_object* v_e_756_, lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_){
_start:
{
lean_object* v_res_768_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkInjEq(v_e_756_, v_a_757_, v_a_758_, v_a_759_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_);
v_res_768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_768_, 0, _res.v0);
}
lean_dec(v_a_766_);
lean_dec_ref(v_a_765_);
lean_dec(v_a_764_);
lean_dec_ref(v_a_763_);
lean_dec(v_a_762_);
lean_dec_ref(v_a_761_);
lean_dec(v_a_760_);
lean_dec_ref(v_a_759_);
lean_dec(v_a_758_);
lean_dec(v_a_757_);
return v_res_768_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1(lean_object* v_cls_769_, lean_object* v_msg_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___redArg(v_cls_769_, v_msg_770_, v___y_777_, v___y_778_, v___y_779_, v___y_780_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1___boxed(lean_object* v_cls_784_, lean_object* v_msg_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_){
_start:
{
lean_object* v_res_797_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_mkInjEq_spec__1(v_cls_784_, v_msg_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_);
v_res_797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_797_, 0, _res.v0);
}
lean_dec(v___y_795_);
lean_dec_ref(v___y_794_);
lean_dec(v___y_793_);
lean_dec_ref(v___y_792_);
lean_dec(v___y_791_);
lean_dec_ref(v___y_790_);
lean_dec(v___y_789_);
lean_dec_ref(v___y_788_);
lean_dec(v___y_787_);
lean_dec(v___y_786_);
return v_res_797_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1_spec__2___redArg(lean_object* v_keys_798_, lean_object* v_vals_799_, lean_object* v_k_800_, lean_object* v_miss_801_, size_t v_i_802_){
_start:
{
size_t v___x_803_; uint8_t v___x_804_; 
v___x_803_ = lean_array_size(v_keys_798_);
v___x_804_ = lean_usize_dec_lt(v_i_802_, v___x_803_);
if (v___x_804_ == 0)
{
lean_inc(v_miss_801_);
return v_miss_801_;
}
else
{
lean_object* v_key_805_; uint8_t v___x_806_; 
v_key_805_ = lean_array_uget_borrowed(v_keys_798_, v_i_802_);
v___x_806_ = l_Lean_instBEqHeadIndex_beq(v_k_800_, v_key_805_);
if (v___x_806_ == 0)
{
size_t v___x_807_; size_t v___x_808_; 
v___x_807_ = ((size_t)1ULL);
v___x_808_ = lean_usize_add(v_i_802_, v___x_807_);
v_i_802_ = v___x_808_;
goto _start;
}
else
{
lean_object* v___x_810_; lean_object* v___x_811_; 
v___x_810_ = lean_array_uget_borrowed(v_vals_799_, v_i_802_);
lean_inc(v___x_810_);
v___x_811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_811_, 0, v___x_810_);
return v___x_811_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_keys_812_, lean_object* v_vals_813_, lean_object* v_k_814_, lean_object* v_miss_815_, lean_object* v_i_816_){
_start:
{
size_t v_i_boxed_817_; lean_object* v_res_818_; 
v_i_boxed_817_ = lean_unbox_usize(v_i_816_);
lean_dec(v_i_816_);
v_res_818_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1_spec__2___redArg(v_keys_812_, v_vals_813_, v_k_814_, v_miss_815_, v_i_boxed_817_);
lean_dec(v_miss_815_);
lean_dec(v_k_814_);
lean_dec_ref(v_vals_813_);
lean_dec_ref(v_keys_812_);
return v_res_818_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1___redArg(lean_object* v_x_819_, size_t v_x_820_, lean_object* v_x_821_){
_start:
{
if (lean_ptr_tag(v_x_819_) == 0)
{
lean_object* v_es_822_; lean_object* v___x_823_; size_t v___x_824_; size_t v___x_825_; lean_object* v_j_826_; lean_object* v___x_827_; 
v_es_822_ = lean_ctor_get(v_x_819_, 0);
v___x_823_ = lean_box(2);
v___x_824_ = ((size_t)31ULL);
v___x_825_ = lean_usize_land(v_x_820_, v___x_824_);
v_j_826_ = lean_usize_to_nat(v___x_825_);
v___x_827_ = lean_array_get_borrowed(v___x_823_, v_es_822_, v_j_826_);
lean_dec(v_j_826_);
switch(lean_obj_tag(v___x_827_))
{
case 0:
{
lean_object* v_key_828_; lean_object* v_val_829_; uint8_t v___x_830_; 
v_key_828_ = lean_ctor_get(v___x_827_, 0);
v_val_829_ = lean_ctor_get(v___x_827_, 1);
v___x_830_ = l_Lean_instBEqHeadIndex_beq(v_x_821_, v_key_828_);
if (v___x_830_ == 0)
{
lean_object* v___x_831_; 
v___x_831_ = lean_box(0);
return v___x_831_;
}
else
{
lean_object* v___x_832_; 
lean_inc(v_val_829_);
v___x_832_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_832_, 0, v_val_829_);
return v___x_832_;
}
}
case 1:
{
lean_object* v_node_833_; size_t v___x_834_; size_t v___x_835_; 
v_node_833_ = lean_ctor_get(v___x_827_, 0);
v___x_834_ = ((size_t)5ULL);
v___x_835_ = lean_usize_shift_right(v_x_820_, v___x_834_);
v_x_819_ = v_node_833_;
v_x_820_ = v___x_835_;
goto _start;
}
case 2:
{
lean_object* v___x_837_; 
v___x_837_ = lean_box(0);
return v___x_837_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_838_; lean_object* v_vs_839_; lean_object* v___x_840_; size_t v_i_841_; lean_object* v___x_842_; 
v_ks_838_ = lean_ctor_get(v_x_819_, 0);
v_vs_839_ = lean_ctor_get(v_x_819_, 1);
v___x_840_ = lean_box(0);
v_i_841_ = ((size_t)0ULL);
v___x_842_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1_spec__2___redArg(v_ks_838_, v_vs_839_, v_x_821_, v___x_840_, v_i_841_);
return v___x_842_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1___redArg___boxed(lean_object* v_x_843_, lean_object* v_x_844_, lean_object* v_x_845_){
_start:
{
size_t v_x_8464__boxed_846_; lean_object* v_res_847_; 
v_x_8464__boxed_846_ = lean_unbox_usize(v_x_844_);
lean_dec(v_x_844_);
v_res_847_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1___redArg(v_x_843_, v_x_8464__boxed_846_, v_x_845_);
lean_dec(v_x_845_);
lean_dec_ref(v_x_843_);
return v_res_847_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1___redArg(lean_object* v_x_848_, lean_object* v_x_849_){
_start:
{
uint64_t v___x_850_; size_t v___x_851_; lean_object* v___x_852_; 
v___x_850_ = l_Lean_HeadIndex_hash(v_x_849_);
v___x_851_ = lean_uint64_to_usize(v___x_850_);
v___x_852_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1___redArg(v_x_848_, v___x_851_, v_x_849_);
return v___x_852_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1___redArg___boxed(lean_object* v_x_853_, lean_object* v_x_854_){
_start:
{
lean_object* v_res_855_; 
v_res_855_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1___redArg(v_x_853_, v_x_854_);
lean_dec(v_x_854_);
lean_dec_ref(v_x_853_);
return v_res_855_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__0___redArg(lean_object* v_f_856_, lean_object* v_as_x27_857_, lean_object* v_b_858_, lean_object* v___y_859_, lean_object* v___y_860_, lean_object* v___y_861_, lean_object* v___y_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_){
_start:
{
if (!lean_is_scalar(v_as_x27_857_))
{
lean_object* v_head_871_; lean_object* v_tail_872_; lean_object* v___x_873_; uint8_t v___x_874_; 
v_head_871_ = lean_ctor_get(v_as_x27_857_, 0);
v_tail_872_ = lean_ctor_get(v_as_x27_857_, 1);
v___x_873_ = lean_box(0);
v___x_874_ = l_Lean_Expr_isApp(v_head_871_);
if (v___x_874_ == 0)
{
v_as_x27_857_ = v_tail_872_;
v_b_858_ = v___x_873_;
goto _start;
}
else
{
lean_object* v___x_877_; size_t v___x_878_; size_t v___x_879_; uint8_t v___x_880_; 
v___x_877_ = l_Lean_Expr_appFn_x21(v_head_871_);
v___x_878_ = lean_ptr_addr(v___x_877_);
lean_dec_ref(v___x_877_);
v___x_879_ = lean_ptr_addr(v_f_856_);
v___x_880_ = lean_usize_dec_eq(v___x_878_, v___x_879_);
if (v___x_880_ == 0)
{
v_as_x27_857_ = v_tail_872_;
v_b_858_ = v___x_873_;
goto _start;
}
else
{
lean_object* v___y_883_; uint8_t v___y_884_; 
lean_inc(v_head_871_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkInjEq(v_head_871_, v___y_859_, v___y_860_, v___y_861_, v___y_862_, v___y_863_, v___y_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_);
v___y_883_ = _res.v0;
v___y_884_ = _res.v1;
}
if (v___y_884_ == 0)
{
lean_dec(v___y_883_);
v_as_x27_857_ = v_tail_872_;
v_b_858_ = v___x_873_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_883_, v___y_884_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_870_; 
v_tag_870_ = 0;
struct lean_results_1 _res = {v_b_858_, v_tag_870_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__0___redArg___boxed(lean_object* v_f_887_, lean_object* v_as_x27_888_, lean_object* v_b_889_, lean_object* v___y_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_){
_start:
{
lean_object* v_res_901_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__0___redArg(v_f_887_, v_as_x27_888_, v_b_889_, v___y_890_, v___y_891_, v___y_892_, v___y_893_, v___y_894_, v___y_895_, v___y_896_, v___y_897_, v___y_898_, v___y_899_);
v_res_901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_901_, 0, _res.v0);
}
lean_dec(v___y_899_);
lean_dec_ref(v___y_898_);
lean_dec(v___y_897_);
lean_dec_ref(v___y_896_);
lean_dec(v___y_895_);
lean_dec_ref(v___y_894_);
lean_dec(v___y_893_);
lean_dec_ref(v___y_892_);
lean_dec(v___y_891_);
lean_dec(v___y_890_);
lean_dec(v_as_x27_888_);
lean_dec_ref(v_f_887_);
return v_res_901_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn(lean_object* v_us_902_, lean_object* v_00_u03b1_903_, lean_object* v_00_u03b2_904_, lean_object* v_f_905_, lean_object* v_h_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_){
_start:
{
lean_object* v___x_918_; lean_object* v_toGoalState_919_; lean_object* v_inj_920_; lean_object* v_mvarId_921_; lean_object* v___x_923_; uint8_t v_isShared_924_; uint8_t v_isSharedCheck_985_; 
v___x_918_ = lean_st_ref_take(v_a_907_);
v_toGoalState_919_ = lean_ctor_get(v___x_918_, 0);
lean_inc_ref(v_toGoalState_919_);
v_inj_920_ = lean_ctor_get(v_toGoalState_919_, 15);
lean_inc_ref(v_inj_920_);
v_mvarId_921_ = lean_ctor_get(v___x_918_, 1);
v_isSharedCheck_985_ = !lean_is_exclusive(v___x_918_);
if (v_isSharedCheck_985_ == 0)
{
lean_object* v_unused_986_; 
v_unused_986_ = lean_ctor_get(v___x_918_, 0);
lean_dec(v_unused_986_);
v___x_923_ = v___x_918_;
v_isShared_924_ = v_isSharedCheck_985_;
goto v_resetjp_922_;
}
else
{
lean_inc(v_mvarId_921_);
lean_dec(v___x_918_);
v___x_923_ = lean_box(0);
v_isShared_924_ = v_isSharedCheck_985_;
goto v_resetjp_922_;
}
v_resetjp_922_:
{
lean_object* v_nextDeclIdx_925_; lean_object* v_enodeMap_926_; lean_object* v_exprs_927_; lean_object* v_parents_928_; lean_object* v_congrTable_929_; lean_object* v_appMap_930_; lean_object* v_indicesFound_931_; lean_object* v_toProcess_932_; lean_object* v_internalizing_933_; uint8_t v_inconsistent_934_; lean_object* v_nextIdx_935_; lean_object* v_newRawFacts_936_; lean_object* v_facts_937_; lean_object* v_extThms_938_; lean_object* v_numExtInstances_939_; lean_object* v_ematch_940_; lean_object* v_split_941_; lean_object* v_clean_942_; lean_object* v_sstates_943_; lean_object* v_goalStack_944_; uint64_t v_introBase_945_; lean_object* v_numIntros_946_; lean_object* v_relevance_947_; lean_object* v___x_949_; uint8_t v_isShared_950_; uint8_t v_isSharedCheck_983_; 
v_nextDeclIdx_925_ = lean_ctor_get(v_toGoalState_919_, 0);
v_enodeMap_926_ = lean_ctor_get(v_toGoalState_919_, 1);
v_exprs_927_ = lean_ctor_get(v_toGoalState_919_, 2);
v_parents_928_ = lean_ctor_get(v_toGoalState_919_, 3);
v_congrTable_929_ = lean_ctor_get(v_toGoalState_919_, 4);
v_appMap_930_ = lean_ctor_get(v_toGoalState_919_, 5);
v_indicesFound_931_ = lean_ctor_get(v_toGoalState_919_, 6);
v_toProcess_932_ = lean_ctor_get(v_toGoalState_919_, 7);
v_internalizing_933_ = lean_ctor_get(v_toGoalState_919_, 8);
v_inconsistent_934_ = lean_ctor_get_uint8(v_toGoalState_919_, sizeof(void*)*22 + 8);
v_nextIdx_935_ = lean_ctor_get(v_toGoalState_919_, 9);
v_newRawFacts_936_ = lean_ctor_get(v_toGoalState_919_, 10);
v_facts_937_ = lean_ctor_get(v_toGoalState_919_, 11);
v_extThms_938_ = lean_ctor_get(v_toGoalState_919_, 12);
v_numExtInstances_939_ = lean_ctor_get(v_toGoalState_919_, 13);
v_ematch_940_ = lean_ctor_get(v_toGoalState_919_, 14);
v_split_941_ = lean_ctor_get(v_toGoalState_919_, 16);
v_clean_942_ = lean_ctor_get(v_toGoalState_919_, 17);
v_sstates_943_ = lean_ctor_get(v_toGoalState_919_, 18);
v_goalStack_944_ = lean_ctor_get(v_toGoalState_919_, 19);
v_introBase_945_ = lean_ctor_get_uint64(v_toGoalState_919_, sizeof(void*)*22);
v_numIntros_946_ = lean_ctor_get(v_toGoalState_919_, 20);
v_relevance_947_ = lean_ctor_get(v_toGoalState_919_, 21);
v_isSharedCheck_983_ = !lean_is_exclusive(v_toGoalState_919_);
if (v_isSharedCheck_983_ == 0)
{
lean_object* v_unused_984_; 
v_unused_984_ = lean_ctor_get(v_toGoalState_919_, 15);
lean_dec(v_unused_984_);
v___x_949_ = v_toGoalState_919_;
v_isShared_950_ = v_isSharedCheck_983_;
goto v_resetjp_948_;
}
else
{
lean_inc(v_relevance_947_);
lean_inc(v_numIntros_946_);
lean_inc(v_goalStack_944_);
lean_inc(v_sstates_943_);
lean_inc(v_clean_942_);
lean_inc(v_split_941_);
lean_inc(v_ematch_940_);
lean_inc(v_numExtInstances_939_);
lean_inc(v_extThms_938_);
lean_inc(v_facts_937_);
lean_inc(v_newRawFacts_936_);
lean_inc(v_nextIdx_935_);
lean_inc(v_internalizing_933_);
lean_inc(v_toProcess_932_);
lean_inc(v_indicesFound_931_);
lean_inc(v_appMap_930_);
lean_inc(v_congrTable_929_);
lean_inc(v_parents_928_);
lean_inc(v_exprs_927_);
lean_inc(v_enodeMap_926_);
lean_inc(v_nextDeclIdx_925_);
lean_dec(v_toGoalState_919_);
v___x_949_ = lean_box(0);
v_isShared_950_ = v_isSharedCheck_983_;
goto v_resetjp_948_;
}
v_resetjp_948_:
{
lean_object* v_thms_951_; lean_object* v_fns_952_; lean_object* v___x_954_; uint8_t v_isShared_955_; uint8_t v_isSharedCheck_982_; 
v_thms_951_ = lean_ctor_get(v_inj_920_, 0);
v_fns_952_ = lean_ctor_get(v_inj_920_, 1);
v_isSharedCheck_982_ = !lean_is_exclusive(v_inj_920_);
if (v_isSharedCheck_982_ == 0)
{
v___x_954_ = v_inj_920_;
v_isShared_955_ = v_isSharedCheck_982_;
goto v_resetjp_953_;
}
else
{
lean_inc(v_fns_952_);
lean_inc(v_thms_951_);
lean_dec(v_inj_920_);
v___x_954_ = lean_box(0);
v_isShared_955_ = v_isSharedCheck_982_;
goto v_resetjp_953_;
}
v_resetjp_953_:
{
lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_960_; 
v___x_956_ = lean_box(0);
v___x_957_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_957_, 0, v_us_902_);
lean_ctor_set(v___x_957_, 1, v_00_u03b1_903_);
lean_ctor_set(v___x_957_, 2, v_00_u03b2_904_);
lean_ctor_set(v___x_957_, 3, v_h_906_);
lean_ctor_set(v___x_957_, 4, v___x_956_);
lean_inc_ref(v_f_905_);
v___x_958_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_getInvFor_x3f_spec__2___redArg(v_fns_952_, v_f_905_, v___x_957_);
if (v_isShared_955_ == 0)
{
lean_ctor_set(v___x_954_, 1, v___x_958_);
v___x_960_ = v___x_954_;
goto v_reusejp_959_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v_thms_951_);
lean_ctor_set(v_reuseFailAlloc_981_, 1, v___x_958_);
v___x_960_ = v_reuseFailAlloc_981_;
goto v_reusejp_959_;
}
v_reusejp_959_:
{
lean_object* v___x_962_; 
if (v_isShared_950_ == 0)
{
lean_ctor_set(v___x_949_, 15, v___x_960_);
v___x_962_ = v___x_949_;
goto v_reusejp_961_;
}
else
{
lean_object* v_reuseFailAlloc_980_; 
v_reuseFailAlloc_980_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_980_, 0, v_nextDeclIdx_925_);
lean_ctor_set(v_reuseFailAlloc_980_, 1, v_enodeMap_926_);
lean_ctor_set(v_reuseFailAlloc_980_, 2, v_exprs_927_);
lean_ctor_set(v_reuseFailAlloc_980_, 3, v_parents_928_);
lean_ctor_set(v_reuseFailAlloc_980_, 4, v_congrTable_929_);
lean_ctor_set(v_reuseFailAlloc_980_, 5, v_appMap_930_);
lean_ctor_set(v_reuseFailAlloc_980_, 6, v_indicesFound_931_);
lean_ctor_set(v_reuseFailAlloc_980_, 7, v_toProcess_932_);
lean_ctor_set(v_reuseFailAlloc_980_, 8, v_internalizing_933_);
lean_ctor_set(v_reuseFailAlloc_980_, 9, v_nextIdx_935_);
lean_ctor_set(v_reuseFailAlloc_980_, 10, v_newRawFacts_936_);
lean_ctor_set(v_reuseFailAlloc_980_, 11, v_facts_937_);
lean_ctor_set(v_reuseFailAlloc_980_, 12, v_extThms_938_);
lean_ctor_set(v_reuseFailAlloc_980_, 13, v_numExtInstances_939_);
lean_ctor_set(v_reuseFailAlloc_980_, 14, v_ematch_940_);
lean_ctor_set(v_reuseFailAlloc_980_, 15, v___x_960_);
lean_ctor_set(v_reuseFailAlloc_980_, 16, v_split_941_);
lean_ctor_set(v_reuseFailAlloc_980_, 17, v_clean_942_);
lean_ctor_set(v_reuseFailAlloc_980_, 18, v_sstates_943_);
lean_ctor_set(v_reuseFailAlloc_980_, 19, v_goalStack_944_);
lean_ctor_set(v_reuseFailAlloc_980_, 20, v_numIntros_946_);
lean_ctor_set(v_reuseFailAlloc_980_, 21, v_relevance_947_);
lean_ctor_set_uint8(v_reuseFailAlloc_980_, sizeof(void*)*22 + 8, v_inconsistent_934_);
lean_ctor_set_uint64(v_reuseFailAlloc_980_, sizeof(void*)*22, v_introBase_945_);
v___x_962_ = v_reuseFailAlloc_980_;
goto v_reusejp_961_;
}
v_reusejp_961_:
{
lean_object* v___x_964_; 
if (v_isShared_924_ == 0)
{
lean_ctor_set(v___x_923_, 0, v___x_962_);
v___x_964_ = v___x_923_;
goto v_reusejp_963_;
}
else
{
lean_object* v_reuseFailAlloc_979_; 
v_reuseFailAlloc_979_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_979_, 0, v___x_962_);
lean_ctor_set(v_reuseFailAlloc_979_, 1, v_mvarId_921_);
v___x_964_ = v_reuseFailAlloc_979_;
goto v_reusejp_963_;
}
v_reusejp_963_:
{
lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; lean_object* v___y_969_; lean_object* v_toGoalState_974_; lean_object* v_appMap_975_; lean_object* v___x_976_; 
v___x_965_ = lean_st_ref_put(v_a_907_, v___x_964_);
lean_inc_ref(v_f_905_);
v___x_966_ = l_Lean_Expr_toHeadIndex(v_f_905_);
v___x_967_ = lean_st_ref_get(v_a_907_);
v_toGoalState_974_ = lean_ctor_get(v___x_967_, 0);
lean_inc_ref(v_toGoalState_974_);
lean_dec(v___x_967_);
v_appMap_975_ = lean_ctor_get(v_toGoalState_974_, 5);
lean_inc_ref(v_appMap_975_);
lean_dec_ref(v_toGoalState_974_);
v___x_976_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1___redArg(v_appMap_975_, v___x_966_);
lean_dec(v___x_966_);
lean_dec_ref(v_appMap_975_);
if (!lean_is_scalar(v___x_976_))
{
lean_object* v_val_978_; 
v_val_978_ = lean_ctor_get(v___x_976_, 0);
lean_inc(v_val_978_);
lean_dec_ref_known(v___x_976_, 1);
v___y_969_ = v_val_978_;
goto v___jp_968_;
}
else
{
lean_object* v___x_977_; 
v___x_977_ = lean_box(0);
v___y_969_ = v___x_977_;
goto v___jp_968_;
}
v___jp_968_:
{
lean_object* v___x_970_; lean_object* v___y_971_; uint8_t v___y_972_; 
v___x_970_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__0___redArg(v_f_905_, v___y_969_, v___x_970_, v_a_907_, v_a_908_, v_a_909_, v_a_910_, v_a_911_, v_a_912_, v_a_913_, v_a_914_, v_a_915_, v_a_916_);
v___y_971_ = _res.v0;
v___y_972_ = _res.v1;
}
lean_dec(v___y_969_);
lean_dec_ref(v_f_905_);
if (v___y_972_ == 0)
{
uint8_t v_tag_973_; 
lean_dec(v___y_971_);
v_tag_973_ = 0;
struct lean_results_1 _res = {v___x_970_, v_tag_973_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_971_, v___y_972_};
return _res;
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn___boxed(lean_object* v_us_987_, lean_object* v_00_u03b1_988_, lean_object* v_00_u03b2_989_, lean_object* v_f_990_, lean_object* v_h_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_, lean_object* v_a_995_, lean_object* v_a_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_){
_start:
{
lean_object* v_res_1003_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn(v_us_987_, v_00_u03b1_988_, v_00_u03b2_989_, v_f_990_, v_h_991_, v_a_992_, v_a_993_, v_a_994_, v_a_995_, v_a_996_, v_a_997_, v_a_998_, v_a_999_, v_a_1000_, v_a_1001_);
v_res_1003_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1003_, 0, _res.v0);
}
lean_dec(v_a_1001_);
lean_dec_ref(v_a_1000_);
lean_dec(v_a_999_);
lean_dec_ref(v_a_998_);
lean_dec(v_a_997_);
lean_dec_ref(v_a_996_);
lean_dec(v_a_995_);
lean_dec_ref(v_a_994_);
lean_dec(v_a_993_);
lean_dec(v_a_992_);
return v_res_1003_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__0(lean_object* v_f_1004_, lean_object* v_as_1005_, lean_object* v_as_x27_1006_, lean_object* v_b_1007_, lean_object* v_a_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__0___redArg(v_f_1004_, v_as_x27_1006_, v_b_1007_, v___y_1009_, v___y_1010_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__0___boxed(lean_object* v_f_1022_, lean_object* v_as_1023_, lean_object* v_as_x27_1024_, lean_object* v_b_1025_, lean_object* v_a_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_){
_start:
{
lean_object* v_res_1038_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__0(v_f_1022_, v_as_1023_, v_as_x27_1024_, v_b_1025_, v_a_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_);
v_res_1038_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1038_, 0, _res.v0);
}
lean_dec(v___y_1036_);
lean_dec_ref(v___y_1035_);
lean_dec(v___y_1034_);
lean_dec_ref(v___y_1033_);
lean_dec(v___y_1032_);
lean_dec_ref(v___y_1031_);
lean_dec(v___y_1030_);
lean_dec_ref(v___y_1029_);
lean_dec(v___y_1028_);
lean_dec(v___y_1027_);
lean_dec(v_as_x27_1024_);
lean_dec(v_as_1023_);
lean_dec_ref(v_f_1022_);
return v_res_1038_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1(lean_object* v_00_u03b2_1039_, lean_object* v_x_1040_, lean_object* v_x_1041_){
_start:
{
lean_object* v___x_1042_; 
v___x_1042_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1___redArg(v_x_1040_, v_x_1041_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1___boxed(lean_object* v_00_u03b2_1043_, lean_object* v_x_1044_, lean_object* v_x_1045_){
_start:
{
lean_object* v_res_1046_; 
v_res_1046_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1(v_00_u03b2_1043_, v_x_1044_, v_x_1045_);
lean_dec(v_x_1045_);
lean_dec_ref(v_x_1044_);
return v_res_1046_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1(lean_object* v_00_u03b2_1047_, lean_object* v_x_1048_, size_t v_x_1049_, lean_object* v_x_1050_){
_start:
{
lean_object* v___x_1051_; 
v___x_1051_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1___redArg(v_x_1048_, v_x_1049_, v_x_1050_);
return v___x_1051_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1___boxed(lean_object* v_00_u03b2_1052_, lean_object* v_x_1053_, lean_object* v_x_1054_, lean_object* v_x_1055_){
_start:
{
size_t v_x_8733__boxed_1056_; lean_object* v_res_1057_; 
v_x_8733__boxed_1056_ = lean_unbox_usize(v_x_1054_);
lean_dec(v_x_1054_);
v_res_1057_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1(v_00_u03b2_1052_, v_x_1053_, v_x_8733__boxed_1056_, v_x_1055_);
lean_dec(v_x_1055_);
lean_dec_ref(v_x_1053_);
return v_res_1057_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_1058_, lean_object* v_keys_1059_, lean_object* v_vals_1060_, lean_object* v_heq_1061_, lean_object* v_k_1062_, lean_object* v_miss_1063_, size_t v_i_1064_){
_start:
{
lean_object* v___x_1065_; 
v___x_1065_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1_spec__2___redArg(v_keys_1059_, v_vals_1060_, v_k_1062_, v_miss_1063_, v_i_1064_);
return v___x_1065_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1066_, lean_object* v_keys_1067_, lean_object* v_vals_1068_, lean_object* v_heq_1069_, lean_object* v_k_1070_, lean_object* v_miss_1071_, lean_object* v_i_1072_){
_start:
{
size_t v_i_boxed_1073_; lean_object* v_res_1074_; 
v_i_boxed_1073_ = lean_unbox_usize(v_i_1072_);
lean_dec(v_i_1072_);
v_res_1074_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn_spec__1_spec__1_spec__2(v_00_u03b2_1066_, v_keys_1067_, v_vals_1068_, v_heq_1069_, v_k_1070_, v_miss_1071_, v_i_boxed_1073_);
lean_dec(v_miss_1071_);
lean_dec(v_k_1070_);
lean_dec_ref(v_vals_1068_);
lean_dec_ref(v_keys_1067_);
return v_res_1074_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj(lean_object* v_e_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_){
_start:
{
lean_object* v___x_1095_; uint8_t v___x_1096_; 
v___x_1095_ = l_Lean_Expr_cleanupAnnotations(v_e_1080_);
v___x_1096_ = l_Lean_Expr_isApp(v___x_1095_);
if (v___x_1096_ == 0)
{
lean_dec_ref(v___x_1095_);
lean_dec_ref(v_e_1080_);
goto v___jp_1092_;
}
else
{
lean_object* v___x_1097_; uint8_t v___x_1098_; 
v___x_1097_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1095_);
v___x_1098_ = l_Lean_Expr_isApp(v___x_1097_);
if (v___x_1098_ == 0)
{
lean_dec_ref(v___x_1097_);
lean_dec_ref(v___x_1095_);
lean_dec_ref(v_e_1080_);
goto v___jp_1092_;
}
else
{
lean_object* v___x_1099_; uint8_t v___x_1100_; 
v___x_1099_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1097_);
v___x_1100_ = l_Lean_Expr_isApp(v___x_1099_);
if (v___x_1100_ == 0)
{
lean_dec_ref(v___x_1099_);
lean_dec_ref(v___x_1097_);
lean_dec_ref(v___x_1095_);
lean_dec_ref(v_e_1080_);
goto v___jp_1092_;
}
else
{
lean_object* v___x_1101_; lean_object* v___x_1102_; uint8_t v___x_1103_; 
v___x_1101_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1099_);
v___x_1102_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___closed__2));
v___x_1103_ = l_Lean_Expr_isConstOf(v___x_1101_, v___x_1102_);
if (v___x_1103_ == 0)
{
lean_dec_ref(v___x_1101_);
lean_dec_ref(v___x_1099_);
lean_dec_ref(v___x_1097_);
lean_dec_ref(v___x_1095_);
lean_dec_ref(v_e_1080_);
goto v___jp_1092_;
}
else
{
lean_object* v_arg_1104_; lean_object* v_arg_1105_; lean_object* v_arg_1106_; lean_object* v_f_1108_; lean_object* v___y_1109_; lean_object* v___y_1110_; lean_object* v___y_1111_; lean_object* v___y_1112_; lean_object* v___y_1113_; lean_object* v___y_1114_; lean_object* v___y_1115_; lean_object* v___y_1116_; lean_object* v___y_1117_; lean_object* v___y_1118_; lean_object* v___y_1126_; uint8_t v___y_1127_; 
v_arg_1104_ = lean_ctor_get(v___x_1095_, 1);
lean_inc_ref(v_arg_1104_);
lean_dec_ref(v___x_1095_);
v_arg_1105_ = lean_ctor_get(v___x_1097_, 1);
lean_inc_ref(v_arg_1105_);
lean_dec_ref(v___x_1097_);
v_arg_1106_ = lean_ctor_get(v___x_1099_, 1);
lean_inc_ref(v_arg_1106_);
lean_dec_ref(v___x_1099_);
lean_inc_ref(v_e_1080_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_1080_, v_a_1081_, v_a_1085_, v_a_1087_, v_a_1088_, v_a_1089_, v_a_1090_);
v___y_1126_ = _res.v0;
v___y_1127_ = _res.v1;
}
if (v___y_1127_ == 0)
{
uint8_t v___x_1128_; 
v___x_1128_ = lean_unbox(v___y_1126_);
lean_dec(v___y_1126_);
if (v___x_1128_ == 0)
{
lean_object* v___x_1129_; uint8_t v_tag_1130_; 
lean_dec_ref(v_arg_1106_);
lean_dec_ref(v_arg_1105_);
lean_dec_ref(v_arg_1104_);
lean_dec_ref(v___x_1101_);
lean_dec_ref(v_e_1080_);
v___x_1129_ = lean_box(0);
v_tag_1130_ = 0;
struct lean_results_1 _res = {v___x_1129_, v_tag_1130_};
return _res;
}
else
{
lean_object* v___x_1131_; size_t v___x_1132_; size_t v___x_1133_; uint8_t v___x_1134_; 
lean_inc_ref(v_arg_1104_);
v___x_1131_ = l_Lean_Expr_eta(v_arg_1104_);
v___x_1132_ = lean_ptr_addr(v_arg_1104_);
v___x_1133_ = lean_ptr_addr(v___x_1131_);
v___x_1134_ = lean_usize_dec_eq(v___x_1132_, v___x_1133_);
if (v___x_1134_ == 0)
{
lean_object* v___y_1135_; uint8_t v___y_1136_; 
lean_dec_ref(v_arg_1104_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_preprocessLight___redArg(v___x_1131_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_, v_a_1088_, v_a_1089_, v_a_1090_);
v___y_1135_ = _res.v0;
v___y_1136_ = _res.v1;
}
if (v___y_1136_ == 0)
{
lean_object* v___y_1137_; uint8_t v___y_1138_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_1080_, v_a_1081_);
v___y_1137_ = _res.v0;
v___y_1138_ = _res.v1;
}
if (v___y_1138_ == 0)
{
lean_object* v___x_1139_; lean_object* v___x_1140_; 
v___x_1139_ = lean_box(0);
lean_inc(v___y_1135_);
v___x_1140_ = lean_grind_internalize(v___y_1135_, v___y_1137_, v___x_1139_, v_a_1081_, v_a_1082_, v_a_1083_, v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_, v_a_1088_, v_a_1089_, v_a_1090_);
if (lean_ptr_tag(v___x_1140_) == 0)
{
lean_dec_ref_known(v___x_1140_, 1);
v_f_1108_ = v___y_1135_;
v___y_1109_ = v_a_1081_;
v___y_1110_ = v_a_1082_;
v___y_1111_ = v_a_1083_;
v___y_1112_ = v_a_1084_;
v___y_1113_ = v_a_1085_;
v___y_1114_ = v_a_1086_;
v___y_1115_ = v_a_1087_;
v___y_1116_ = v_a_1088_;
v___y_1117_ = v_a_1089_;
v___y_1118_ = v_a_1090_;
goto v___jp_1107_;
}
else
{
lean_dec(v___y_1135_);
lean_dec_ref(v_arg_1106_);
lean_dec_ref(v_arg_1105_);
lean_dec_ref(v___x_1101_);
lean_dec_ref(v_e_1080_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1140_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1140_);
lean_dec_ref(v___x_1140_);
return _res;
}
}
else
{
uint8_t v_tag_1141_; 
lean_dec(v___y_1135_);
lean_dec_ref(v_arg_1106_);
lean_dec_ref(v_arg_1105_);
lean_dec_ref(v___x_1101_);
lean_dec_ref(v_e_1080_);
v_tag_1141_ = 1;
struct lean_results_1 _res = {v___y_1137_, v_tag_1141_};
return _res;
}
}
else
{
uint8_t v_tag_1142_; 
lean_dec_ref(v_arg_1106_);
lean_dec_ref(v_arg_1105_);
lean_dec_ref(v___x_1101_);
lean_dec_ref(v_e_1080_);
v_tag_1142_ = 1;
struct lean_results_1 _res = {v___y_1135_, v_tag_1142_};
return _res;
}
}
else
{
lean_dec_ref(v___x_1131_);
v_f_1108_ = v_arg_1104_;
v___y_1109_ = v_a_1081_;
v___y_1110_ = v_a_1082_;
v___y_1111_ = v_a_1083_;
v___y_1112_ = v_a_1084_;
v___y_1113_ = v_a_1085_;
v___y_1114_ = v_a_1086_;
v___y_1115_ = v_a_1087_;
v___y_1116_ = v_a_1088_;
v___y_1117_ = v_a_1089_;
v___y_1118_ = v_a_1090_;
goto v___jp_1107_;
}
}
}
else
{
uint8_t v_tag_1143_; 
lean_dec_ref(v_arg_1106_);
lean_dec_ref(v_arg_1105_);
lean_dec_ref(v_arg_1104_);
lean_dec_ref(v___x_1101_);
lean_dec_ref(v_e_1080_);
v_tag_1143_ = 1;
struct lean_results_1 _res = {v___y_1126_, v_tag_1143_};
return _res;
}
v___jp_1107_:
{
lean_object* v___y_1119_; uint8_t v___y_1120_; 
lean_inc_ref(v_e_1080_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_e_1080_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_);
v___y_1119_ = _res.v0;
v___y_1120_ = _res.v1;
}
if (v___y_1120_ == 0)
{
lean_object* v___x_1121_; lean_object* v___x_1122_; 
v___x_1121_ = l_Lean_Expr_constLevels_x21(v___x_1101_);
lean_dec_ref(v___x_1101_);
v___x_1122_ = l_Lean_Meta_mkOfEqTrueCore(v_e_1080_, v___y_1119_);
return l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_initInjFn(v___x_1121_, v_arg_1106_, v_arg_1105_, v_f_1108_, v___x_1122_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_);
}
else
{
uint8_t v_tag_1125_; 
lean_dec_ref(v_f_1108_);
lean_dec_ref(v_arg_1106_);
lean_dec_ref(v_arg_1105_);
lean_dec_ref(v___x_1101_);
lean_dec_ref(v_e_1080_);
v_tag_1125_ = 1;
struct lean_results_1 _res = {v___y_1119_, v_tag_1125_};
return _res;
}
}
}
}
}
}
v___jp_1092_:
{
lean_object* v___x_1093_; uint8_t v_tag_1094_; 
v___x_1093_ = lean_box(0);
v_tag_1094_ = 0;
struct lean_results_1 _res = {v___x_1093_, v_tag_1094_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___boxed(lean_object* v_e_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_){
_start:
{
lean_object* v_res_1156_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj(v_e_1144_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_, v_a_1149_, v_a_1150_, v_a_1151_, v_a_1152_, v_a_1153_, v_a_1154_);
v_res_1156_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1156_, 0, _res.v0);
}
lean_dec(v_a_1154_);
lean_dec_ref(v_a_1153_);
lean_dec(v_a_1152_);
lean_dec_ref(v_a_1151_);
lean_dec(v_a_1150_);
lean_dec_ref(v_a_1149_);
lean_dec(v_a_1148_);
lean_dec_ref(v_a_1147_);
lean_dec(v_a_1146_);
lean_dec(v_a_1145_);
return v_res_1156_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___regBuiltin___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateInj_3930705876____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_1158_; lean_object* v___x_1159_; 
v___x_1158_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___closed__2));
v___x_1159_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_1158_, v___x_1159_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___regBuiltin___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateInj_3930705876____hygCtx___hyg_9____boxed(lean_object* v_a_1162_){
_start:
{
lean_object* v_res_1163_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___regBuiltin___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateInj_3930705876____hygCtx___hyg_9_();
v_res_1163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1163_, 0, _res.v0);
}
return v_res_1163_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Propagator(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Injective(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_PropagateInj(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Propagator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Injective(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj___regBuiltin___private_Lean_Meta_Tactic_Grind_PropagateInj_0__Lean_Meta_Grind_propagateInj_declare__1_00___x40_Lean_Meta_Tactic_Grind_PropagateInj_3930705876____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_PropagateInj(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Init_Grind_Propagator(uint8_t builtin);
lean_object* initialize_Init_Grind_Injective(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_PropagateInj(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Propagator(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Injective(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_PropagateInj(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_PropagateInj(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_PropagateInj(builtin);
}
#ifdef __cplusplus
}
#endif
