// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.LawfulEqCmp
// Imports: public import Lean.Meta.Tactic.Grind.Types import Lean.Meta.Tactic.Grind.Util import Lean.Meta.Tactic.Grind.SynthInstance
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
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_decLevel_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_synthInstanceMeta_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getBinOp(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getOrderingEqExpr___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqv___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "LawfulEqCmp"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(48, 91, 188, 155, 197, 176, 186, 149)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Ordering"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(226, 44, 125, 228, 251, 150, 72, 72)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "eq_of_compare"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(48, 91, 188, 155, 197, 176, 186, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(195, 195, 43, 68, 20, 25, 179, 199)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getLawfulEqCmpThm_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getLawfulEqCmpThm_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getLawfulEqCmpThm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getLawfulEqCmpThm_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateLawfulEqCmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateLawfulEqCmp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f(lean_object* v_op_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_){
_start:
{
lean_object* v___x_20_; lean_object* v_env_21_; lean_object* v___x_22_; uint8_t v___x_23_; uint8_t v___x_24_; 
v___x_20_ = lean_st_ref_get(v_a_18_);
v_env_21_ = lean_ctor_get(v___x_20_, 0);
lean_inc_ref(v_env_21_);
lean_dec(v___x_20_);
v___x_22_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__2));
v___x_23_ = 1;
v___x_24_ = l_Lean_Environment_contains(v_env_21_, v___x_22_, v___x_23_);
lean_dec_ref(v_env_21_);
if (v___x_24_ == 0)
{
lean_object* v___x_25_; uint8_t v_tag_26_; 
lean_dec_ref(v_op_14_);
v___x_25_ = lean_box(0);
v_tag_26_ = 0;
struct lean_results_1 _res = {v___x_25_, v_tag_26_};
return _res;
}
else
{
lean_object* v___x_27_; 
lean_inc_ref(v_op_14_);
v___x_27_ = lean_infer_type(v_op_14_, v_a_15_, v_a_16_, v_a_17_, v_a_18_);
if (lean_ptr_tag(v___x_27_) == 0)
{
lean_object* v_a_28_; lean_object* v___x_29_; 
v_a_28_ = lean_ctor_get(v___x_27_, 0);
lean_inc(v_a_28_);
lean_dec_ref_known(v___x_27_, 1);
v___x_29_ = lean_whnf(v_a_28_, v_a_15_, v_a_16_, v_a_17_, v_a_18_);
if (lean_ptr_tag(v___x_29_) == 0)
{
lean_object* v_a_30_; 
v_a_30_ = lean_ctor_get(v___x_29_, 0);
lean_inc(v_a_30_);
lean_dec_ref_known(v___x_29_, 1);
if (lean_obj_tag(v_a_30_) == 7)
{
lean_object* v_binderType_31_; lean_object* v_body_32_; uint8_t v___x_33_; 
v_binderType_31_ = lean_ctor_get(v_a_30_, 1);
lean_inc_ref(v_binderType_31_);
v_body_32_ = lean_ctor_get(v_a_30_, 2);
lean_inc_ref(v_body_32_);
lean_dec_ref_known(v_a_30_, 3);
v___x_33_ = l_Lean_Expr_hasLooseBVars(v_body_32_);
if (v___x_33_ == 0)
{
lean_object* v___x_34_; 
v___x_34_ = lean_whnf(v_body_32_, v_a_15_, v_a_16_, v_a_17_, v_a_18_);
if (lean_ptr_tag(v___x_34_) == 0)
{
lean_object* v_a_35_; 
v_a_35_ = lean_ctor_get(v___x_34_, 0);
lean_inc(v_a_35_);
lean_dec_ref_known(v___x_34_, 1);
if (lean_obj_tag(v_a_35_) == 7)
{
lean_object* v_binderType_36_; lean_object* v_body_37_; lean_object* v___x_38_; uint8_t v___x_39_; 
v_binderType_36_ = lean_ctor_get(v_a_35_, 1);
lean_inc_ref(v_binderType_36_);
v_body_37_ = lean_ctor_get(v_a_35_, 2);
lean_inc_ref(v_body_37_);
lean_dec_ref_known(v_a_35_, 3);
v___x_38_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__4));
v___x_39_ = l_Lean_Expr_isConstOf(v_body_37_, v___x_38_);
lean_dec_ref(v_body_37_);
if (v___x_39_ == 0)
{
lean_object* v___x_40_; uint8_t v_tag_41_; 
lean_dec_ref(v_binderType_36_);
lean_dec_ref(v_binderType_31_);
lean_dec_ref(v_op_14_);
v___x_40_ = lean_box(0);
v_tag_41_ = 0;
struct lean_results_1 _res = {v___x_40_, v_tag_41_};
return _res;
}
else
{
lean_object* v___y_42_; uint8_t v___y_43_; 
lean_inc_ref(v_binderType_31_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_binderType_31_, v_binderType_36_, v_a_15_, v_a_16_, v_a_17_, v_a_18_);
v___y_42_ = _res.v0;
v___y_43_ = _res.v1;
}
if (v___y_43_ == 0)
{
uint8_t v___x_44_; 
v___x_44_ = lean_unbox(v___y_42_);
lean_dec(v___y_42_);
if (v___x_44_ == 0)
{
lean_object* v___x_45_; uint8_t v_tag_46_; 
lean_dec_ref(v_binderType_31_);
lean_dec_ref(v_op_14_);
v___x_45_ = lean_box(0);
v_tag_46_ = 0;
struct lean_results_1 _res = {v___x_45_, v_tag_46_};
return _res;
}
else
{
lean_object* v___y_47_; uint8_t v___y_48_; 
lean_inc_ref(v_binderType_31_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_31_, v_a_15_, v_a_16_, v_a_17_, v_a_18_);
v___y_47_ = _res.v0;
v___y_48_ = _res.v1;
}
if (v___y_48_ == 0)
{
lean_object* v___y_49_; uint8_t v___y_50_; 
{
struct lean_results_1 _res = l_Lean_Meta_decLevel_x3f(v___y_47_, v_a_15_, v_a_16_, v_a_17_, v_a_18_);
v___y_49_ = _res.v0;
v___y_50_ = _res.v1;
}
if (v___y_50_ == 0)
{
if (lean_obj_tag(v___y_49_) == 1)
{
lean_object* v_val_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___y_56_; uint8_t v___y_57_; 
v_val_51_ = lean_ctor_get(v___y_49_, 0);
lean_inc(v_val_51_);
lean_dec_ref_known(v___y_49_, 1);
v___x_52_ = lean_box(0);
v___x_53_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_53_, 0, v_val_51_);
lean_ctor_set(v___x_53_, 1, v___x_52_);
lean_inc_ref(v___x_53_);
v___x_54_ = l_Lean_mkConst(v___x_22_, v___x_53_);
lean_inc_ref(v_op_14_);
lean_inc_ref(v_binderType_31_);
v___x_55_ = l_Lean_mkAppB(v___x_54_, v_binderType_31_, v_op_14_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstanceMeta_x3f(v___x_55_, v_a_15_, v_a_16_, v_a_17_, v_a_18_);
v___y_56_ = _res.v0;
v___y_57_ = _res.v1;
}
if (v___y_57_ == 0)
{
if (lean_obj_tag(v___y_56_) == 1)
{
lean_object* v_val_58_; lean_object* v___x_60_; uint8_t v_isShared_61_; uint8_t v_isSharedCheck_69_; 
v_val_58_ = lean_ctor_get(v___y_56_, 0);
v_isSharedCheck_69_ = !lean_is_exclusive(v___y_56_);
if (v_isSharedCheck_69_ == 0)
{
v___x_60_ = v___y_56_;
v_isShared_61_ = v_isSharedCheck_69_;
goto v_resetjp_59_;
}
else
{
lean_inc(v_val_58_);
lean_dec(v___y_56_);
v___x_60_ = lean_box(0);
v_isShared_61_ = v_isSharedCheck_69_;
goto v_resetjp_59_;
}
v_resetjp_59_:
{
lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_66_; 
v___x_62_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___closed__6));
v___x_63_ = l_Lean_mkConst(v___x_62_, v___x_53_);
v___x_64_ = l_Lean_mkApp3(v___x_63_, v_binderType_31_, v_op_14_, v_val_58_);
if (v_isShared_61_ == 0)
{
lean_ctor_set(v___x_60_, 0, v___x_64_);
v___x_66_ = v___x_60_;
goto v_reusejp_65_;
}
else
{
lean_object* v_reuseFailAlloc_68_; 
v_reuseFailAlloc_68_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_68_, 0, v___x_64_);
v___x_66_ = v_reuseFailAlloc_68_;
goto v_reusejp_65_;
}
v_reusejp_65_:
{
uint8_t v_tag_67_; 
v_tag_67_ = 0;
struct lean_results_1 _res = {v___x_66_, v_tag_67_};
return _res;
}
}
}
else
{
lean_object* v___x_70_; uint8_t v_tag_71_; 
lean_dec(v___y_56_);
lean_dec_ref_known(v___x_53_, 2);
lean_dec_ref(v_binderType_31_);
lean_dec_ref(v_op_14_);
v___x_70_ = lean_box(0);
v_tag_71_ = 0;
struct lean_results_1 _res = {v___x_70_, v_tag_71_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_53_, 2);
lean_dec_ref(v_binderType_31_);
lean_dec_ref(v_op_14_);
struct lean_results_1 _res = {v___y_56_, v___y_57_};
return _res;
}
}
else
{
lean_object* v___x_72_; uint8_t v_tag_73_; 
lean_dec(v___y_49_);
lean_dec_ref(v_binderType_31_);
lean_dec_ref(v_op_14_);
v___x_72_ = lean_box(0);
v_tag_73_ = 0;
struct lean_results_1 _res = {v___x_72_, v_tag_73_};
return _res;
}
}
else
{
uint8_t v_tag_74_; 
lean_dec_ref(v_binderType_31_);
lean_dec_ref(v_op_14_);
v_tag_74_ = 1;
struct lean_results_1 _res = {v___y_49_, v_tag_74_};
return _res;
}
}
else
{
uint8_t v_tag_75_; 
lean_dec_ref(v_binderType_31_);
lean_dec_ref(v_op_14_);
v_tag_75_ = 1;
struct lean_results_1 _res = {v___y_47_, v_tag_75_};
return _res;
}
}
}
else
{
uint8_t v_tag_76_; 
lean_dec_ref(v_binderType_31_);
lean_dec_ref(v_op_14_);
v_tag_76_ = 1;
struct lean_results_1 _res = {v___y_42_, v_tag_76_};
return _res;
}
}
}
else
{
lean_object* v___x_77_; uint8_t v_tag_78_; 
lean_dec(v_a_35_);
lean_dec_ref(v_binderType_31_);
lean_dec_ref(v_op_14_);
v___x_77_ = lean_box(0);
v_tag_78_ = 0;
struct lean_results_1 _res = {v___x_77_, v_tag_78_};
return _res;
}
}
else
{
lean_object* v_a_79_; uint8_t v_tag_80_; 
lean_dec_ref(v_binderType_31_);
lean_dec_ref(v_op_14_);
v_a_79_ = lean_ctor_get(v___x_34_, 0);
lean_inc(v_a_79_);
lean_dec_ref_known(v___x_34_, 1);
v_tag_80_ = 1;
struct lean_results_1 _res = {v_a_79_, v_tag_80_};
return _res;
}
}
else
{
lean_object* v___x_81_; uint8_t v_tag_82_; 
lean_dec_ref(v_body_32_);
lean_dec_ref(v_binderType_31_);
lean_dec_ref(v_op_14_);
v___x_81_ = lean_box(0);
v_tag_82_ = 0;
struct lean_results_1 _res = {v___x_81_, v_tag_82_};
return _res;
}
}
else
{
lean_object* v___x_83_; uint8_t v_tag_84_; 
lean_dec(v_a_30_);
lean_dec_ref(v_op_14_);
v___x_83_ = lean_box(0);
v_tag_84_ = 0;
struct lean_results_1 _res = {v___x_83_, v_tag_84_};
return _res;
}
}
else
{
lean_object* v_a_85_; uint8_t v_tag_86_; 
lean_dec_ref(v_op_14_);
v_a_85_ = lean_ctor_get(v___x_29_, 0);
lean_inc(v_a_85_);
lean_dec_ref_known(v___x_29_, 1);
v_tag_86_ = 1;
struct lean_results_1 _res = {v_a_85_, v_tag_86_};
return _res;
}
}
else
{
lean_object* v_a_87_; uint8_t v_tag_88_; 
lean_dec_ref(v_op_14_);
v_a_87_ = lean_ctor_get(v___x_27_, 0);
lean_inc(v_a_87_);
lean_dec_ref_known(v___x_27_, 1);
v_tag_88_ = 1;
struct lean_results_1 _res = {v_a_87_, v_tag_88_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f___boxed(lean_object* v_op_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_){
_start:
{
lean_object* v_res_95_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f(v_op_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
v_res_95_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_95_, 0, _res.v0);
}
lean_dec(v_a_93_);
lean_dec_ref(v_a_92_);
lean_dec(v_a_91_);
lean_dec_ref(v_a_90_);
return v_res_95_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_96_, lean_object* v_vals_97_, lean_object* v_k_98_, lean_object* v_miss_99_, size_t v_i_100_){
_start:
{
size_t v___x_101_; uint8_t v___x_102_; 
v___x_101_ = lean_array_size(v_keys_96_);
v___x_102_ = lean_usize_dec_lt(v_i_100_, v___x_101_);
if (v___x_102_ == 0)
{
lean_inc(v_miss_99_);
return v_miss_99_;
}
else
{
lean_object* v_key_103_; size_t v___x_104_; size_t v___x_105_; uint8_t v___x_106_; 
v_key_103_ = lean_array_uget_borrowed(v_keys_96_, v_i_100_);
v___x_104_ = lean_ptr_addr(v_k_98_);
v___x_105_ = lean_ptr_addr(v_key_103_);
v___x_106_ = lean_usize_dec_eq(v___x_104_, v___x_105_);
if (v___x_106_ == 0)
{
size_t v___x_107_; size_t v___x_108_; 
v___x_107_ = ((size_t)1ULL);
v___x_108_ = lean_usize_add(v_i_100_, v___x_107_);
v_i_100_ = v___x_108_;
goto _start;
}
else
{
lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_110_ = lean_array_uget_borrowed(v_vals_97_, v_i_100_);
lean_inc(v___x_110_);
v___x_111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_111_, 0, v___x_110_);
return v___x_111_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_112_, lean_object* v_vals_113_, lean_object* v_k_114_, lean_object* v_miss_115_, lean_object* v_i_116_){
_start:
{
size_t v_i_boxed_117_; lean_object* v_res_118_; 
v_i_boxed_117_ = lean_unbox_usize(v_i_116_);
lean_dec(v_i_116_);
v_res_118_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0_spec__1___redArg(v_keys_112_, v_vals_113_, v_k_114_, v_miss_115_, v_i_boxed_117_);
lean_dec(v_miss_115_);
lean_dec_ref(v_k_114_);
lean_dec_ref(v_vals_113_);
lean_dec_ref(v_keys_112_);
return v_res_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0___redArg(lean_object* v_x_119_, size_t v_x_120_, lean_object* v_x_121_){
_start:
{
if (lean_ptr_tag(v_x_119_) == 0)
{
lean_object* v_es_122_; lean_object* v___x_123_; size_t v___x_124_; size_t v___x_125_; lean_object* v_j_126_; lean_object* v___x_127_; 
v_es_122_ = lean_ctor_get(v_x_119_, 0);
v___x_123_ = lean_box(2);
v___x_124_ = ((size_t)31ULL);
v___x_125_ = lean_usize_land(v_x_120_, v___x_124_);
v_j_126_ = lean_usize_to_nat(v___x_125_);
v___x_127_ = lean_array_get_borrowed(v___x_123_, v_es_122_, v_j_126_);
lean_dec(v_j_126_);
switch(lean_obj_tag(v___x_127_))
{
case 0:
{
lean_object* v_key_128_; lean_object* v_val_129_; size_t v___x_130_; size_t v___x_131_; uint8_t v___x_132_; 
v_key_128_ = lean_ctor_get(v___x_127_, 0);
v_val_129_ = lean_ctor_get(v___x_127_, 1);
v___x_130_ = lean_ptr_addr(v_x_121_);
v___x_131_ = lean_ptr_addr(v_key_128_);
v___x_132_ = lean_usize_dec_eq(v___x_130_, v___x_131_);
if (v___x_132_ == 0)
{
lean_object* v___x_133_; 
v___x_133_ = lean_box(0);
return v___x_133_;
}
else
{
lean_object* v___x_134_; 
lean_inc(v_val_129_);
v___x_134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_134_, 0, v_val_129_);
return v___x_134_;
}
}
case 1:
{
lean_object* v_node_135_; size_t v___x_136_; size_t v___x_137_; 
v_node_135_ = lean_ctor_get(v___x_127_, 0);
v___x_136_ = ((size_t)5ULL);
v___x_137_ = lean_usize_shift_right(v_x_120_, v___x_136_);
v_x_119_ = v_node_135_;
v_x_120_ = v___x_137_;
goto _start;
}
case 2:
{
lean_object* v___x_139_; 
v___x_139_ = lean_box(0);
return v___x_139_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_140_; lean_object* v_vs_141_; lean_object* v___x_142_; size_t v_i_143_; lean_object* v___x_144_; 
v_ks_140_ = lean_ctor_get(v_x_119_, 0);
v_vs_141_ = lean_ctor_get(v_x_119_, 1);
v___x_142_ = lean_box(0);
v_i_143_ = ((size_t)0ULL);
v___x_144_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0_spec__1___redArg(v_ks_140_, v_vs_141_, v_x_121_, v___x_142_, v_i_143_);
return v___x_144_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_145_, lean_object* v_x_146_, lean_object* v_x_147_){
_start:
{
size_t v_x_4405__boxed_148_; lean_object* v_res_149_; 
v_x_4405__boxed_148_ = lean_unbox_usize(v_x_146_);
lean_dec(v_x_146_);
v_res_149_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0___redArg(v_x_145_, v_x_4405__boxed_148_, v_x_147_);
lean_dec_ref(v_x_147_);
lean_dec_ref(v_x_145_);
return v_res_149_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0___redArg(lean_object* v_x_150_, lean_object* v_x_151_){
_start:
{
size_t v___x_152_; size_t v___x_153_; size_t v___x_154_; uint64_t v___x_155_; size_t v___x_156_; lean_object* v___x_157_; 
v___x_152_ = lean_ptr_addr(v_x_151_);
v___x_153_ = ((size_t)3ULL);
v___x_154_ = lean_usize_shift_right(v___x_152_, v___x_153_);
v___x_155_ = lean_usize_to_uint64(v___x_154_);
v___x_156_ = lean_uint64_to_usize(v___x_155_);
v___x_157_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0___redArg(v_x_150_, v___x_156_, v_x_151_);
return v___x_157_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0___redArg___boxed(lean_object* v_x_158_, lean_object* v_x_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0___redArg(v_x_158_, v_x_159_);
lean_dec_ref(v_x_159_);
lean_dec_ref(v_x_158_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_x_161_, lean_object* v_x_162_, lean_object* v_x_163_, lean_object* v_x_164_){
_start:
{
lean_object* v_ks_165_; lean_object* v_vs_166_; lean_object* v___x_168_; uint8_t v_isShared_169_; uint8_t v_isSharedCheck_192_; 
v_ks_165_ = lean_ctor_get(v_x_161_, 0);
v_vs_166_ = lean_ctor_get(v_x_161_, 1);
v_isSharedCheck_192_ = !lean_is_exclusive(v_x_161_);
if (v_isSharedCheck_192_ == 0)
{
v___x_168_ = v_x_161_;
v_isShared_169_ = v_isSharedCheck_192_;
goto v_resetjp_167_;
}
else
{
lean_inc(v_vs_166_);
lean_inc(v_ks_165_);
lean_dec(v_x_161_);
v___x_168_ = lean_box(0);
v_isShared_169_ = v_isSharedCheck_192_;
goto v_resetjp_167_;
}
v_resetjp_167_:
{
lean_object* v___x_170_; uint8_t v___x_171_; 
v___x_170_ = lean_array_get_size(v_ks_165_);
v___x_171_ = lean_nat_dec_lt(v_x_162_, v___x_170_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_175_; 
lean_dec(v_x_162_);
v___x_172_ = lean_array_push(v_ks_165_, v_x_163_);
v___x_173_ = lean_array_push(v_vs_166_, v_x_164_);
if (v_isShared_169_ == 0)
{
lean_ctor_set(v___x_168_, 1, v___x_173_);
lean_ctor_set(v___x_168_, 0, v___x_172_);
v___x_175_ = v___x_168_;
goto v_reusejp_174_;
}
else
{
lean_object* v_reuseFailAlloc_176_; 
v_reuseFailAlloc_176_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_176_, 0, v___x_172_);
lean_ctor_set(v_reuseFailAlloc_176_, 1, v___x_173_);
v___x_175_ = v_reuseFailAlloc_176_;
goto v_reusejp_174_;
}
v_reusejp_174_:
{
return v___x_175_;
}
}
else
{
lean_object* v_k_x27_177_; size_t v___x_178_; size_t v___x_179_; uint8_t v___x_180_; 
v_k_x27_177_ = lean_array_fget_borrowed(v_ks_165_, v_x_162_);
v___x_178_ = lean_ptr_addr(v_x_163_);
v___x_179_ = lean_ptr_addr(v_k_x27_177_);
v___x_180_ = lean_usize_dec_eq(v___x_178_, v___x_179_);
if (v___x_180_ == 0)
{
lean_object* v___x_182_; 
if (v_isShared_169_ == 0)
{
v___x_182_ = v___x_168_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_186_; 
v_reuseFailAlloc_186_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_186_, 0, v_ks_165_);
lean_ctor_set(v_reuseFailAlloc_186_, 1, v_vs_166_);
v___x_182_ = v_reuseFailAlloc_186_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
lean_object* v___x_183_; lean_object* v___x_184_; 
v___x_183_ = lean_unsigned_to_nat(1u);
v___x_184_ = lean_nat_add(v_x_162_, v___x_183_);
lean_dec(v_x_162_);
v_x_161_ = v___x_182_;
v_x_162_ = v___x_184_;
goto _start;
}
}
else
{
lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_190_; 
v___x_187_ = lean_array_fset(v_ks_165_, v_x_162_, v_x_163_);
v___x_188_ = lean_array_fset(v_vs_166_, v_x_162_, v_x_164_);
lean_dec(v_x_162_);
if (v_isShared_169_ == 0)
{
lean_ctor_set(v___x_168_, 1, v___x_188_);
lean_ctor_set(v___x_168_, 0, v___x_187_);
v___x_190_ = v___x_168_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v___x_187_);
lean_ctor_set(v_reuseFailAlloc_191_, 1, v___x_188_);
v___x_190_ = v_reuseFailAlloc_191_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
return v___x_190_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__4___redArg(lean_object* v_n_193_, lean_object* v_k_194_, lean_object* v_v_195_){
_start:
{
lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_196_ = lean_unsigned_to_nat(0u);
v___x_197_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__4_spec__5___redArg(v_n_193_, v___x_196_, v_k_194_, v_v_195_);
return v___x_197_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_198_; 
v___x_198_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___redArg(lean_object* v_x_199_, size_t v_x_200_, size_t v_x_201_, lean_object* v_x_202_, lean_object* v_x_203_){
_start:
{
if (lean_ptr_tag(v_x_199_) == 0)
{
lean_object* v_es_204_; size_t v___x_205_; size_t v___x_206_; lean_object* v_j_207_; lean_object* v___x_208_; uint8_t v___x_209_; 
v_es_204_ = lean_ctor_get(v_x_199_, 0);
v___x_205_ = ((size_t)31ULL);
v___x_206_ = lean_usize_land(v_x_200_, v___x_205_);
v_j_207_ = lean_usize_to_nat(v___x_206_);
v___x_208_ = lean_array_get_size(v_es_204_);
v___x_209_ = lean_nat_dec_lt(v_j_207_, v___x_208_);
if (v___x_209_ == 0)
{
lean_dec(v_j_207_);
lean_dec(v_x_203_);
lean_dec_ref(v_x_202_);
return v_x_199_;
}
else
{
lean_object* v___x_211_; uint8_t v_isShared_212_; uint8_t v_isSharedCheck_251_; 
lean_inc_ref(v_es_204_);
v_isSharedCheck_251_ = !lean_is_exclusive(v_x_199_);
if (v_isSharedCheck_251_ == 0)
{
lean_object* v_unused_252_; 
v_unused_252_ = lean_ctor_get(v_x_199_, 0);
lean_dec(v_unused_252_);
v___x_211_ = v_x_199_;
v_isShared_212_ = v_isSharedCheck_251_;
goto v_resetjp_210_;
}
else
{
lean_dec(v_x_199_);
v___x_211_ = lean_box(0);
v_isShared_212_ = v_isSharedCheck_251_;
goto v_resetjp_210_;
}
v_resetjp_210_:
{
lean_object* v_xs_213_; lean_object* v_v_214_; lean_object* v___x_215_; lean_object* v_xs_x27_216_; lean_object* v___y_218_; 
v_xs_213_ = lean_ensure_exclusive_array(v_es_204_);
v_v_214_ = lean_array_fget_borrowed(v_xs_213_, v_j_207_);
v___x_215_ = lean_box(0);
v_xs_x27_216_ = lean_array_fset_exclusive_no_dec(v_xs_213_, v_j_207_, v___x_215_);
switch(lean_obj_tag(v_v_214_))
{
case 0:
{
lean_object* v_key_223_; lean_object* v_val_224_; lean_object* v___x_226_; uint8_t v_isShared_227_; uint8_t v_isSharedCheck_236_; 
v_key_223_ = lean_ctor_get(v_v_214_, 0);
v_val_224_ = lean_ctor_get(v_v_214_, 1);
v_isSharedCheck_236_ = !lean_is_exclusive(v_v_214_);
if (v_isSharedCheck_236_ == 0)
{
v___x_226_ = v_v_214_;
v_isShared_227_ = v_isSharedCheck_236_;
goto v_resetjp_225_;
}
else
{
lean_inc(v_val_224_);
lean_inc(v_key_223_);
lean_dec(v_v_214_);
v___x_226_ = lean_box(0);
v_isShared_227_ = v_isSharedCheck_236_;
goto v_resetjp_225_;
}
v_resetjp_225_:
{
size_t v___x_228_; size_t v___x_229_; uint8_t v___x_230_; 
v___x_228_ = lean_ptr_addr(v_x_202_);
v___x_229_ = lean_ptr_addr(v_key_223_);
v___x_230_ = lean_usize_dec_eq(v___x_228_, v___x_229_);
if (v___x_230_ == 0)
{
lean_object* v___x_231_; lean_object* v___x_232_; 
lean_del_object(v___x_226_);
v___x_231_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_223_, v_val_224_, v_x_202_, v_x_203_);
v___x_232_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_232_, 0, v___x_231_);
v___y_218_ = v___x_232_;
goto v___jp_217_;
}
else
{
lean_object* v___x_234_; 
lean_dec(v_val_224_);
lean_dec(v_key_223_);
if (v_isShared_227_ == 0)
{
lean_ctor_set(v___x_226_, 1, v_x_203_);
lean_ctor_set(v___x_226_, 0, v_x_202_);
v___x_234_ = v___x_226_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_235_; 
v_reuseFailAlloc_235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_235_, 0, v_x_202_);
lean_ctor_set(v_reuseFailAlloc_235_, 1, v_x_203_);
v___x_234_ = v_reuseFailAlloc_235_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
v___y_218_ = v___x_234_;
goto v___jp_217_;
}
}
}
}
case 1:
{
lean_object* v_node_237_; lean_object* v___x_239_; uint8_t v_isShared_240_; uint8_t v_isSharedCheck_249_; 
v_node_237_ = lean_ctor_get(v_v_214_, 0);
v_isSharedCheck_249_ = !lean_is_exclusive(v_v_214_);
if (v_isSharedCheck_249_ == 0)
{
v___x_239_ = v_v_214_;
v_isShared_240_ = v_isSharedCheck_249_;
goto v_resetjp_238_;
}
else
{
lean_inc(v_node_237_);
lean_dec(v_v_214_);
v___x_239_ = lean_box(0);
v_isShared_240_ = v_isSharedCheck_249_;
goto v_resetjp_238_;
}
v_resetjp_238_:
{
size_t v___x_241_; size_t v___x_242_; size_t v___x_243_; size_t v___x_244_; lean_object* v___x_245_; lean_object* v___x_247_; 
v___x_241_ = ((size_t)5ULL);
v___x_242_ = lean_usize_shift_right(v_x_200_, v___x_241_);
v___x_243_ = ((size_t)1ULL);
v___x_244_ = lean_usize_add(v_x_201_, v___x_243_);
v___x_245_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___redArg(v_node_237_, v___x_242_, v___x_244_, v_x_202_, v_x_203_);
if (v_isShared_240_ == 0)
{
lean_ctor_set(v___x_239_, 0, v___x_245_);
v___x_247_ = v___x_239_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_248_; 
v_reuseFailAlloc_248_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_248_, 0, v___x_245_);
v___x_247_ = v_reuseFailAlloc_248_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
v___y_218_ = v___x_247_;
goto v___jp_217_;
}
}
}
case 2:
{
lean_object* v___x_250_; 
v___x_250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_250_, 0, v_x_202_);
lean_ctor_set(v___x_250_, 1, v_x_203_);
v___y_218_ = v___x_250_;
goto v___jp_217_;
}
default: LEAN_UNREACHABLE();
}
v___jp_217_:
{
lean_object* v___x_219_; lean_object* v___x_221_; 
v___x_219_ = lean_array_fset(v_xs_x27_216_, v_j_207_, v___y_218_);
lean_dec(v_j_207_);
if (v_isShared_212_ == 0)
{
lean_ctor_set(v___x_211_, 0, v___x_219_);
v___x_221_ = v___x_211_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v___x_219_);
v___x_221_ = v_reuseFailAlloc_222_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
return v___x_221_;
}
}
}
}
}
else
{
lean_object* v_ks_253_; lean_object* v_vs_254_; lean_object* v___x_256_; uint8_t v_isShared_257_; uint8_t v_isSharedCheck_272_; 
v_ks_253_ = lean_ctor_get(v_x_199_, 0);
v_vs_254_ = lean_ctor_get(v_x_199_, 1);
v_isSharedCheck_272_ = !lean_is_exclusive(v_x_199_);
if (v_isSharedCheck_272_ == 0)
{
v___x_256_ = v_x_199_;
v_isShared_257_ = v_isSharedCheck_272_;
goto v_resetjp_255_;
}
else
{
lean_inc(v_vs_254_);
lean_inc(v_ks_253_);
lean_dec(v_x_199_);
v___x_256_ = lean_box(0);
v_isShared_257_ = v_isSharedCheck_272_;
goto v_resetjp_255_;
}
v_resetjp_255_:
{
lean_object* v___x_259_; 
if (v_isShared_257_ == 0)
{
v___x_259_ = v___x_256_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v_ks_253_);
lean_ctor_set(v_reuseFailAlloc_271_, 1, v_vs_254_);
v___x_259_ = v_reuseFailAlloc_271_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
lean_object* v_newNode_260_; size_t v___x_261_; uint8_t v___x_262_; 
v_newNode_260_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__4___redArg(v___x_259_, v_x_202_, v_x_203_);
v___x_261_ = ((size_t)7ULL);
v___x_262_ = lean_usize_dec_le(v___x_261_, v_x_201_);
if (v___x_262_ == 0)
{
lean_object* v___x_263_; lean_object* v___x_264_; uint8_t v___x_265_; 
v___x_263_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_260_);
v___x_264_ = lean_unsigned_to_nat(4u);
v___x_265_ = lean_nat_dec_lt(v___x_263_, v___x_264_);
lean_dec(v___x_263_);
if (v___x_265_ == 0)
{
lean_object* v_ks_266_; lean_object* v_vs_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v_ks_266_ = lean_ctor_get(v_newNode_260_, 0);
lean_inc_ref(v_ks_266_);
v_vs_267_ = lean_ctor_get(v_newNode_260_, 1);
lean_inc_ref(v_vs_267_);
lean_dec_ref(v_newNode_260_);
v___x_268_ = lean_unsigned_to_nat(0u);
v___x_269_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___redArg___closed__0);
v___x_270_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__5___redArg(v_x_201_, v_ks_266_, v_vs_267_, v___x_268_, v___x_269_);
lean_dec_ref(v_vs_267_);
lean_dec_ref(v_ks_266_);
return v___x_270_;
}
else
{
return v_newNode_260_;
}
}
else
{
return v_newNode_260_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__5___redArg(size_t v_depth_273_, lean_object* v_keys_274_, lean_object* v_vals_275_, lean_object* v_i_276_, lean_object* v_entries_277_){
_start:
{
lean_object* v___x_278_; uint8_t v___x_279_; 
v___x_278_ = lean_array_get_size(v_keys_274_);
v___x_279_ = lean_nat_dec_lt(v_i_276_, v___x_278_);
if (v___x_279_ == 0)
{
lean_dec(v_i_276_);
return v_entries_277_;
}
else
{
lean_object* v_k_280_; lean_object* v_v_281_; size_t v___x_282_; size_t v___x_283_; size_t v___x_284_; uint64_t v___x_285_; size_t v_h_286_; size_t v___x_287_; lean_object* v___x_288_; size_t v___x_289_; size_t v___x_290_; size_t v___x_291_; size_t v_h_292_; lean_object* v___x_293_; lean_object* v___x_294_; 
v_k_280_ = lean_array_fget_borrowed(v_keys_274_, v_i_276_);
v_v_281_ = lean_array_fget_borrowed(v_vals_275_, v_i_276_);
v___x_282_ = lean_ptr_addr(v_k_280_);
v___x_283_ = ((size_t)3ULL);
v___x_284_ = lean_usize_shift_right(v___x_282_, v___x_283_);
v___x_285_ = lean_usize_to_uint64(v___x_284_);
v_h_286_ = lean_uint64_to_usize(v___x_285_);
v___x_287_ = ((size_t)5ULL);
v___x_288_ = lean_unsigned_to_nat(1u);
v___x_289_ = ((size_t)1ULL);
v___x_290_ = lean_usize_sub(v_depth_273_, v___x_289_);
v___x_291_ = lean_usize_mul(v___x_287_, v___x_290_);
v_h_292_ = lean_usize_shift_right(v_h_286_, v___x_291_);
v___x_293_ = lean_nat_add(v_i_276_, v___x_288_);
lean_dec(v_i_276_);
lean_inc(v_v_281_);
lean_inc(v_k_280_);
v___x_294_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___redArg(v_entries_277_, v_h_292_, v_depth_273_, v_k_280_, v_v_281_);
v_i_276_ = v___x_293_;
v_entries_277_ = v___x_294_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_296_, lean_object* v_keys_297_, lean_object* v_vals_298_, lean_object* v_i_299_, lean_object* v_entries_300_){
_start:
{
size_t v_depth_boxed_301_; lean_object* v_res_302_; 
v_depth_boxed_301_ = lean_unbox_usize(v_depth_296_);
lean_dec(v_depth_296_);
v_res_302_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__5___redArg(v_depth_boxed_301_, v_keys_297_, v_vals_298_, v_i_299_, v_entries_300_);
lean_dec_ref(v_vals_298_);
lean_dec_ref(v_keys_297_);
return v_res_302_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___redArg___boxed(lean_object* v_x_303_, lean_object* v_x_304_, lean_object* v_x_305_, lean_object* v_x_306_, lean_object* v_x_307_){
_start:
{
size_t v_x_4557__boxed_308_; size_t v_x_4558__boxed_309_; lean_object* v_res_310_; 
v_x_4557__boxed_308_ = lean_unbox_usize(v_x_304_);
lean_dec(v_x_304_);
v_x_4558__boxed_309_ = lean_unbox_usize(v_x_305_);
lean_dec(v_x_305_);
v_res_310_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___redArg(v_x_303_, v_x_4557__boxed_308_, v_x_4558__boxed_309_, v_x_306_, v_x_307_);
return v_res_310_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1___redArg(lean_object* v_x_311_, lean_object* v_x_312_, lean_object* v_x_313_){
_start:
{
size_t v___x_314_; size_t v___x_315_; size_t v___x_316_; uint64_t v___x_317_; size_t v___x_318_; size_t v___x_319_; lean_object* v___x_320_; 
v___x_314_ = lean_ptr_addr(v_x_312_);
v___x_315_ = ((size_t)3ULL);
v___x_316_ = lean_usize_shift_right(v___x_314_, v___x_315_);
v___x_317_ = lean_usize_to_uint64(v___x_316_);
v___x_318_ = lean_uint64_to_usize(v___x_317_);
v___x_319_ = ((size_t)1ULL);
v___x_320_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___redArg(v_x_311_, v___x_318_, v___x_319_, v_x_312_, v_x_313_);
return v___x_320_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getLawfulEqCmpThm_x3f___redArg(lean_object* v_op_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_){
_start:
{
lean_object* v___x_328_; lean_object* v_lawfulEqCmpMap_329_; lean_object* v___x_330_; 
v___x_328_ = lean_st_ref_get(v_a_322_);
v_lawfulEqCmpMap_329_ = lean_ctor_get(v___x_328_, 8);
lean_inc_ref(v_lawfulEqCmpMap_329_);
lean_dec(v___x_328_);
v___x_330_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0___redArg(v_lawfulEqCmpMap_329_, v_op_321_);
lean_dec_ref(v_lawfulEqCmpMap_329_);
if (lean_obj_tag(v___x_330_) == 1)
{
lean_object* v_val_331_; uint8_t v_tag_332_; 
lean_dec_ref(v_op_321_);
v_val_331_ = lean_ctor_get(v___x_330_, 0);
lean_inc(v_val_331_);
lean_dec_ref_known(v___x_330_, 1);
v_tag_332_ = 0;
struct lean_results_1 _res = {v_val_331_, v_tag_332_};
return _res;
}
else
{
lean_object* v___y_333_; uint8_t v___y_334_; 
lean_dec(v___x_330_);
lean_inc_ref(v_op_321_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_LawfulEqCmp_0__Lean_Meta_Grind_getLawfulEqCmpThm_x3f_go_x3f(v_op_321_, v_a_323_, v_a_324_, v_a_325_, v_a_326_);
v___y_333_ = _res.v0;
v___y_334_ = _res.v1;
}
if (v___y_334_ == 0)
{
lean_object* v___x_335_; lean_object* v_congrThms_336_; lean_object* v_simp_337_; lean_object* v_symSimp_338_; lean_object* v_symDSimp_339_; lean_object* v_lastTag_340_; lean_object* v_counters_341_; lean_object* v_splitDiags_342_; lean_object* v_ematchDiags_343_; lean_object* v_lawfulEqCmpMap_344_; lean_object* v_reflCmpMap_345_; lean_object* v_anchors_346_; lean_object* v_fvarAnchors_347_; lean_object* v_instanceMap_348_; lean_object* v_hoistedDecls_349_; lean_object* v_proofInfos_350_; lean_object* v_numBranches_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_361_; 
v___x_335_ = lean_st_ref_take(v_a_322_);
v_congrThms_336_ = lean_ctor_get(v___x_335_, 0);
v_simp_337_ = lean_ctor_get(v___x_335_, 1);
v_symSimp_338_ = lean_ctor_get(v___x_335_, 2);
v_symDSimp_339_ = lean_ctor_get(v___x_335_, 3);
v_lastTag_340_ = lean_ctor_get(v___x_335_, 4);
v_counters_341_ = lean_ctor_get(v___x_335_, 5);
v_splitDiags_342_ = lean_ctor_get(v___x_335_, 6);
v_ematchDiags_343_ = lean_ctor_get(v___x_335_, 7);
v_lawfulEqCmpMap_344_ = lean_ctor_get(v___x_335_, 8);
v_reflCmpMap_345_ = lean_ctor_get(v___x_335_, 9);
v_anchors_346_ = lean_ctor_get(v___x_335_, 10);
v_fvarAnchors_347_ = lean_ctor_get(v___x_335_, 11);
v_instanceMap_348_ = lean_ctor_get(v___x_335_, 12);
v_hoistedDecls_349_ = lean_ctor_get(v___x_335_, 13);
v_proofInfos_350_ = lean_ctor_get(v___x_335_, 14);
v_numBranches_351_ = lean_ctor_get(v___x_335_, 15);
v_isSharedCheck_361_ = !lean_is_exclusive(v___x_335_);
if (v_isSharedCheck_361_ == 0)
{
v___x_353_ = v___x_335_;
v_isShared_354_ = v_isSharedCheck_361_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_numBranches_351_);
lean_inc(v_proofInfos_350_);
lean_inc(v_hoistedDecls_349_);
lean_inc(v_instanceMap_348_);
lean_inc(v_fvarAnchors_347_);
lean_inc(v_anchors_346_);
lean_inc(v_reflCmpMap_345_);
lean_inc(v_lawfulEqCmpMap_344_);
lean_inc(v_ematchDiags_343_);
lean_inc(v_splitDiags_342_);
lean_inc(v_counters_341_);
lean_inc(v_lastTag_340_);
lean_inc(v_symDSimp_339_);
lean_inc(v_symSimp_338_);
lean_inc(v_simp_337_);
lean_inc(v_congrThms_336_);
lean_dec(v___x_335_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_361_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_355_; lean_object* v___x_357_; 
lean_inc(v___y_333_);
v___x_355_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1___redArg(v_lawfulEqCmpMap_344_, v_op_321_, v___y_333_);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 8, v___x_355_);
v___x_357_ = v___x_353_;
goto v_reusejp_356_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(0, 16, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v_congrThms_336_);
lean_ctor_set(v_reuseFailAlloc_360_, 1, v_simp_337_);
lean_ctor_set(v_reuseFailAlloc_360_, 2, v_symSimp_338_);
lean_ctor_set(v_reuseFailAlloc_360_, 3, v_symDSimp_339_);
lean_ctor_set(v_reuseFailAlloc_360_, 4, v_lastTag_340_);
lean_ctor_set(v_reuseFailAlloc_360_, 5, v_counters_341_);
lean_ctor_set(v_reuseFailAlloc_360_, 6, v_splitDiags_342_);
lean_ctor_set(v_reuseFailAlloc_360_, 7, v_ematchDiags_343_);
lean_ctor_set(v_reuseFailAlloc_360_, 8, v___x_355_);
lean_ctor_set(v_reuseFailAlloc_360_, 9, v_reflCmpMap_345_);
lean_ctor_set(v_reuseFailAlloc_360_, 10, v_anchors_346_);
lean_ctor_set(v_reuseFailAlloc_360_, 11, v_fvarAnchors_347_);
lean_ctor_set(v_reuseFailAlloc_360_, 12, v_instanceMap_348_);
lean_ctor_set(v_reuseFailAlloc_360_, 13, v_hoistedDecls_349_);
lean_ctor_set(v_reuseFailAlloc_360_, 14, v_proofInfos_350_);
lean_ctor_set(v_reuseFailAlloc_360_, 15, v_numBranches_351_);
v___x_357_ = v_reuseFailAlloc_360_;
goto v_reusejp_356_;
}
v_reusejp_356_:
{
lean_object* v___x_358_; uint8_t v_tag_359_; 
v___x_358_ = lean_st_ref_put(v_a_322_, v___x_357_);
v_tag_359_ = 0;
struct lean_results_1 _res = {v___y_333_, v_tag_359_};
return _res;
}
}
}
else
{
lean_dec_ref(v_op_321_);
struct lean_results_1 _res = {v___y_333_, v___y_334_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getLawfulEqCmpThm_x3f___redArg___boxed(lean_object* v_op_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_){
_start:
{
lean_object* v_res_369_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getLawfulEqCmpThm_x3f___redArg(v_op_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_, v_a_367_);
v_res_369_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_369_, 0, _res.v0);
}
lean_dec(v_a_367_);
lean_dec_ref(v_a_366_);
lean_dec(v_a_365_);
lean_dec_ref(v_a_364_);
lean_dec(v_a_363_);
return v_res_369_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getLawfulEqCmpThm_x3f(lean_object* v_op_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_){
_start:
{
return l_Lean_Meta_Grind_getLawfulEqCmpThm_x3f___redArg(v_op_370_, v_a_373_, v_a_376_, v_a_377_, v_a_378_, v_a_379_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getLawfulEqCmpThm_x3f___boxed(lean_object* v_op_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_){
_start:
{
lean_object* v_res_394_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getLawfulEqCmpThm_x3f(v_op_383_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_);
v_res_394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_394_, 0, _res.v0);
}
lean_dec(v_a_392_);
lean_dec_ref(v_a_391_);
lean_dec(v_a_390_);
lean_dec_ref(v_a_389_);
lean_dec(v_a_388_);
lean_dec_ref(v_a_387_);
lean_dec(v_a_386_);
lean_dec_ref(v_a_385_);
lean_dec(v_a_384_);
return v_res_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0(lean_object* v_00_u03b2_395_, lean_object* v_x_396_, lean_object* v_x_397_){
_start:
{
lean_object* v___x_398_; 
v___x_398_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0___redArg(v_x_396_, v_x_397_);
return v___x_398_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0___boxed(lean_object* v_00_u03b2_399_, lean_object* v_x_400_, lean_object* v_x_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0(v_00_u03b2_399_, v_x_400_, v_x_401_);
lean_dec_ref(v_x_401_);
lean_dec_ref(v_x_400_);
return v_res_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1(lean_object* v_00_u03b2_403_, lean_object* v_x_404_, lean_object* v_x_405_, lean_object* v_x_406_){
_start:
{
lean_object* v___x_407_; 
v___x_407_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1___redArg(v_x_404_, v_x_405_, v_x_406_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0(lean_object* v_00_u03b2_408_, lean_object* v_x_409_, size_t v_x_410_, lean_object* v_x_411_){
_start:
{
lean_object* v___x_412_; 
v___x_412_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0___redArg(v_x_409_, v_x_410_, v_x_411_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_413_, lean_object* v_x_414_, lean_object* v_x_415_, lean_object* v_x_416_){
_start:
{
size_t v_x_4804__boxed_417_; lean_object* v_res_418_; 
v_x_4804__boxed_417_ = lean_unbox_usize(v_x_415_);
lean_dec(v_x_415_);
v_res_418_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0(v_00_u03b2_413_, v_x_414_, v_x_4804__boxed_417_, v_x_416_);
lean_dec_ref(v_x_416_);
lean_dec_ref(v_x_414_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2(lean_object* v_00_u03b2_419_, lean_object* v_x_420_, size_t v_x_421_, size_t v_x_422_, lean_object* v_x_423_, lean_object* v_x_424_){
_start:
{
lean_object* v___x_425_; 
v___x_425_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___redArg(v_x_420_, v_x_421_, v_x_422_, v_x_423_, v_x_424_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2___boxed(lean_object* v_00_u03b2_426_, lean_object* v_x_427_, lean_object* v_x_428_, lean_object* v_x_429_, lean_object* v_x_430_, lean_object* v_x_431_){
_start:
{
size_t v_x_4815__boxed_432_; size_t v_x_4816__boxed_433_; lean_object* v_res_434_; 
v_x_4815__boxed_432_ = lean_unbox_usize(v_x_428_);
lean_dec(v_x_428_);
v_x_4816__boxed_433_ = lean_unbox_usize(v_x_429_);
lean_dec(v_x_429_);
v_res_434_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2(v_00_u03b2_426_, v_x_427_, v_x_4815__boxed_432_, v_x_4816__boxed_433_, v_x_430_, v_x_431_);
return v_res_434_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_435_, lean_object* v_keys_436_, lean_object* v_vals_437_, lean_object* v_heq_438_, lean_object* v_k_439_, lean_object* v_miss_440_, size_t v_i_441_){
_start:
{
lean_object* v___x_442_; 
v___x_442_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0_spec__1___redArg(v_keys_436_, v_vals_437_, v_k_439_, v_miss_440_, v_i_441_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_443_, lean_object* v_keys_444_, lean_object* v_vals_445_, lean_object* v_heq_446_, lean_object* v_k_447_, lean_object* v_miss_448_, lean_object* v_i_449_){
_start:
{
size_t v_i_boxed_450_; lean_object* v_res_451_; 
v_i_boxed_450_ = lean_unbox_usize(v_i_449_);
lean_dec(v_i_449_);
v_res_451_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__0_spec__0_spec__1(v_00_u03b2_443_, v_keys_444_, v_vals_445_, v_heq_446_, v_k_447_, v_miss_448_, v_i_boxed_450_);
lean_dec(v_miss_448_);
lean_dec_ref(v_k_447_);
lean_dec_ref(v_vals_445_);
lean_dec_ref(v_keys_444_);
return v_res_451_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_452_, lean_object* v_n_453_, lean_object* v_k_454_, lean_object* v_v_455_){
_start:
{
lean_object* v___x_456_; 
v___x_456_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__4___redArg(v_n_453_, v_k_454_, v_v_455_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_457_, size_t v_depth_458_, lean_object* v_keys_459_, lean_object* v_vals_460_, lean_object* v_heq_461_, lean_object* v_i_462_, lean_object* v_entries_463_){
_start:
{
lean_object* v___x_464_; 
v___x_464_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__5___redArg(v_depth_458_, v_keys_459_, v_vals_460_, v_i_462_, v_entries_463_);
return v___x_464_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_465_, lean_object* v_depth_466_, lean_object* v_keys_467_, lean_object* v_vals_468_, lean_object* v_heq_469_, lean_object* v_i_470_, lean_object* v_entries_471_){
_start:
{
size_t v_depth_boxed_472_; lean_object* v_res_473_; 
v_depth_boxed_472_ = lean_unbox_usize(v_depth_466_);
lean_dec(v_depth_466_);
v_res_473_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__5(v_00_u03b2_465_, v_depth_boxed_472_, v_keys_467_, v_vals_468_, v_heq_469_, v_i_470_, v_entries_471_);
lean_dec_ref(v_vals_468_);
lean_dec_ref(v_keys_467_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_474_, lean_object* v_x_475_, lean_object* v_x_476_, lean_object* v_x_477_, lean_object* v_x_478_){
_start:
{
lean_object* v___x_479_; 
v___x_479_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getLawfulEqCmpThm_x3f_spec__1_spec__2_spec__4_spec__5___redArg(v_x_475_, v_x_476_, v_x_477_, v_x_478_);
return v___x_479_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateLawfulEqCmp(lean_object* v_e_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_){
_start:
{
lean_object* v___x_492_; 
v___x_492_ = l_Lean_Meta_Grind_getBinOp(v_e_480_);
if (lean_obj_tag(v___x_492_) == 1)
{
lean_object* v_val_493_; lean_object* v___y_494_; uint8_t v___y_495_; 
v_val_493_ = lean_ctor_get(v___x_492_, 0);
lean_inc(v_val_493_);
lean_dec_ref_known(v___x_492_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getLawfulEqCmpThm_x3f___redArg(v_val_493_, v_a_484_, v_a_487_, v_a_488_, v_a_489_, v_a_490_);
v___y_494_ = _res.v0;
v___y_495_ = _res.v1;
}
if (v___y_495_ == 0)
{
if (lean_obj_tag(v___y_494_) == 1)
{
lean_object* v_val_496_; lean_object* v___y_497_; uint8_t v___y_498_; 
v_val_496_ = lean_ctor_get(v___y_494_, 0);
lean_inc(v_val_496_);
lean_dec_ref_known(v___y_494_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getOrderingEqExpr___redArg(v_a_485_);
v___y_497_ = _res.v0;
v___y_498_ = _res.v1;
}
if (v___y_498_ == 0)
{
lean_object* v___y_499_; uint8_t v___y_500_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_e_480_, v___y_497_, v_a_481_);
v___y_499_ = _res.v0;
v___y_500_ = _res.v1;
}
if (v___y_500_ == 0)
{
uint8_t v___x_501_; 
v___x_501_ = lean_unbox(v___y_499_);
lean_dec(v___y_499_);
if (v___x_501_ == 0)
{
lean_object* v___x_502_; uint8_t v_tag_503_; 
lean_dec(v___y_497_);
lean_dec(v_val_496_);
lean_dec_ref(v_e_480_);
v___x_502_ = lean_box(0);
v_tag_503_ = 0;
struct lean_results_1 _res = {v___x_502_, v_tag_503_};
return _res;
}
else
{
lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; 
v___x_504_ = l_Lean_Expr_appFn_x21(v_e_480_);
v___x_505_ = l_Lean_Expr_appArg_x21(v___x_504_);
lean_dec_ref(v___x_504_);
v___x_506_ = l_Lean_Expr_appArg_x21(v_e_480_);
v___x_507_ = lean_grind_mk_eq_proof(v_e_480_, v___y_497_, v_a_481_, v_a_482_, v_a_483_, v_a_484_, v_a_485_, v_a_486_, v_a_487_, v_a_488_, v_a_489_, v_a_490_);
if (lean_ptr_tag(v___x_507_) == 0)
{
lean_object* v_a_508_; lean_object* v___x_509_; uint8_t v___x_510_; 
v_a_508_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_a_508_);
lean_dec_ref_known(v___x_507_, 1);
lean_inc_ref(v___x_506_);
lean_inc_ref(v___x_505_);
v___x_509_ = l_Lean_mkApp3(v_val_496_, v___x_505_, v___x_506_, v_a_508_);
v___x_510_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v___x_505_, v___x_506_, v___x_509_, v___x_510_, v_a_481_, v_a_483_, v_a_487_, v_a_488_, v_a_489_, v_a_490_);
}
else
{
lean_object* v_a_513_; uint8_t v_tag_514_; 
lean_dec_ref(v___x_506_);
lean_dec_ref(v___x_505_);
lean_dec(v_val_496_);
v_a_513_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_a_513_);
lean_dec_ref_known(v___x_507_, 1);
v_tag_514_ = 1;
struct lean_results_1 _res = {v_a_513_, v_tag_514_};
return _res;
}
}
}
else
{
uint8_t v_tag_515_; 
lean_dec(v___y_497_);
lean_dec(v_val_496_);
lean_dec_ref(v_e_480_);
v_tag_515_ = 1;
struct lean_results_1 _res = {v___y_499_, v_tag_515_};
return _res;
}
}
else
{
uint8_t v_tag_516_; 
lean_dec(v_val_496_);
lean_dec_ref(v_e_480_);
v_tag_516_ = 1;
struct lean_results_1 _res = {v___y_497_, v_tag_516_};
return _res;
}
}
else
{
lean_object* v___x_517_; uint8_t v_tag_518_; 
lean_dec(v___y_494_);
lean_dec_ref(v_e_480_);
v___x_517_ = lean_box(0);
v_tag_518_ = 0;
struct lean_results_1 _res = {v___x_517_, v_tag_518_};
return _res;
}
}
else
{
uint8_t v_tag_519_; 
lean_dec_ref(v_e_480_);
v_tag_519_ = 1;
struct lean_results_1 _res = {v___y_494_, v_tag_519_};
return _res;
}
}
else
{
lean_object* v___x_520_; uint8_t v_tag_521_; 
lean_dec(v___x_492_);
lean_dec_ref(v_e_480_);
v___x_520_ = lean_box(0);
v_tag_521_ = 0;
struct lean_results_1 _res = {v___x_520_, v_tag_521_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateLawfulEqCmp___boxed(lean_object* v_e_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_){
_start:
{
lean_object* v_res_534_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateLawfulEqCmp(v_e_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_, v_a_531_, v_a_532_);
v_res_534_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_534_, 0, _res.v0);
}
lean_dec(v_a_532_);
lean_dec_ref(v_a_531_);
lean_dec(v_a_530_);
lean_dec_ref(v_a_529_);
lean_dec(v_a_528_);
lean_dec_ref(v_a_527_);
lean_dec(v_a_526_);
lean_dec_ref(v_a_525_);
lean_dec(v_a_524_);
lean_dec(v_a_523_);
return v_res_534_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_SynthInstance(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_LawfulEqCmp(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_LawfulEqCmp(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_SynthInstance(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_LawfulEqCmp(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_LawfulEqCmp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_LawfulEqCmp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_LawfulEqCmp(builtin);
}
#ifdef __cplusplus
}
#endif
