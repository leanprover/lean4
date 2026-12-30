// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.ReflCmp
// Imports: public import Lean.Meta.Tactic.Grind.Types import Lean.Meta.Tactic.Grind.SynthInstance import Lean.Meta.Tactic.Grind.Util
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
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_st_ref_get(lean_object*);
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
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getBinOp(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqv___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getOrderingEqExpr___redArg(lean_object*);
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqCore___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "ReflCmp"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(83, 62, 15, 195, 14, 42, 200, 228)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Ordering"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(226, 44, 125, 228, 251, 150, 72, 72)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "cmp_eq_of_eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(83, 62, 15, 195, 14, 42, 200, 228)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(250, 173, 128, 52, 50, 119, 183, 173)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getReflCmpThm_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getReflCmpThm_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getReflCmpThm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getReflCmpThm_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateReflCmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateReflCmp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f(lean_object* v_op_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_){
_start:
{
lean_object* v___x_20_; lean_object* v_env_21_; lean_object* v___x_22_; uint8_t v___x_23_; uint8_t v___x_24_; 
v___x_20_ = lean_st_ref_get(v_a_18_);
v_env_21_ = lean_ctor_get(v___x_20_, 0);
lean_inc_ref(v_env_21_);
lean_dec(v___x_20_);
v___x_22_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__2));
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
v___x_38_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__4));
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
v___x_62_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___closed__6));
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f___boxed(lean_object* v_op_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_){
_start:
{
lean_object* v_res_95_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f(v_op_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_x_96_, lean_object* v_x_97_, lean_object* v_x_98_, lean_object* v_x_99_){
_start:
{
lean_object* v_ks_100_; lean_object* v_vs_101_; lean_object* v___x_103_; uint8_t v_isShared_104_; uint8_t v_isSharedCheck_127_; 
v_ks_100_ = lean_ctor_get(v_x_96_, 0);
v_vs_101_ = lean_ctor_get(v_x_96_, 1);
v_isSharedCheck_127_ = !lean_is_exclusive(v_x_96_);
if (v_isSharedCheck_127_ == 0)
{
v___x_103_ = v_x_96_;
v_isShared_104_ = v_isSharedCheck_127_;
goto v_resetjp_102_;
}
else
{
lean_inc(v_vs_101_);
lean_inc(v_ks_100_);
lean_dec(v_x_96_);
v___x_103_ = lean_box(0);
v_isShared_104_ = v_isSharedCheck_127_;
goto v_resetjp_102_;
}
v_resetjp_102_:
{
lean_object* v___x_105_; uint8_t v___x_106_; 
v___x_105_ = lean_array_get_size(v_ks_100_);
v___x_106_ = lean_nat_dec_lt(v_x_97_, v___x_105_);
if (v___x_106_ == 0)
{
lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_110_; 
lean_dec(v_x_97_);
v___x_107_ = lean_array_push(v_ks_100_, v_x_98_);
v___x_108_ = lean_array_push(v_vs_101_, v_x_99_);
if (v_isShared_104_ == 0)
{
lean_ctor_set(v___x_103_, 1, v___x_108_);
lean_ctor_set(v___x_103_, 0, v___x_107_);
v___x_110_ = v___x_103_;
goto v_reusejp_109_;
}
else
{
lean_object* v_reuseFailAlloc_111_; 
v_reuseFailAlloc_111_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_111_, 0, v___x_107_);
lean_ctor_set(v_reuseFailAlloc_111_, 1, v___x_108_);
v___x_110_ = v_reuseFailAlloc_111_;
goto v_reusejp_109_;
}
v_reusejp_109_:
{
return v___x_110_;
}
}
else
{
lean_object* v_k_x27_112_; size_t v___x_113_; size_t v___x_114_; uint8_t v___x_115_; 
v_k_x27_112_ = lean_array_fget_borrowed(v_ks_100_, v_x_97_);
v___x_113_ = lean_ptr_addr(v_x_98_);
v___x_114_ = lean_ptr_addr(v_k_x27_112_);
v___x_115_ = lean_usize_dec_eq(v___x_113_, v___x_114_);
if (v___x_115_ == 0)
{
lean_object* v___x_117_; 
if (v_isShared_104_ == 0)
{
v___x_117_ = v___x_103_;
goto v_reusejp_116_;
}
else
{
lean_object* v_reuseFailAlloc_121_; 
v_reuseFailAlloc_121_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_121_, 0, v_ks_100_);
lean_ctor_set(v_reuseFailAlloc_121_, 1, v_vs_101_);
v___x_117_ = v_reuseFailAlloc_121_;
goto v_reusejp_116_;
}
v_reusejp_116_:
{
lean_object* v___x_118_; lean_object* v___x_119_; 
v___x_118_ = lean_unsigned_to_nat(1u);
v___x_119_ = lean_nat_add(v_x_97_, v___x_118_);
lean_dec(v_x_97_);
v_x_96_ = v___x_117_;
v_x_97_ = v___x_119_;
goto _start;
}
}
else
{
lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_125_; 
v___x_122_ = lean_array_fset(v_ks_100_, v_x_97_, v_x_98_);
v___x_123_ = lean_array_fset(v_vs_101_, v_x_97_, v_x_99_);
lean_dec(v_x_97_);
if (v_isShared_104_ == 0)
{
lean_ctor_set(v___x_103_, 1, v___x_123_);
lean_ctor_set(v___x_103_, 0, v___x_122_);
v___x_125_ = v___x_103_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_126_; 
v_reuseFailAlloc_126_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_126_, 0, v___x_122_);
lean_ctor_set(v_reuseFailAlloc_126_, 1, v___x_123_);
v___x_125_ = v_reuseFailAlloc_126_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
return v___x_125_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__4___redArg(lean_object* v_n_128_, lean_object* v_k_129_, lean_object* v_v_130_){
_start:
{
lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_131_ = lean_unsigned_to_nat(0u);
v___x_132_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__4_spec__5___redArg(v_n_128_, v___x_131_, v_k_129_, v_v_130_);
return v___x_132_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_133_; 
v___x_133_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___redArg(lean_object* v_x_134_, size_t v_x_135_, size_t v_x_136_, lean_object* v_x_137_, lean_object* v_x_138_){
_start:
{
if (lean_ptr_tag(v_x_134_) == 0)
{
lean_object* v_es_139_; size_t v___x_140_; size_t v___x_141_; lean_object* v_j_142_; lean_object* v___x_143_; uint8_t v___x_144_; 
v_es_139_ = lean_ctor_get(v_x_134_, 0);
v___x_140_ = ((size_t)31ULL);
v___x_141_ = lean_usize_land(v_x_135_, v___x_140_);
v_j_142_ = lean_usize_to_nat(v___x_141_);
v___x_143_ = lean_array_get_size(v_es_139_);
v___x_144_ = lean_nat_dec_lt(v_j_142_, v___x_143_);
if (v___x_144_ == 0)
{
lean_dec(v_j_142_);
lean_dec(v_x_138_);
lean_dec_ref(v_x_137_);
return v_x_134_;
}
else
{
lean_object* v___x_146_; uint8_t v_isShared_147_; uint8_t v_isSharedCheck_186_; 
lean_inc_ref(v_es_139_);
v_isSharedCheck_186_ = !lean_is_exclusive(v_x_134_);
if (v_isSharedCheck_186_ == 0)
{
lean_object* v_unused_187_; 
v_unused_187_ = lean_ctor_get(v_x_134_, 0);
lean_dec(v_unused_187_);
v___x_146_ = v_x_134_;
v_isShared_147_ = v_isSharedCheck_186_;
goto v_resetjp_145_;
}
else
{
lean_dec(v_x_134_);
v___x_146_ = lean_box(0);
v_isShared_147_ = v_isSharedCheck_186_;
goto v_resetjp_145_;
}
v_resetjp_145_:
{
lean_object* v_xs_148_; lean_object* v_v_149_; lean_object* v___x_150_; lean_object* v_xs_x27_151_; lean_object* v___y_153_; 
v_xs_148_ = lean_ensure_exclusive_array(v_es_139_);
v_v_149_ = lean_array_fget_borrowed(v_xs_148_, v_j_142_);
v___x_150_ = lean_box(0);
v_xs_x27_151_ = lean_array_fset_exclusive_no_dec(v_xs_148_, v_j_142_, v___x_150_);
switch(lean_obj_tag(v_v_149_))
{
case 0:
{
lean_object* v_key_158_; lean_object* v_val_159_; lean_object* v___x_161_; uint8_t v_isShared_162_; uint8_t v_isSharedCheck_171_; 
v_key_158_ = lean_ctor_get(v_v_149_, 0);
v_val_159_ = lean_ctor_get(v_v_149_, 1);
v_isSharedCheck_171_ = !lean_is_exclusive(v_v_149_);
if (v_isSharedCheck_171_ == 0)
{
v___x_161_ = v_v_149_;
v_isShared_162_ = v_isSharedCheck_171_;
goto v_resetjp_160_;
}
else
{
lean_inc(v_val_159_);
lean_inc(v_key_158_);
lean_dec(v_v_149_);
v___x_161_ = lean_box(0);
v_isShared_162_ = v_isSharedCheck_171_;
goto v_resetjp_160_;
}
v_resetjp_160_:
{
size_t v___x_163_; size_t v___x_164_; uint8_t v___x_165_; 
v___x_163_ = lean_ptr_addr(v_x_137_);
v___x_164_ = lean_ptr_addr(v_key_158_);
v___x_165_ = lean_usize_dec_eq(v___x_163_, v___x_164_);
if (v___x_165_ == 0)
{
lean_object* v___x_166_; lean_object* v___x_167_; 
lean_del_object(v___x_161_);
v___x_166_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_158_, v_val_159_, v_x_137_, v_x_138_);
v___x_167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_167_, 0, v___x_166_);
v___y_153_ = v___x_167_;
goto v___jp_152_;
}
else
{
lean_object* v___x_169_; 
lean_dec(v_val_159_);
lean_dec(v_key_158_);
if (v_isShared_162_ == 0)
{
lean_ctor_set(v___x_161_, 1, v_x_138_);
lean_ctor_set(v___x_161_, 0, v_x_137_);
v___x_169_ = v___x_161_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v_x_137_);
lean_ctor_set(v_reuseFailAlloc_170_, 1, v_x_138_);
v___x_169_ = v_reuseFailAlloc_170_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
v___y_153_ = v___x_169_;
goto v___jp_152_;
}
}
}
}
case 1:
{
lean_object* v_node_172_; lean_object* v___x_174_; uint8_t v_isShared_175_; uint8_t v_isSharedCheck_184_; 
v_node_172_ = lean_ctor_get(v_v_149_, 0);
v_isSharedCheck_184_ = !lean_is_exclusive(v_v_149_);
if (v_isSharedCheck_184_ == 0)
{
v___x_174_ = v_v_149_;
v_isShared_175_ = v_isSharedCheck_184_;
goto v_resetjp_173_;
}
else
{
lean_inc(v_node_172_);
lean_dec(v_v_149_);
v___x_174_ = lean_box(0);
v_isShared_175_ = v_isSharedCheck_184_;
goto v_resetjp_173_;
}
v_resetjp_173_:
{
size_t v___x_176_; size_t v___x_177_; size_t v___x_178_; size_t v___x_179_; lean_object* v___x_180_; lean_object* v___x_182_; 
v___x_176_ = ((size_t)5ULL);
v___x_177_ = lean_usize_shift_right(v_x_135_, v___x_176_);
v___x_178_ = ((size_t)1ULL);
v___x_179_ = lean_usize_add(v_x_136_, v___x_178_);
v___x_180_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___redArg(v_node_172_, v___x_177_, v___x_179_, v_x_137_, v_x_138_);
if (v_isShared_175_ == 0)
{
lean_ctor_set(v___x_174_, 0, v___x_180_);
v___x_182_ = v___x_174_;
goto v_reusejp_181_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v___x_180_);
v___x_182_ = v_reuseFailAlloc_183_;
goto v_reusejp_181_;
}
v_reusejp_181_:
{
v___y_153_ = v___x_182_;
goto v___jp_152_;
}
}
}
case 2:
{
lean_object* v___x_185_; 
v___x_185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_185_, 0, v_x_137_);
lean_ctor_set(v___x_185_, 1, v_x_138_);
v___y_153_ = v___x_185_;
goto v___jp_152_;
}
default: LEAN_UNREACHABLE();
}
v___jp_152_:
{
lean_object* v___x_154_; lean_object* v___x_156_; 
v___x_154_ = lean_array_fset(v_xs_x27_151_, v_j_142_, v___y_153_);
lean_dec(v_j_142_);
if (v_isShared_147_ == 0)
{
lean_ctor_set(v___x_146_, 0, v___x_154_);
v___x_156_ = v___x_146_;
goto v_reusejp_155_;
}
else
{
lean_object* v_reuseFailAlloc_157_; 
v_reuseFailAlloc_157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_157_, 0, v___x_154_);
v___x_156_ = v_reuseFailAlloc_157_;
goto v_reusejp_155_;
}
v_reusejp_155_:
{
return v___x_156_;
}
}
}
}
}
else
{
lean_object* v_ks_188_; lean_object* v_vs_189_; lean_object* v___x_191_; uint8_t v_isShared_192_; uint8_t v_isSharedCheck_207_; 
v_ks_188_ = lean_ctor_get(v_x_134_, 0);
v_vs_189_ = lean_ctor_get(v_x_134_, 1);
v_isSharedCheck_207_ = !lean_is_exclusive(v_x_134_);
if (v_isSharedCheck_207_ == 0)
{
v___x_191_ = v_x_134_;
v_isShared_192_ = v_isSharedCheck_207_;
goto v_resetjp_190_;
}
else
{
lean_inc(v_vs_189_);
lean_inc(v_ks_188_);
lean_dec(v_x_134_);
v___x_191_ = lean_box(0);
v_isShared_192_ = v_isSharedCheck_207_;
goto v_resetjp_190_;
}
v_resetjp_190_:
{
lean_object* v___x_194_; 
if (v_isShared_192_ == 0)
{
v___x_194_ = v___x_191_;
goto v_reusejp_193_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v_ks_188_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v_vs_189_);
v___x_194_ = v_reuseFailAlloc_206_;
goto v_reusejp_193_;
}
v_reusejp_193_:
{
lean_object* v_newNode_195_; size_t v___x_196_; uint8_t v___x_197_; 
v_newNode_195_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__4___redArg(v___x_194_, v_x_137_, v_x_138_);
v___x_196_ = ((size_t)7ULL);
v___x_197_ = lean_usize_dec_le(v___x_196_, v_x_136_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; lean_object* v___x_199_; uint8_t v___x_200_; 
v___x_198_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_195_);
v___x_199_ = lean_unsigned_to_nat(4u);
v___x_200_ = lean_nat_dec_lt(v___x_198_, v___x_199_);
lean_dec(v___x_198_);
if (v___x_200_ == 0)
{
lean_object* v_ks_201_; lean_object* v_vs_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; 
v_ks_201_ = lean_ctor_get(v_newNode_195_, 0);
lean_inc_ref(v_ks_201_);
v_vs_202_ = lean_ctor_get(v_newNode_195_, 1);
lean_inc_ref(v_vs_202_);
lean_dec_ref(v_newNode_195_);
v___x_203_ = lean_unsigned_to_nat(0u);
v___x_204_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___redArg___closed__0);
v___x_205_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__5___redArg(v_x_136_, v_ks_201_, v_vs_202_, v___x_203_, v___x_204_);
lean_dec_ref(v_vs_202_);
lean_dec_ref(v_ks_201_);
return v___x_205_;
}
else
{
return v_newNode_195_;
}
}
else
{
return v_newNode_195_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__5___redArg(size_t v_depth_208_, lean_object* v_keys_209_, lean_object* v_vals_210_, lean_object* v_i_211_, lean_object* v_entries_212_){
_start:
{
lean_object* v___x_213_; uint8_t v___x_214_; 
v___x_213_ = lean_array_get_size(v_keys_209_);
v___x_214_ = lean_nat_dec_lt(v_i_211_, v___x_213_);
if (v___x_214_ == 0)
{
lean_dec(v_i_211_);
return v_entries_212_;
}
else
{
lean_object* v_k_215_; lean_object* v_v_216_; size_t v___x_217_; size_t v___x_218_; size_t v___x_219_; uint64_t v___x_220_; size_t v_h_221_; size_t v___x_222_; lean_object* v___x_223_; size_t v___x_224_; size_t v___x_225_; size_t v___x_226_; size_t v_h_227_; lean_object* v___x_228_; lean_object* v___x_229_; 
v_k_215_ = lean_array_fget_borrowed(v_keys_209_, v_i_211_);
v_v_216_ = lean_array_fget_borrowed(v_vals_210_, v_i_211_);
v___x_217_ = lean_ptr_addr(v_k_215_);
v___x_218_ = ((size_t)3ULL);
v___x_219_ = lean_usize_shift_right(v___x_217_, v___x_218_);
v___x_220_ = lean_usize_to_uint64(v___x_219_);
v_h_221_ = lean_uint64_to_usize(v___x_220_);
v___x_222_ = ((size_t)5ULL);
v___x_223_ = lean_unsigned_to_nat(1u);
v___x_224_ = ((size_t)1ULL);
v___x_225_ = lean_usize_sub(v_depth_208_, v___x_224_);
v___x_226_ = lean_usize_mul(v___x_222_, v___x_225_);
v_h_227_ = lean_usize_shift_right(v_h_221_, v___x_226_);
v___x_228_ = lean_nat_add(v_i_211_, v___x_223_);
lean_dec(v_i_211_);
lean_inc(v_v_216_);
lean_inc(v_k_215_);
v___x_229_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___redArg(v_entries_212_, v_h_227_, v_depth_208_, v_k_215_, v_v_216_);
v_i_211_ = v___x_228_;
v_entries_212_ = v___x_229_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_231_, lean_object* v_keys_232_, lean_object* v_vals_233_, lean_object* v_i_234_, lean_object* v_entries_235_){
_start:
{
size_t v_depth_boxed_236_; lean_object* v_res_237_; 
v_depth_boxed_236_ = lean_unbox_usize(v_depth_231_);
lean_dec(v_depth_231_);
v_res_237_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__5___redArg(v_depth_boxed_236_, v_keys_232_, v_vals_233_, v_i_234_, v_entries_235_);
lean_dec_ref(v_vals_233_);
lean_dec_ref(v_keys_232_);
return v_res_237_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___redArg___boxed(lean_object* v_x_238_, lean_object* v_x_239_, lean_object* v_x_240_, lean_object* v_x_241_, lean_object* v_x_242_){
_start:
{
size_t v_x_4468__boxed_243_; size_t v_x_4469__boxed_244_; lean_object* v_res_245_; 
v_x_4468__boxed_243_ = lean_unbox_usize(v_x_239_);
lean_dec(v_x_239_);
v_x_4469__boxed_244_ = lean_unbox_usize(v_x_240_);
lean_dec(v_x_240_);
v_res_245_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___redArg(v_x_238_, v_x_4468__boxed_243_, v_x_4469__boxed_244_, v_x_241_, v_x_242_);
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1___redArg(lean_object* v_x_246_, lean_object* v_x_247_, lean_object* v_x_248_){
_start:
{
size_t v___x_249_; size_t v___x_250_; size_t v___x_251_; uint64_t v___x_252_; size_t v___x_253_; size_t v___x_254_; lean_object* v___x_255_; 
v___x_249_ = lean_ptr_addr(v_x_247_);
v___x_250_ = ((size_t)3ULL);
v___x_251_ = lean_usize_shift_right(v___x_249_, v___x_250_);
v___x_252_ = lean_usize_to_uint64(v___x_251_);
v___x_253_ = lean_uint64_to_usize(v___x_252_);
v___x_254_ = ((size_t)1ULL);
v___x_255_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___redArg(v_x_246_, v___x_253_, v___x_254_, v_x_247_, v_x_248_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_256_, lean_object* v_vals_257_, lean_object* v_k_258_, lean_object* v_miss_259_, size_t v_i_260_){
_start:
{
size_t v___x_261_; uint8_t v___x_262_; 
v___x_261_ = lean_array_size(v_keys_256_);
v___x_262_ = lean_usize_dec_lt(v_i_260_, v___x_261_);
if (v___x_262_ == 0)
{
lean_inc(v_miss_259_);
return v_miss_259_;
}
else
{
lean_object* v_key_263_; size_t v___x_264_; size_t v___x_265_; uint8_t v___x_266_; 
v_key_263_ = lean_array_uget_borrowed(v_keys_256_, v_i_260_);
v___x_264_ = lean_ptr_addr(v_k_258_);
v___x_265_ = lean_ptr_addr(v_key_263_);
v___x_266_ = lean_usize_dec_eq(v___x_264_, v___x_265_);
if (v___x_266_ == 0)
{
size_t v___x_267_; size_t v___x_268_; 
v___x_267_ = ((size_t)1ULL);
v___x_268_ = lean_usize_add(v_i_260_, v___x_267_);
v_i_260_ = v___x_268_;
goto _start;
}
else
{
lean_object* v___x_270_; lean_object* v___x_271_; 
v___x_270_ = lean_array_uget_borrowed(v_vals_257_, v_i_260_);
lean_inc(v___x_270_);
v___x_271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_271_, 0, v___x_270_);
return v___x_271_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_272_, lean_object* v_vals_273_, lean_object* v_k_274_, lean_object* v_miss_275_, lean_object* v_i_276_){
_start:
{
size_t v_i_boxed_277_; lean_object* v_res_278_; 
v_i_boxed_277_ = lean_unbox_usize(v_i_276_);
lean_dec(v_i_276_);
v_res_278_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0_spec__1___redArg(v_keys_272_, v_vals_273_, v_k_274_, v_miss_275_, v_i_boxed_277_);
lean_dec(v_miss_275_);
lean_dec_ref(v_k_274_);
lean_dec_ref(v_vals_273_);
lean_dec_ref(v_keys_272_);
return v_res_278_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0___redArg(lean_object* v_x_279_, size_t v_x_280_, lean_object* v_x_281_){
_start:
{
if (lean_ptr_tag(v_x_279_) == 0)
{
lean_object* v_es_282_; lean_object* v___x_283_; size_t v___x_284_; size_t v___x_285_; lean_object* v_j_286_; lean_object* v___x_287_; 
v_es_282_ = lean_ctor_get(v_x_279_, 0);
v___x_283_ = lean_box(2);
v___x_284_ = ((size_t)31ULL);
v___x_285_ = lean_usize_land(v_x_280_, v___x_284_);
v_j_286_ = lean_usize_to_nat(v___x_285_);
v___x_287_ = lean_array_get_borrowed(v___x_283_, v_es_282_, v_j_286_);
lean_dec(v_j_286_);
switch(lean_obj_tag(v___x_287_))
{
case 0:
{
lean_object* v_key_288_; lean_object* v_val_289_; size_t v___x_290_; size_t v___x_291_; uint8_t v___x_292_; 
v_key_288_ = lean_ctor_get(v___x_287_, 0);
v_val_289_ = lean_ctor_get(v___x_287_, 1);
v___x_290_ = lean_ptr_addr(v_x_281_);
v___x_291_ = lean_ptr_addr(v_key_288_);
v___x_292_ = lean_usize_dec_eq(v___x_290_, v___x_291_);
if (v___x_292_ == 0)
{
lean_object* v___x_293_; 
v___x_293_ = lean_box(0);
return v___x_293_;
}
else
{
lean_object* v___x_294_; 
lean_inc(v_val_289_);
v___x_294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_294_, 0, v_val_289_);
return v___x_294_;
}
}
case 1:
{
lean_object* v_node_295_; size_t v___x_296_; size_t v___x_297_; 
v_node_295_ = lean_ctor_get(v___x_287_, 0);
v___x_296_ = ((size_t)5ULL);
v___x_297_ = lean_usize_shift_right(v_x_280_, v___x_296_);
v_x_279_ = v_node_295_;
v_x_280_ = v___x_297_;
goto _start;
}
case 2:
{
lean_object* v___x_299_; 
v___x_299_ = lean_box(0);
return v___x_299_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_300_; lean_object* v_vs_301_; lean_object* v___x_302_; size_t v_i_303_; lean_object* v___x_304_; 
v_ks_300_ = lean_ctor_get(v_x_279_, 0);
v_vs_301_ = lean_ctor_get(v_x_279_, 1);
v___x_302_ = lean_box(0);
v_i_303_ = ((size_t)0ULL);
v___x_304_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0_spec__1___redArg(v_ks_300_, v_vs_301_, v_x_281_, v___x_302_, v_i_303_);
return v___x_304_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_305_, lean_object* v_x_306_, lean_object* v_x_307_){
_start:
{
size_t v_x_4669__boxed_308_; lean_object* v_res_309_; 
v_x_4669__boxed_308_ = lean_unbox_usize(v_x_306_);
lean_dec(v_x_306_);
v_res_309_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0___redArg(v_x_305_, v_x_4669__boxed_308_, v_x_307_);
lean_dec_ref(v_x_307_);
lean_dec_ref(v_x_305_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0___redArg(lean_object* v_x_310_, lean_object* v_x_311_){
_start:
{
size_t v___x_312_; size_t v___x_313_; size_t v___x_314_; uint64_t v___x_315_; size_t v___x_316_; lean_object* v___x_317_; 
v___x_312_ = lean_ptr_addr(v_x_311_);
v___x_313_ = ((size_t)3ULL);
v___x_314_ = lean_usize_shift_right(v___x_312_, v___x_313_);
v___x_315_ = lean_usize_to_uint64(v___x_314_);
v___x_316_ = lean_uint64_to_usize(v___x_315_);
v___x_317_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0___redArg(v_x_310_, v___x_316_, v_x_311_);
return v___x_317_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0___redArg___boxed(lean_object* v_x_318_, lean_object* v_x_319_){
_start:
{
lean_object* v_res_320_; 
v_res_320_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0___redArg(v_x_318_, v_x_319_);
lean_dec_ref(v_x_319_);
lean_dec_ref(v_x_318_);
return v_res_320_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getReflCmpThm_x3f___redArg(lean_object* v_op_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_){
_start:
{
lean_object* v___x_328_; lean_object* v_reflCmpMap_329_; lean_object* v___x_330_; 
v___x_328_ = lean_st_ref_get(v_a_322_);
v_reflCmpMap_329_ = lean_ctor_get(v___x_328_, 9);
lean_inc_ref(v_reflCmpMap_329_);
lean_dec(v___x_328_);
v___x_330_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0___redArg(v_reflCmpMap_329_, v_op_321_);
lean_dec_ref(v_reflCmpMap_329_);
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
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_ReflCmp_0__Lean_Meta_Grind_getReflCmpThm_x3f_go_x3f(v_op_321_, v_a_323_, v_a_324_, v_a_325_, v_a_326_);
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
v___x_355_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1___redArg(v_reflCmpMap_345_, v_op_321_, v___y_333_);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 9, v___x_355_);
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
lean_ctor_set(v_reuseFailAlloc_360_, 8, v_lawfulEqCmpMap_344_);
lean_ctor_set(v_reuseFailAlloc_360_, 9, v___x_355_);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getReflCmpThm_x3f___redArg___boxed(lean_object* v_op_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_){
_start:
{
lean_object* v_res_369_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getReflCmpThm_x3f___redArg(v_op_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_, v_a_367_);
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
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getReflCmpThm_x3f(lean_object* v_op_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_, lean_object* v_a_379_){
_start:
{
return l_Lean_Meta_Grind_getReflCmpThm_x3f___redArg(v_op_370_, v_a_373_, v_a_376_, v_a_377_, v_a_378_, v_a_379_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getReflCmpThm_x3f___boxed(lean_object* v_op_383_, lean_object* v_a_384_, lean_object* v_a_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_){
_start:
{
lean_object* v_res_394_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getReflCmpThm_x3f(v_op_383_, v_a_384_, v_a_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_, v_a_392_);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0(lean_object* v_00_u03b2_395_, lean_object* v_x_396_, lean_object* v_x_397_){
_start:
{
lean_object* v___x_398_; 
v___x_398_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0___redArg(v_x_396_, v_x_397_);
return v___x_398_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0___boxed(lean_object* v_00_u03b2_399_, lean_object* v_x_400_, lean_object* v_x_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0(v_00_u03b2_399_, v_x_400_, v_x_401_);
lean_dec_ref(v_x_401_);
lean_dec_ref(v_x_400_);
return v_res_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1(lean_object* v_00_u03b2_403_, lean_object* v_x_404_, lean_object* v_x_405_, lean_object* v_x_406_){
_start:
{
lean_object* v___x_407_; 
v___x_407_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1___redArg(v_x_404_, v_x_405_, v_x_406_);
return v___x_407_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0(lean_object* v_00_u03b2_408_, lean_object* v_x_409_, size_t v_x_410_, lean_object* v_x_411_){
_start:
{
lean_object* v___x_412_; 
v___x_412_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0___redArg(v_x_409_, v_x_410_, v_x_411_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_413_, lean_object* v_x_414_, lean_object* v_x_415_, lean_object* v_x_416_){
_start:
{
size_t v_x_4804__boxed_417_; lean_object* v_res_418_; 
v_x_4804__boxed_417_ = lean_unbox_usize(v_x_415_);
lean_dec(v_x_415_);
v_res_418_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0(v_00_u03b2_413_, v_x_414_, v_x_4804__boxed_417_, v_x_416_);
lean_dec_ref(v_x_416_);
lean_dec_ref(v_x_414_);
return v_res_418_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2(lean_object* v_00_u03b2_419_, lean_object* v_x_420_, size_t v_x_421_, size_t v_x_422_, lean_object* v_x_423_, lean_object* v_x_424_){
_start:
{
lean_object* v___x_425_; 
v___x_425_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___redArg(v_x_420_, v_x_421_, v_x_422_, v_x_423_, v_x_424_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2___boxed(lean_object* v_00_u03b2_426_, lean_object* v_x_427_, lean_object* v_x_428_, lean_object* v_x_429_, lean_object* v_x_430_, lean_object* v_x_431_){
_start:
{
size_t v_x_4815__boxed_432_; size_t v_x_4816__boxed_433_; lean_object* v_res_434_; 
v_x_4815__boxed_432_ = lean_unbox_usize(v_x_428_);
lean_dec(v_x_428_);
v_x_4816__boxed_433_ = lean_unbox_usize(v_x_429_);
lean_dec(v_x_429_);
v_res_434_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2(v_00_u03b2_426_, v_x_427_, v_x_4815__boxed_432_, v_x_4816__boxed_433_, v_x_430_, v_x_431_);
return v_res_434_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_435_, lean_object* v_keys_436_, lean_object* v_vals_437_, lean_object* v_heq_438_, lean_object* v_k_439_, lean_object* v_miss_440_, size_t v_i_441_){
_start:
{
lean_object* v___x_442_; 
v___x_442_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0_spec__1___redArg(v_keys_436_, v_vals_437_, v_k_439_, v_miss_440_, v_i_441_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_443_, lean_object* v_keys_444_, lean_object* v_vals_445_, lean_object* v_heq_446_, lean_object* v_k_447_, lean_object* v_miss_448_, lean_object* v_i_449_){
_start:
{
size_t v_i_boxed_450_; lean_object* v_res_451_; 
v_i_boxed_450_ = lean_unbox_usize(v_i_449_);
lean_dec(v_i_449_);
v_res_451_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__0_spec__0_spec__1(v_00_u03b2_443_, v_keys_444_, v_vals_445_, v_heq_446_, v_k_447_, v_miss_448_, v_i_boxed_450_);
lean_dec(v_miss_448_);
lean_dec_ref(v_k_447_);
lean_dec_ref(v_vals_445_);
lean_dec_ref(v_keys_444_);
return v_res_451_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_452_, lean_object* v_n_453_, lean_object* v_k_454_, lean_object* v_v_455_){
_start:
{
lean_object* v___x_456_; 
v___x_456_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__4___redArg(v_n_453_, v_k_454_, v_v_455_);
return v___x_456_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_457_, size_t v_depth_458_, lean_object* v_keys_459_, lean_object* v_vals_460_, lean_object* v_heq_461_, lean_object* v_i_462_, lean_object* v_entries_463_){
_start:
{
lean_object* v___x_464_; 
v___x_464_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__5___redArg(v_depth_458_, v_keys_459_, v_vals_460_, v_i_462_, v_entries_463_);
return v___x_464_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_465_, lean_object* v_depth_466_, lean_object* v_keys_467_, lean_object* v_vals_468_, lean_object* v_heq_469_, lean_object* v_i_470_, lean_object* v_entries_471_){
_start:
{
size_t v_depth_boxed_472_; lean_object* v_res_473_; 
v_depth_boxed_472_ = lean_unbox_usize(v_depth_466_);
lean_dec(v_depth_466_);
v_res_473_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__5(v_00_u03b2_465_, v_depth_boxed_472_, v_keys_467_, v_vals_468_, v_heq_469_, v_i_470_, v_entries_471_);
lean_dec_ref(v_vals_468_);
lean_dec_ref(v_keys_467_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_474_, lean_object* v_x_475_, lean_object* v_x_476_, lean_object* v_x_477_, lean_object* v_x_478_){
_start:
{
lean_object* v___x_479_; 
v___x_479_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_getReflCmpThm_x3f_spec__1_spec__2_spec__4_spec__5___redArg(v_x_475_, v_x_476_, v_x_477_, v_x_478_);
return v___x_479_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateReflCmp(lean_object* v_e_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_){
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
struct lean_results_1 _res = l_Lean_Meta_Grind_getReflCmpThm_x3f___redArg(v_val_493_, v_a_484_, v_a_487_, v_a_488_, v_a_489_, v_a_490_);
v___y_494_ = _res.v0;
v___y_495_ = _res.v1;
}
if (v___y_495_ == 0)
{
if (lean_obj_tag(v___y_494_) == 1)
{
lean_object* v_val_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___y_500_; uint8_t v___y_501_; 
v_val_496_ = lean_ctor_get(v___y_494_, 0);
lean_inc(v_val_496_);
lean_dec_ref_known(v___y_494_, 1);
v___x_497_ = l_Lean_Expr_appFn_x21(v_e_480_);
v___x_498_ = l_Lean_Expr_appArg_x21(v___x_497_);
lean_dec_ref(v___x_497_);
v___x_499_ = l_Lean_Expr_appArg_x21(v_e_480_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v___x_498_, v___x_499_, v_a_481_);
v___y_500_ = _res.v0;
v___y_501_ = _res.v1;
}
if (v___y_501_ == 0)
{
uint8_t v___x_502_; 
v___x_502_ = lean_unbox(v___y_500_);
lean_dec(v___y_500_);
if (v___x_502_ == 0)
{
lean_object* v___x_503_; uint8_t v_tag_504_; 
lean_dec_ref(v___x_499_);
lean_dec_ref(v___x_498_);
lean_dec(v_val_496_);
lean_dec_ref(v_e_480_);
v___x_503_ = lean_box(0);
v_tag_504_ = 0;
struct lean_results_1 _res = {v___x_503_, v_tag_504_};
return _res;
}
else
{
lean_object* v___y_505_; uint8_t v___y_506_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getOrderingEqExpr___redArg(v_a_485_);
v___y_505_ = _res.v0;
v___y_506_ = _res.v1;
}
if (v___y_506_ == 0)
{
lean_object* v___x_507_; 
lean_inc_ref(v___x_499_);
lean_inc_ref(v___x_498_);
v___x_507_ = lean_grind_mk_eq_proof(v___x_498_, v___x_499_, v_a_481_, v_a_482_, v_a_483_, v_a_484_, v_a_485_, v_a_486_, v_a_487_, v_a_488_, v_a_489_, v_a_490_);
if (lean_ptr_tag(v___x_507_) == 0)
{
lean_object* v_a_508_; lean_object* v___x_509_; uint8_t v___x_510_; 
v_a_508_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_a_508_);
lean_dec_ref_known(v___x_507_, 1);
v___x_509_ = l_Lean_mkApp3(v_val_496_, v___x_498_, v___x_499_, v_a_508_);
v___x_510_ = 0;
return l_Lean_Meta_Grind_pushEqCore___redArg(v_e_480_, v___y_505_, v___x_509_, v___x_510_, v_a_481_, v_a_483_, v_a_487_, v_a_488_, v_a_489_, v_a_490_);
}
else
{
lean_object* v_a_513_; uint8_t v_tag_514_; 
lean_dec(v___y_505_);
lean_dec_ref(v___x_499_);
lean_dec_ref(v___x_498_);
lean_dec(v_val_496_);
lean_dec_ref(v_e_480_);
v_a_513_ = lean_ctor_get(v___x_507_, 0);
lean_inc(v_a_513_);
lean_dec_ref_known(v___x_507_, 1);
v_tag_514_ = 1;
struct lean_results_1 _res = {v_a_513_, v_tag_514_};
return _res;
}
}
else
{
uint8_t v_tag_515_; 
lean_dec_ref(v___x_499_);
lean_dec_ref(v___x_498_);
lean_dec(v_val_496_);
lean_dec_ref(v_e_480_);
v_tag_515_ = 1;
struct lean_results_1 _res = {v___y_505_, v_tag_515_};
return _res;
}
}
}
else
{
uint8_t v_tag_516_; 
lean_dec_ref(v___x_499_);
lean_dec_ref(v___x_498_);
lean_dec(v_val_496_);
lean_dec_ref(v_e_480_);
v_tag_516_ = 1;
struct lean_results_1 _res = {v___y_500_, v_tag_516_};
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateReflCmp___boxed(lean_object* v_e_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_, lean_object* v_a_533_){
_start:
{
lean_object* v_res_534_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateReflCmp(v_e_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_, v_a_531_, v_a_532_);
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
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_SynthInstance(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_ReflCmp(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_ReflCmp(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_SynthInstance(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_ReflCmp(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_ReflCmp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_ReflCmp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_ReflCmp(builtin);
}
#ifdef __cplusplus
}
#endif
