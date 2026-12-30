// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.AC.Internalize
// Imports: public import Lean.Meta.Tactic.Grind.AC.Util import Lean.Meta.Tactic.Grind.AC.DenoteExpr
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
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_AC_ACM_getStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_AC_addTermOpId___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_AC_acExt;
struct lean_results_1 l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_AC_getOpId_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_AC_isOp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_AC_mkVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_AC_modifyStruct___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_AC_Internalize_0__Lean_Meta_Grind_AC_isParentSameOpApp___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Internalize_0__Lean_Meta_Grind_AC_isParentSameOpApp___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_AC_Internalize_0__Lean_Meta_Grind_AC_isParentSameOpApp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Internalize_0__Lean_Meta_Grind_AC_isParentSameOpApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_reify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_reify___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__4_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_internalize___lam__0(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_internalize___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_AC_Expr_denoteExpr___at___00Lean_Meta_Grind_AC_internalize_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_AC_Expr_denoteExpr___at___00Lean_Meta_Grind_AC_internalize_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_AC_internalize___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Meta_Grind_AC_internalize___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_AC_internalize___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_AC_internalize___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ac"};
static const lean_object* l_Lean_Meta_Grind_AC_internalize___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_AC_internalize___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_AC_internalize___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "internalize"};
static const lean_object* l_Lean_Meta_Grind_AC_internalize___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_AC_internalize___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_AC_internalize___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_AC_internalize___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_AC_internalize___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_AC_internalize___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_AC_internalize___closed__1_value),LEAN_SCALAR_PTR_LITERAL(9, 156, 240, 157, 146, 53, 54, 12)}};
static const lean_ctor_object l_Lean_Meta_Grind_AC_internalize___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_AC_internalize___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_AC_internalize___closed__2_value),LEAN_SCALAR_PTR_LITERAL(148, 182, 35, 4, 116, 197, 166, 64)}};
static const lean_object* l_Lean_Meta_Grind_AC_internalize___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_AC_internalize___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_AC_internalize___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Grind_AC_internalize___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_AC_internalize___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_AC_internalize___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_AC_internalize___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Grind_AC_internalize___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_AC_internalize___closed__5_value;
static lean_once_cell_t l_Lean_Meta_Grind_AC_internalize___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_AC_internalize___closed__6;
static const lean_string_object l_Lean_Meta_Grind_AC_internalize___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_Lean_Meta_Grind_AC_internalize___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_AC_internalize___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Grind_AC_internalize___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_AC_internalize___closed__8;
static const lean_string_object l_Lean_Meta_Grind_AC_internalize___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "] "};
static const lean_object* l_Lean_Meta_Grind_AC_internalize___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_AC_internalize___closed__9_value;
static lean_once_cell_t l_Lean_Meta_Grind_AC_internalize___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_AC_internalize___closed__10;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_internalize___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__4_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_AC_Internalize_0__Lean_Meta_Grind_AC_isParentSameOpApp___redArg(lean_object* v_parent_x3f_1_, lean_object* v_op_2_){
_start:
{
if (lean_obj_tag(v_parent_x3f_1_) == 1)
{
lean_object* v_val_4_; uint8_t v___x_5_; 
v_val_4_ = lean_ctor_get(v_parent_x3f_1_, 0);
v___x_5_ = l_Lean_Expr_isApp(v_val_4_);
if (v___x_5_ == 0)
{
uint8_t v_tag_6_; lean_object* v___x_7_; 
v_tag_6_ = 0;
v___x_7_ = lean_box(v___x_5_);
struct lean_results_1 _res = {v___x_7_, v_tag_6_};
return _res;
}
else
{
lean_object* v___x_8_; uint8_t v___x_9_; 
v___x_8_ = l_Lean_Expr_appFn_x21(v_val_4_);
v___x_9_ = l_Lean_Expr_isApp(v___x_8_);
if (v___x_9_ == 0)
{
uint8_t v_tag_10_; lean_object* v___x_11_; 
lean_dec_ref(v___x_8_);
v_tag_10_ = 0;
v___x_11_ = lean_box(v___x_9_);
struct lean_results_1 _res = {v___x_11_, v_tag_10_};
return _res;
}
else
{
lean_object* v___x_12_; size_t v___x_13_; size_t v___x_14_; uint8_t v___x_15_; uint8_t v_tag_16_; lean_object* v___x_17_; 
v___x_12_ = l_Lean_Expr_appFn_x21(v___x_8_);
lean_dec_ref(v___x_8_);
v___x_13_ = lean_ptr_addr(v___x_12_);
lean_dec_ref(v___x_12_);
v___x_14_ = lean_ptr_addr(v_op_2_);
v___x_15_ = lean_usize_dec_eq(v___x_13_, v___x_14_);
v_tag_16_ = 0;
v___x_17_ = lean_box(v___x_15_);
struct lean_results_1 _res = {v___x_17_, v_tag_16_};
return _res;
}
}
}
else
{
uint8_t v___x_18_; uint8_t v_tag_19_; lean_object* v___x_20_; 
v___x_18_ = 0;
v_tag_19_ = 0;
v___x_20_ = lean_box(v___x_18_);
struct lean_results_1 _res = {v___x_20_, v_tag_19_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Internalize_0__Lean_Meta_Grind_AC_isParentSameOpApp___redArg___boxed(lean_object* v_parent_x3f_21_, lean_object* v_op_22_, lean_object* v_a_23_){
_start:
{
lean_object* v_res_24_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_AC_Internalize_0__Lean_Meta_Grind_AC_isParentSameOpApp___redArg(v_parent_x3f_21_, v_op_22_);
v_res_24_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_24_, 0, _res.v0);
}
lean_dec_ref(v_op_22_);
lean_dec(v_parent_x3f_21_);
return v_res_24_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_AC_Internalize_0__Lean_Meta_Grind_AC_isParentSameOpApp(lean_object* v_parent_x3f_25_, lean_object* v_op_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_AC_Internalize_0__Lean_Meta_Grind_AC_isParentSameOpApp___redArg(v_parent_x3f_25_, v_op_26_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_AC_Internalize_0__Lean_Meta_Grind_AC_isParentSameOpApp___boxed(lean_object* v_parent_x3f_40_, lean_object* v_op_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_){
_start:
{
lean_object* v_res_53_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_AC_Internalize_0__Lean_Meta_Grind_AC_isParentSameOpApp(v_parent_x3f_40_, v_op_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_, v_a_51_);
v_res_53_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_53_, 0, _res.v0);
}
lean_dec(v_a_51_);
lean_dec_ref(v_a_50_);
lean_dec(v_a_49_);
lean_dec_ref(v_a_48_);
lean_dec(v_a_47_);
lean_dec_ref(v_a_46_);
lean_dec(v_a_45_);
lean_dec_ref(v_a_44_);
lean_dec(v_a_43_);
lean_dec(v_a_42_);
lean_dec_ref(v_op_41_);
lean_dec(v_parent_x3f_40_);
return v_res_53_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_reify(lean_object* v_e_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_){
_start:
{
lean_object* v___y_67_; uint8_t v___y_68_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_isOp_x3f(v_e_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_);
v___y_67_ = _res.v0;
v___y_68_ = _res.v1;
}
if (v___y_68_ == 0)
{
if (lean_obj_tag(v___y_67_) == 1)
{
lean_object* v_val_69_; lean_object* v_fst_70_; lean_object* v_snd_71_; lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_83_; 
lean_dec_ref(v_e_54_);
v_val_69_ = lean_ctor_get(v___y_67_, 0);
lean_inc(v_val_69_);
lean_dec_ref_known(v___y_67_, 1);
v_fst_70_ = lean_ctor_get(v_val_69_, 0);
v_snd_71_ = lean_ctor_get(v_val_69_, 1);
v_isSharedCheck_83_ = !lean_is_exclusive(v_val_69_);
if (v_isSharedCheck_83_ == 0)
{
v___x_73_ = v_val_69_;
v_isShared_74_ = v_isSharedCheck_83_;
goto v_resetjp_72_;
}
else
{
lean_inc(v_snd_71_);
lean_inc(v_fst_70_);
lean_dec(v_val_69_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_83_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
lean_object* v___y_75_; uint8_t v___y_76_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_reify(v_fst_70_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_);
v___y_75_ = _res.v0;
v___y_76_ = _res.v1;
}
if (v___y_76_ == 0)
{
lean_object* v___y_77_; uint8_t v___y_78_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_reify(v_snd_71_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_);
v___y_77_ = _res.v0;
v___y_78_ = _res.v1;
}
if (v___y_78_ == 0)
{
lean_object* v___x_80_; 
if (v_isShared_74_ == 0)
{
lean_ctor_set_tag(v___x_73_, 1);
lean_ctor_set(v___x_73_, 1, v___y_77_);
lean_ctor_set(v___x_73_, 0, v___y_75_);
v___x_80_ = v___x_73_;
goto v_reusejp_79_;
}
else
{
lean_object* v_reuseFailAlloc_82_; 
v_reuseFailAlloc_82_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_82_, 0, v___y_75_);
lean_ctor_set(v_reuseFailAlloc_82_, 1, v___y_77_);
v___x_80_ = v_reuseFailAlloc_82_;
goto v_reusejp_79_;
}
v_reusejp_79_:
{
uint8_t v_tag_81_; 
v_tag_81_ = 0;
struct lean_results_1 _res = {v___x_80_, v_tag_81_};
return _res;
}
}
else
{
lean_dec(v___y_75_);
lean_del_object(v___x_73_);
struct lean_results_1 _res = {v___y_77_, v___y_78_};
return _res;
}
}
else
{
lean_del_object(v___x_73_);
lean_dec(v_snd_71_);
struct lean_results_1 _res = {v___y_75_, v___y_76_};
return _res;
}
}
}
else
{
lean_object* v___y_84_; uint8_t v___y_85_; 
lean_dec(v___y_67_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_mkVar(v_e_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_);
v___y_84_ = _res.v0;
v___y_85_ = _res.v1;
}
if (v___y_85_ == 0)
{
lean_object* v___x_86_; uint8_t v_tag_87_; 
v___x_86_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_86_, 0, v___y_84_);
v_tag_87_ = 0;
struct lean_results_1 _res = {v___x_86_, v_tag_87_};
return _res;
}
else
{
uint8_t v_tag_88_; 
v_tag_88_ = 1;
struct lean_results_1 _res = {v___y_84_, v_tag_88_};
return _res;
}
}
}
else
{
uint8_t v_tag_89_; 
lean_dec_ref(v_e_54_);
v_tag_89_ = 1;
struct lean_results_1 _res = {v___y_67_, v_tag_89_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_reify___boxed(lean_object* v_e_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_){
_start:
{
lean_object* v_res_103_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_reify(v_e_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_);
v_res_103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_103_, 0, _res.v0);
}
lean_dec(v_a_101_);
lean_dec_ref(v_a_100_);
lean_dec(v_a_99_);
lean_dec_ref(v_a_98_);
lean_dec(v_a_97_);
lean_dec_ref(v_a_96_);
lean_dec(v_a_95_);
lean_dec_ref(v_a_94_);
lean_dec(v_a_93_);
lean_dec(v_a_92_);
lean_dec(v_a_91_);
return v_res_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__4_spec__8___redArg(lean_object* v_x_104_, lean_object* v_x_105_, lean_object* v_x_106_, lean_object* v_x_107_){
_start:
{
lean_object* v_ks_108_; lean_object* v_vs_109_; lean_object* v___x_111_; uint8_t v_isShared_112_; uint8_t v_isSharedCheck_135_; 
v_ks_108_ = lean_ctor_get(v_x_104_, 0);
v_vs_109_ = lean_ctor_get(v_x_104_, 1);
v_isSharedCheck_135_ = !lean_is_exclusive(v_x_104_);
if (v_isSharedCheck_135_ == 0)
{
v___x_111_ = v_x_104_;
v_isShared_112_ = v_isSharedCheck_135_;
goto v_resetjp_110_;
}
else
{
lean_inc(v_vs_109_);
lean_inc(v_ks_108_);
lean_dec(v_x_104_);
v___x_111_ = lean_box(0);
v_isShared_112_ = v_isSharedCheck_135_;
goto v_resetjp_110_;
}
v_resetjp_110_:
{
lean_object* v___x_113_; uint8_t v___x_114_; 
v___x_113_ = lean_array_get_size(v_ks_108_);
v___x_114_ = lean_nat_dec_lt(v_x_105_, v___x_113_);
if (v___x_114_ == 0)
{
lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_118_; 
lean_dec(v_x_105_);
v___x_115_ = lean_array_push(v_ks_108_, v_x_106_);
v___x_116_ = lean_array_push(v_vs_109_, v_x_107_);
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 1, v___x_116_);
lean_ctor_set(v___x_111_, 0, v___x_115_);
v___x_118_ = v___x_111_;
goto v_reusejp_117_;
}
else
{
lean_object* v_reuseFailAlloc_119_; 
v_reuseFailAlloc_119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_119_, 0, v___x_115_);
lean_ctor_set(v_reuseFailAlloc_119_, 1, v___x_116_);
v___x_118_ = v_reuseFailAlloc_119_;
goto v_reusejp_117_;
}
v_reusejp_117_:
{
return v___x_118_;
}
}
else
{
lean_object* v_k_x27_120_; size_t v___x_121_; size_t v___x_122_; uint8_t v___x_123_; 
v_k_x27_120_ = lean_array_fget_borrowed(v_ks_108_, v_x_105_);
v___x_121_ = lean_ptr_addr(v_x_106_);
v___x_122_ = lean_ptr_addr(v_k_x27_120_);
v___x_123_ = lean_usize_dec_eq(v___x_121_, v___x_122_);
if (v___x_123_ == 0)
{
lean_object* v___x_125_; 
if (v_isShared_112_ == 0)
{
v___x_125_ = v___x_111_;
goto v_reusejp_124_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v_ks_108_);
lean_ctor_set(v_reuseFailAlloc_129_, 1, v_vs_109_);
v___x_125_ = v_reuseFailAlloc_129_;
goto v_reusejp_124_;
}
v_reusejp_124_:
{
lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_126_ = lean_unsigned_to_nat(1u);
v___x_127_ = lean_nat_add(v_x_105_, v___x_126_);
lean_dec(v_x_105_);
v_x_104_ = v___x_125_;
v_x_105_ = v___x_127_;
goto _start;
}
}
else
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_133_; 
v___x_130_ = lean_array_fset(v_ks_108_, v_x_105_, v_x_106_);
v___x_131_ = lean_array_fset(v_vs_109_, v_x_105_, v_x_107_);
lean_dec(v_x_105_);
if (v_isShared_112_ == 0)
{
lean_ctor_set(v___x_111_, 1, v___x_131_);
lean_ctor_set(v___x_111_, 0, v___x_130_);
v___x_133_ = v___x_111_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_130_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v___x_131_);
v___x_133_ = v_reuseFailAlloc_134_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
return v___x_133_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__4___redArg(lean_object* v_n_136_, lean_object* v_k_137_, lean_object* v_v_138_){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; 
v___x_139_ = lean_unsigned_to_nat(0u);
v___x_140_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__4_spec__8___redArg(v_n_136_, v___x_139_, v_k_137_, v_v_138_);
return v___x_140_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_141_; 
v___x_141_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_141_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___redArg(lean_object* v_x_142_, size_t v_x_143_, size_t v_x_144_, lean_object* v_x_145_, lean_object* v_x_146_){
_start:
{
if (lean_ptr_tag(v_x_142_) == 0)
{
lean_object* v_es_147_; size_t v___x_148_; size_t v___x_149_; lean_object* v_j_150_; lean_object* v___x_151_; uint8_t v___x_152_; 
v_es_147_ = lean_ctor_get(v_x_142_, 0);
v___x_148_ = ((size_t)31ULL);
v___x_149_ = lean_usize_land(v_x_143_, v___x_148_);
v_j_150_ = lean_usize_to_nat(v___x_149_);
v___x_151_ = lean_array_get_size(v_es_147_);
v___x_152_ = lean_nat_dec_lt(v_j_150_, v___x_151_);
if (v___x_152_ == 0)
{
lean_dec(v_j_150_);
lean_dec(v_x_146_);
lean_dec_ref(v_x_145_);
return v_x_142_;
}
else
{
lean_object* v___x_154_; uint8_t v_isShared_155_; uint8_t v_isSharedCheck_194_; 
lean_inc_ref(v_es_147_);
v_isSharedCheck_194_ = !lean_is_exclusive(v_x_142_);
if (v_isSharedCheck_194_ == 0)
{
lean_object* v_unused_195_; 
v_unused_195_ = lean_ctor_get(v_x_142_, 0);
lean_dec(v_unused_195_);
v___x_154_ = v_x_142_;
v_isShared_155_ = v_isSharedCheck_194_;
goto v_resetjp_153_;
}
else
{
lean_dec(v_x_142_);
v___x_154_ = lean_box(0);
v_isShared_155_ = v_isSharedCheck_194_;
goto v_resetjp_153_;
}
v_resetjp_153_:
{
lean_object* v_xs_156_; lean_object* v_v_157_; lean_object* v___x_158_; lean_object* v_xs_x27_159_; lean_object* v___y_161_; 
v_xs_156_ = lean_ensure_exclusive_array(v_es_147_);
v_v_157_ = lean_array_fget_borrowed(v_xs_156_, v_j_150_);
v___x_158_ = lean_box(0);
v_xs_x27_159_ = lean_array_fset_exclusive_no_dec(v_xs_156_, v_j_150_, v___x_158_);
switch(lean_obj_tag(v_v_157_))
{
case 0:
{
lean_object* v_key_166_; lean_object* v_val_167_; lean_object* v___x_169_; uint8_t v_isShared_170_; uint8_t v_isSharedCheck_179_; 
v_key_166_ = lean_ctor_get(v_v_157_, 0);
v_val_167_ = lean_ctor_get(v_v_157_, 1);
v_isSharedCheck_179_ = !lean_is_exclusive(v_v_157_);
if (v_isSharedCheck_179_ == 0)
{
v___x_169_ = v_v_157_;
v_isShared_170_ = v_isSharedCheck_179_;
goto v_resetjp_168_;
}
else
{
lean_inc(v_val_167_);
lean_inc(v_key_166_);
lean_dec(v_v_157_);
v___x_169_ = lean_box(0);
v_isShared_170_ = v_isSharedCheck_179_;
goto v_resetjp_168_;
}
v_resetjp_168_:
{
size_t v___x_171_; size_t v___x_172_; uint8_t v___x_173_; 
v___x_171_ = lean_ptr_addr(v_x_145_);
v___x_172_ = lean_ptr_addr(v_key_166_);
v___x_173_ = lean_usize_dec_eq(v___x_171_, v___x_172_);
if (v___x_173_ == 0)
{
lean_object* v___x_174_; lean_object* v___x_175_; 
lean_del_object(v___x_169_);
v___x_174_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_166_, v_val_167_, v_x_145_, v_x_146_);
v___x_175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_175_, 0, v___x_174_);
v___y_161_ = v___x_175_;
goto v___jp_160_;
}
else
{
lean_object* v___x_177_; 
lean_dec(v_val_167_);
lean_dec(v_key_166_);
if (v_isShared_170_ == 0)
{
lean_ctor_set(v___x_169_, 1, v_x_146_);
lean_ctor_set(v___x_169_, 0, v_x_145_);
v___x_177_ = v___x_169_;
goto v_reusejp_176_;
}
else
{
lean_object* v_reuseFailAlloc_178_; 
v_reuseFailAlloc_178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_178_, 0, v_x_145_);
lean_ctor_set(v_reuseFailAlloc_178_, 1, v_x_146_);
v___x_177_ = v_reuseFailAlloc_178_;
goto v_reusejp_176_;
}
v_reusejp_176_:
{
v___y_161_ = v___x_177_;
goto v___jp_160_;
}
}
}
}
case 1:
{
lean_object* v_node_180_; lean_object* v___x_182_; uint8_t v_isShared_183_; uint8_t v_isSharedCheck_192_; 
v_node_180_ = lean_ctor_get(v_v_157_, 0);
v_isSharedCheck_192_ = !lean_is_exclusive(v_v_157_);
if (v_isSharedCheck_192_ == 0)
{
v___x_182_ = v_v_157_;
v_isShared_183_ = v_isSharedCheck_192_;
goto v_resetjp_181_;
}
else
{
lean_inc(v_node_180_);
lean_dec(v_v_157_);
v___x_182_ = lean_box(0);
v_isShared_183_ = v_isSharedCheck_192_;
goto v_resetjp_181_;
}
v_resetjp_181_:
{
size_t v___x_184_; size_t v___x_185_; size_t v___x_186_; size_t v___x_187_; lean_object* v___x_188_; lean_object* v___x_190_; 
v___x_184_ = ((size_t)5ULL);
v___x_185_ = lean_usize_shift_right(v_x_143_, v___x_184_);
v___x_186_ = ((size_t)1ULL);
v___x_187_ = lean_usize_add(v_x_144_, v___x_186_);
v___x_188_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___redArg(v_node_180_, v___x_185_, v___x_187_, v_x_145_, v_x_146_);
if (v_isShared_183_ == 0)
{
lean_ctor_set(v___x_182_, 0, v___x_188_);
v___x_190_ = v___x_182_;
goto v_reusejp_189_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v___x_188_);
v___x_190_ = v_reuseFailAlloc_191_;
goto v_reusejp_189_;
}
v_reusejp_189_:
{
v___y_161_ = v___x_190_;
goto v___jp_160_;
}
}
}
case 2:
{
lean_object* v___x_193_; 
v___x_193_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_193_, 0, v_x_145_);
lean_ctor_set(v___x_193_, 1, v_x_146_);
v___y_161_ = v___x_193_;
goto v___jp_160_;
}
default: LEAN_UNREACHABLE();
}
v___jp_160_:
{
lean_object* v___x_162_; lean_object* v___x_164_; 
v___x_162_ = lean_array_fset(v_xs_x27_159_, v_j_150_, v___y_161_);
lean_dec(v_j_150_);
if (v_isShared_155_ == 0)
{
lean_ctor_set(v___x_154_, 0, v___x_162_);
v___x_164_ = v___x_154_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_165_; 
v_reuseFailAlloc_165_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_165_, 0, v___x_162_);
v___x_164_ = v_reuseFailAlloc_165_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
return v___x_164_;
}
}
}
}
}
else
{
lean_object* v_ks_196_; lean_object* v_vs_197_; lean_object* v___x_199_; uint8_t v_isShared_200_; uint8_t v_isSharedCheck_215_; 
v_ks_196_ = lean_ctor_get(v_x_142_, 0);
v_vs_197_ = lean_ctor_get(v_x_142_, 1);
v_isSharedCheck_215_ = !lean_is_exclusive(v_x_142_);
if (v_isSharedCheck_215_ == 0)
{
v___x_199_ = v_x_142_;
v_isShared_200_ = v_isSharedCheck_215_;
goto v_resetjp_198_;
}
else
{
lean_inc(v_vs_197_);
lean_inc(v_ks_196_);
lean_dec(v_x_142_);
v___x_199_ = lean_box(0);
v_isShared_200_ = v_isSharedCheck_215_;
goto v_resetjp_198_;
}
v_resetjp_198_:
{
lean_object* v___x_202_; 
if (v_isShared_200_ == 0)
{
v___x_202_ = v___x_199_;
goto v_reusejp_201_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v_ks_196_);
lean_ctor_set(v_reuseFailAlloc_214_, 1, v_vs_197_);
v___x_202_ = v_reuseFailAlloc_214_;
goto v_reusejp_201_;
}
v_reusejp_201_:
{
lean_object* v_newNode_203_; size_t v___x_204_; uint8_t v___x_205_; 
v_newNode_203_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__4___redArg(v___x_202_, v_x_145_, v_x_146_);
v___x_204_ = ((size_t)7ULL);
v___x_205_ = lean_usize_dec_le(v___x_204_, v_x_144_);
if (v___x_205_ == 0)
{
lean_object* v___x_206_; lean_object* v___x_207_; uint8_t v___x_208_; 
v___x_206_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_203_);
v___x_207_ = lean_unsigned_to_nat(4u);
v___x_208_ = lean_nat_dec_lt(v___x_206_, v___x_207_);
lean_dec(v___x_206_);
if (v___x_208_ == 0)
{
lean_object* v_ks_209_; lean_object* v_vs_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; 
v_ks_209_ = lean_ctor_get(v_newNode_203_, 0);
lean_inc_ref(v_ks_209_);
v_vs_210_ = lean_ctor_get(v_newNode_203_, 1);
lean_inc_ref(v_vs_210_);
lean_dec_ref(v_newNode_203_);
v___x_211_ = lean_unsigned_to_nat(0u);
v___x_212_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___redArg___closed__0);
v___x_213_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__5___redArg(v_x_144_, v_ks_209_, v_vs_210_, v___x_211_, v___x_212_);
lean_dec_ref(v_vs_210_);
lean_dec_ref(v_ks_209_);
return v___x_213_;
}
else
{
return v_newNode_203_;
}
}
else
{
return v_newNode_203_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__5___redArg(size_t v_depth_216_, lean_object* v_keys_217_, lean_object* v_vals_218_, lean_object* v_i_219_, lean_object* v_entries_220_){
_start:
{
lean_object* v___x_221_; uint8_t v___x_222_; 
v___x_221_ = lean_array_get_size(v_keys_217_);
v___x_222_ = lean_nat_dec_lt(v_i_219_, v___x_221_);
if (v___x_222_ == 0)
{
lean_dec(v_i_219_);
return v_entries_220_;
}
else
{
lean_object* v_k_223_; lean_object* v_v_224_; size_t v___x_225_; size_t v___x_226_; size_t v___x_227_; uint64_t v___x_228_; size_t v_h_229_; size_t v___x_230_; lean_object* v___x_231_; size_t v___x_232_; size_t v___x_233_; size_t v___x_234_; size_t v_h_235_; lean_object* v___x_236_; lean_object* v___x_237_; 
v_k_223_ = lean_array_fget_borrowed(v_keys_217_, v_i_219_);
v_v_224_ = lean_array_fget_borrowed(v_vals_218_, v_i_219_);
v___x_225_ = lean_ptr_addr(v_k_223_);
v___x_226_ = ((size_t)3ULL);
v___x_227_ = lean_usize_shift_right(v___x_225_, v___x_226_);
v___x_228_ = lean_usize_to_uint64(v___x_227_);
v_h_229_ = lean_uint64_to_usize(v___x_228_);
v___x_230_ = ((size_t)5ULL);
v___x_231_ = lean_unsigned_to_nat(1u);
v___x_232_ = ((size_t)1ULL);
v___x_233_ = lean_usize_sub(v_depth_216_, v___x_232_);
v___x_234_ = lean_usize_mul(v___x_230_, v___x_233_);
v_h_235_ = lean_usize_shift_right(v_h_229_, v___x_234_);
v___x_236_ = lean_nat_add(v_i_219_, v___x_231_);
lean_dec(v_i_219_);
lean_inc(v_v_224_);
lean_inc(v_k_223_);
v___x_237_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___redArg(v_entries_220_, v_h_235_, v_depth_216_, v_k_223_, v_v_224_);
v_i_219_ = v___x_236_;
v_entries_220_ = v___x_237_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_239_, lean_object* v_keys_240_, lean_object* v_vals_241_, lean_object* v_i_242_, lean_object* v_entries_243_){
_start:
{
size_t v_depth_boxed_244_; lean_object* v_res_245_; 
v_depth_boxed_244_ = lean_unbox_usize(v_depth_239_);
lean_dec(v_depth_239_);
v_res_245_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__5___redArg(v_depth_boxed_244_, v_keys_240_, v_vals_241_, v_i_242_, v_entries_243_);
lean_dec_ref(v_vals_241_);
lean_dec_ref(v_keys_240_);
return v_res_245_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___redArg___boxed(lean_object* v_x_246_, lean_object* v_x_247_, lean_object* v_x_248_, lean_object* v_x_249_, lean_object* v_x_250_){
_start:
{
size_t v_x_35624__boxed_251_; size_t v_x_35625__boxed_252_; lean_object* v_res_253_; 
v_x_35624__boxed_251_ = lean_unbox_usize(v_x_247_);
lean_dec(v_x_247_);
v_x_35625__boxed_252_ = lean_unbox_usize(v_x_248_);
lean_dec(v_x_248_);
v_res_253_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___redArg(v_x_246_, v_x_35624__boxed_251_, v_x_35625__boxed_252_, v_x_249_, v_x_250_);
return v_res_253_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1___redArg(lean_object* v_x_254_, lean_object* v_x_255_, lean_object* v_x_256_){
_start:
{
size_t v___x_257_; size_t v___x_258_; size_t v___x_259_; uint64_t v___x_260_; size_t v___x_261_; size_t v___x_262_; lean_object* v___x_263_; 
v___x_257_ = lean_ptr_addr(v_x_255_);
v___x_258_ = ((size_t)3ULL);
v___x_259_ = lean_usize_shift_right(v___x_257_, v___x_258_);
v___x_260_ = lean_usize_to_uint64(v___x_259_);
v___x_261_ = lean_uint64_to_usize(v___x_260_);
v___x_262_ = ((size_t)1ULL);
v___x_263_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___redArg(v_x_254_, v___x_261_, v___x_262_, v_x_255_, v_x_256_);
return v___x_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_internalize___lam__0(lean_object* v_e_264_, lean_object* v_a_265_, uint8_t v___x_266_, lean_object* v_s_267_){
_start:
{
lean_object* v_id_268_; lean_object* v_type_269_; lean_object* v_u_270_; lean_object* v_op_271_; lean_object* v_neutral_x3f_272_; lean_object* v_assocInst_273_; lean_object* v_idempotentInst_x3f_274_; lean_object* v_commInst_x3f_275_; lean_object* v_neutralInst_x3f_276_; lean_object* v_nextId_277_; lean_object* v_vars_278_; lean_object* v_varMap_279_; lean_object* v_denote_280_; lean_object* v_denoteEntries_281_; lean_object* v_queue_282_; lean_object* v_basis_283_; lean_object* v_diseqs_284_; lean_object* v___x_286_; uint8_t v_isShared_287_; uint8_t v_isSharedCheck_294_; 
v_id_268_ = lean_ctor_get(v_s_267_, 0);
v_type_269_ = lean_ctor_get(v_s_267_, 1);
v_u_270_ = lean_ctor_get(v_s_267_, 2);
v_op_271_ = lean_ctor_get(v_s_267_, 3);
v_neutral_x3f_272_ = lean_ctor_get(v_s_267_, 4);
v_assocInst_273_ = lean_ctor_get(v_s_267_, 5);
v_idempotentInst_x3f_274_ = lean_ctor_get(v_s_267_, 6);
v_commInst_x3f_275_ = lean_ctor_get(v_s_267_, 7);
v_neutralInst_x3f_276_ = lean_ctor_get(v_s_267_, 8);
v_nextId_277_ = lean_ctor_get(v_s_267_, 9);
v_vars_278_ = lean_ctor_get(v_s_267_, 10);
v_varMap_279_ = lean_ctor_get(v_s_267_, 11);
v_denote_280_ = lean_ctor_get(v_s_267_, 12);
v_denoteEntries_281_ = lean_ctor_get(v_s_267_, 13);
v_queue_282_ = lean_ctor_get(v_s_267_, 14);
v_basis_283_ = lean_ctor_get(v_s_267_, 15);
v_diseqs_284_ = lean_ctor_get(v_s_267_, 16);
v_isSharedCheck_294_ = !lean_is_exclusive(v_s_267_);
if (v_isSharedCheck_294_ == 0)
{
v___x_286_ = v_s_267_;
v_isShared_287_ = v_isSharedCheck_294_;
goto v_resetjp_285_;
}
else
{
lean_inc(v_diseqs_284_);
lean_inc(v_basis_283_);
lean_inc(v_queue_282_);
lean_inc(v_denoteEntries_281_);
lean_inc(v_denote_280_);
lean_inc(v_varMap_279_);
lean_inc(v_vars_278_);
lean_inc(v_nextId_277_);
lean_inc(v_neutralInst_x3f_276_);
lean_inc(v_commInst_x3f_275_);
lean_inc(v_idempotentInst_x3f_274_);
lean_inc(v_assocInst_273_);
lean_inc(v_neutral_x3f_272_);
lean_inc(v_op_271_);
lean_inc(v_u_270_);
lean_inc(v_type_269_);
lean_inc(v_id_268_);
lean_dec(v_s_267_);
v___x_286_ = lean_box(0);
v_isShared_287_ = v_isSharedCheck_294_;
goto v_resetjp_285_;
}
v_resetjp_285_:
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_292_; 
lean_inc_ref(v_a_265_);
lean_inc_ref(v_e_264_);
v___x_288_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1___redArg(v_denote_280_, v_e_264_, v_a_265_);
v___x_289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_289_, 0, v_e_264_);
lean_ctor_set(v___x_289_, 1, v_a_265_);
v___x_290_ = l_Lean_PersistentArray_push___redArg(v_denoteEntries_281_, v___x_289_);
if (v_isShared_287_ == 0)
{
lean_ctor_set(v___x_286_, 13, v___x_290_);
lean_ctor_set(v___x_286_, 12, v___x_288_);
v___x_292_ = v___x_286_;
goto v_reusejp_291_;
}
else
{
lean_object* v_reuseFailAlloc_293_; 
v_reuseFailAlloc_293_ = lean_alloc_ctor(0, 17, 1);
lean_ctor_set(v_reuseFailAlloc_293_, 0, v_id_268_);
lean_ctor_set(v_reuseFailAlloc_293_, 1, v_type_269_);
lean_ctor_set(v_reuseFailAlloc_293_, 2, v_u_270_);
lean_ctor_set(v_reuseFailAlloc_293_, 3, v_op_271_);
lean_ctor_set(v_reuseFailAlloc_293_, 4, v_neutral_x3f_272_);
lean_ctor_set(v_reuseFailAlloc_293_, 5, v_assocInst_273_);
lean_ctor_set(v_reuseFailAlloc_293_, 6, v_idempotentInst_x3f_274_);
lean_ctor_set(v_reuseFailAlloc_293_, 7, v_commInst_x3f_275_);
lean_ctor_set(v_reuseFailAlloc_293_, 8, v_neutralInst_x3f_276_);
lean_ctor_set(v_reuseFailAlloc_293_, 9, v_nextId_277_);
lean_ctor_set(v_reuseFailAlloc_293_, 10, v_vars_278_);
lean_ctor_set(v_reuseFailAlloc_293_, 11, v_varMap_279_);
lean_ctor_set(v_reuseFailAlloc_293_, 12, v___x_288_);
lean_ctor_set(v_reuseFailAlloc_293_, 13, v___x_290_);
lean_ctor_set(v_reuseFailAlloc_293_, 14, v_queue_282_);
lean_ctor_set(v_reuseFailAlloc_293_, 15, v_basis_283_);
lean_ctor_set(v_reuseFailAlloc_293_, 16, v_diseqs_284_);
v___x_292_ = v_reuseFailAlloc_293_;
goto v_reusejp_291_;
}
v_reusejp_291_:
{
lean_ctor_set_uint8(v___x_292_, sizeof(void*)*17, v___x_266_);
return v___x_292_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_internalize___lam__0___boxed(lean_object* v_e_295_, lean_object* v_a_296_, lean_object* v___x_297_, lean_object* v_s_298_){
_start:
{
uint8_t v___x_35805__boxed_299_; lean_object* v_res_300_; 
v___x_35805__boxed_299_ = lean_unbox(v___x_297_);
v_res_300_ = l_Lean_Meta_Grind_AC_internalize___lam__0(v_e_295_, v_a_296_, v___x_35805__boxed_299_, v_s_298_);
return v_res_300_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3_spec__5(lean_object* v_msgData_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_){
_start:
{
lean_object* v___x_307_; lean_object* v_env_308_; uint8_t v___x_309_; lean_object* v_env_310_; lean_object* v___x_311_; lean_object* v_toCold_312_; lean_object* v_mctx_313_; lean_object* v_lctx_314_; lean_object* v_options_315_; lean_object* v___x_316_; lean_object* v___x_317_; uint8_t v_tag_318_; 
v___x_307_ = lean_st_ref_get(v___y_305_);
v_env_308_ = lean_ctor_get(v___x_307_, 0);
lean_inc_ref(v_env_308_);
lean_dec(v___x_307_);
v___x_309_ = 0;
v_env_310_ = l_Lean_Environment_setRecordingDeps(v_env_308_, v___x_309_);
v___x_311_ = lean_st_ref_get(v___y_303_);
v_toCold_312_ = lean_ctor_get(v___y_304_, 0);
v_mctx_313_ = lean_ctor_get(v___x_311_, 0);
lean_inc_ref(v_mctx_313_);
lean_dec(v___x_311_);
v_lctx_314_ = lean_ctor_get(v___y_302_, 2);
v_options_315_ = lean_ctor_get(v_toCold_312_, 2);
lean_inc_ref(v_options_315_);
lean_inc_ref(v_lctx_314_);
v___x_316_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_316_, 0, v_env_310_);
lean_ctor_set(v___x_316_, 1, v_mctx_313_);
lean_ctor_set(v___x_316_, 2, v_lctx_314_);
lean_ctor_set(v___x_316_, 3, v_options_315_);
v___x_317_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_317_, 0, v___x_316_);
lean_ctor_set(v___x_317_, 1, v_msgData_301_);
v_tag_318_ = 0;
struct lean_results_1 _res = {v___x_317_, v_tag_318_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3_spec__5___boxed(lean_object* v_msgData_319_, lean_object* v___y_320_, lean_object* v___y_321_, lean_object* v___y_322_, lean_object* v___y_323_, lean_object* v___y_324_){
_start:
{
lean_object* v_res_325_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3_spec__5(v_msgData_319_, v___y_320_, v___y_321_, v___y_322_, v___y_323_);
v_res_325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_325_, 0, _res.v0);
}
lean_dec(v___y_323_);
lean_dec_ref(v___y_322_);
lean_dec(v___y_321_);
lean_dec_ref(v___y_320_);
return v_res_325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___redArg(lean_object* v_cls_329_, lean_object* v_msg_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_){
_start:
{
lean_object* v_ref_336_; lean_object* v___y_337_; uint8_t v___y_338_; lean_object* v___x_339_; lean_object* v_traceState_340_; lean_object* v_env_341_; lean_object* v_nextMacroScope_342_; lean_object* v_ngen_343_; lean_object* v_auxDeclNGen_344_; lean_object* v_cache_345_; lean_object* v_recordedDeps_346_; lean_object* v_messages_347_; lean_object* v_infoState_348_; lean_object* v_snapshotTasks_349_; lean_object* v___x_351_; uint8_t v_isShared_352_; uint8_t v_isSharedCheck_377_; 
v_ref_336_ = lean_ctor_get(v___y_333_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3_spec__5(v_msg_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_);
v___y_337_ = _res.v0;
v___y_338_ = _res.v1;
}
v___x_339_ = lean_st_ref_take(v___y_334_);
v_traceState_340_ = lean_ctor_get(v___x_339_, 4);
v_env_341_ = lean_ctor_get(v___x_339_, 0);
v_nextMacroScope_342_ = lean_ctor_get(v___x_339_, 1);
v_ngen_343_ = lean_ctor_get(v___x_339_, 2);
v_auxDeclNGen_344_ = lean_ctor_get(v___x_339_, 3);
v_cache_345_ = lean_ctor_get(v___x_339_, 5);
v_recordedDeps_346_ = lean_ctor_get(v___x_339_, 6);
v_messages_347_ = lean_ctor_get(v___x_339_, 7);
v_infoState_348_ = lean_ctor_get(v___x_339_, 8);
v_snapshotTasks_349_ = lean_ctor_get(v___x_339_, 9);
v_isSharedCheck_377_ = !lean_is_exclusive(v___x_339_);
if (v_isSharedCheck_377_ == 0)
{
v___x_351_ = v___x_339_;
v_isShared_352_ = v_isSharedCheck_377_;
goto v_resetjp_350_;
}
else
{
lean_inc(v_snapshotTasks_349_);
lean_inc(v_infoState_348_);
lean_inc(v_messages_347_);
lean_inc(v_recordedDeps_346_);
lean_inc(v_cache_345_);
lean_inc(v_traceState_340_);
lean_inc(v_auxDeclNGen_344_);
lean_inc(v_ngen_343_);
lean_inc(v_nextMacroScope_342_);
lean_inc(v_env_341_);
lean_dec(v___x_339_);
v___x_351_ = lean_box(0);
v_isShared_352_ = v_isSharedCheck_377_;
goto v_resetjp_350_;
}
v_resetjp_350_:
{
uint64_t v_tid_353_; lean_object* v_traces_354_; lean_object* v___x_356_; uint8_t v_isShared_357_; uint8_t v_isSharedCheck_376_; 
v_tid_353_ = lean_ctor_get_uint64(v_traceState_340_, sizeof(void*)*1);
v_traces_354_ = lean_ctor_get(v_traceState_340_, 0);
v_isSharedCheck_376_ = !lean_is_exclusive(v_traceState_340_);
if (v_isSharedCheck_376_ == 0)
{
v___x_356_ = v_traceState_340_;
v_isShared_357_ = v_isSharedCheck_376_;
goto v_resetjp_355_;
}
else
{
lean_inc(v_traces_354_);
lean_dec(v_traceState_340_);
v___x_356_ = lean_box(0);
v_isShared_357_ = v_isSharedCheck_376_;
goto v_resetjp_355_;
}
v_resetjp_355_:
{
lean_object* v___x_358_; lean_object* v___x_359_; double v___x_360_; uint8_t v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_369_; 
v___x_358_ = lean_box(0);
v___x_359_ = lean_box(0);
v___x_360_ = lean_float_of_bits(0ULL);
v___x_361_ = 0;
v___x_362_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___redArg___closed__0));
v___x_363_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_363_, 0, v_cls_329_);
lean_ctor_set(v___x_363_, 1, v___x_359_);
lean_ctor_set(v___x_363_, 2, v___x_362_);
lean_ctor_set_float(v___x_363_, sizeof(void*)*3, v___x_360_);
lean_ctor_set_float(v___x_363_, sizeof(void*)*3 + 8, v___x_360_);
lean_ctor_set_uint8(v___x_363_, sizeof(void*)*3 + 16, v___x_361_);
v___x_364_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___redArg___closed__1));
v___x_365_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_365_, 0, v___x_363_);
lean_ctor_set(v___x_365_, 1, v___y_337_);
lean_ctor_set(v___x_365_, 2, v___x_364_);
lean_inc(v_ref_336_);
v___x_366_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_366_, 0, v_ref_336_);
lean_ctor_set(v___x_366_, 1, v___x_365_);
v___x_367_ = l_Lean_PersistentArray_push___redArg(v_traces_354_, v___x_366_);
if (v_isShared_357_ == 0)
{
lean_ctor_set(v___x_356_, 0, v___x_367_);
v___x_369_ = v___x_356_;
goto v_reusejp_368_;
}
else
{
lean_object* v_reuseFailAlloc_375_; 
v_reuseFailAlloc_375_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_375_, 0, v___x_367_);
lean_ctor_set_uint64(v_reuseFailAlloc_375_, sizeof(void*)*1, v_tid_353_);
v___x_369_ = v_reuseFailAlloc_375_;
goto v_reusejp_368_;
}
v_reusejp_368_:
{
lean_object* v___x_371_; 
if (v_isShared_352_ == 0)
{
lean_ctor_set(v___x_351_, 4, v___x_369_);
v___x_371_ = v___x_351_;
goto v_reusejp_370_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v_env_341_);
lean_ctor_set(v_reuseFailAlloc_374_, 1, v_nextMacroScope_342_);
lean_ctor_set(v_reuseFailAlloc_374_, 2, v_ngen_343_);
lean_ctor_set(v_reuseFailAlloc_374_, 3, v_auxDeclNGen_344_);
lean_ctor_set(v_reuseFailAlloc_374_, 4, v___x_369_);
lean_ctor_set(v_reuseFailAlloc_374_, 5, v_cache_345_);
lean_ctor_set(v_reuseFailAlloc_374_, 6, v_recordedDeps_346_);
lean_ctor_set(v_reuseFailAlloc_374_, 7, v_messages_347_);
lean_ctor_set(v_reuseFailAlloc_374_, 8, v_infoState_348_);
lean_ctor_set(v_reuseFailAlloc_374_, 9, v_snapshotTasks_349_);
v___x_371_ = v_reuseFailAlloc_374_;
goto v_reusejp_370_;
}
v_reusejp_370_:
{
lean_object* v___x_372_; uint8_t v_tag_373_; 
v___x_372_ = lean_st_ref_put(v___y_334_, v___x_371_);
v_tag_373_ = 0;
struct lean_results_1 _res = {v___x_358_, v_tag_373_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___redArg___boxed(lean_object* v_cls_378_, lean_object* v_msg_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_){
_start:
{
lean_object* v_res_385_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___redArg(v_cls_378_, v_msg_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_);
v_res_385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_385_, 0, _res.v0);
}
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
lean_dec(v___y_381_);
lean_dec_ref(v___y_380_);
return v_res_385_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_386_, lean_object* v_k_387_, uint8_t v_miss_388_, size_t v_i_389_){
_start:
{
size_t v___x_390_; uint8_t v___x_391_; 
v___x_390_ = lean_array_size(v_keys_386_);
v___x_391_ = lean_usize_dec_lt(v_i_389_, v___x_390_);
if (v___x_391_ == 0)
{
return v_miss_388_;
}
else
{
lean_object* v_key_392_; size_t v___x_393_; size_t v___x_394_; uint8_t v___x_395_; 
v_key_392_ = lean_array_uget_borrowed(v_keys_386_, v_i_389_);
v___x_393_ = lean_ptr_addr(v_k_387_);
v___x_394_ = lean_ptr_addr(v_key_392_);
v___x_395_ = lean_usize_dec_eq(v___x_393_, v___x_394_);
if (v___x_395_ == 0)
{
size_t v___x_396_; size_t v___x_397_; 
v___x_396_ = ((size_t)1ULL);
v___x_397_ = lean_usize_add(v_i_389_, v___x_396_);
v_i_389_ = v___x_397_;
goto _start;
}
else
{
return v___x_395_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_399_, lean_object* v_k_400_, lean_object* v_miss_401_, lean_object* v_i_402_){
_start:
{
uint8_t v_miss_boxed_403_; size_t v_i_boxed_404_; uint8_t v_res_405_; lean_object* v_r_406_; 
v_miss_boxed_403_ = lean_unbox(v_miss_401_);
v_i_boxed_404_ = lean_unbox_usize(v_i_402_);
lean_dec(v_i_402_);
v_res_405_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0_spec__1___redArg(v_keys_399_, v_k_400_, v_miss_boxed_403_, v_i_boxed_404_);
lean_dec_ref(v_k_400_);
lean_dec_ref(v_keys_399_);
v_r_406_ = lean_box(v_res_405_);
return v_r_406_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0___redArg(lean_object* v_x_407_, size_t v_x_408_, lean_object* v_x_409_){
_start:
{
if (lean_ptr_tag(v_x_407_) == 0)
{
lean_object* v_es_410_; lean_object* v___x_411_; size_t v___x_412_; size_t v___x_413_; lean_object* v_j_414_; lean_object* v___x_415_; 
v_es_410_ = lean_ctor_get(v_x_407_, 0);
v___x_411_ = lean_box(2);
v___x_412_ = ((size_t)31ULL);
v___x_413_ = lean_usize_land(v_x_408_, v___x_412_);
v_j_414_ = lean_usize_to_nat(v___x_413_);
v___x_415_ = lean_array_get_borrowed(v___x_411_, v_es_410_, v_j_414_);
lean_dec(v_j_414_);
switch(lean_obj_tag(v___x_415_))
{
case 0:
{
lean_object* v_key_416_; size_t v___x_417_; size_t v___x_418_; uint8_t v___x_419_; 
v_key_416_ = lean_ctor_get(v___x_415_, 0);
v___x_417_ = lean_ptr_addr(v_x_409_);
v___x_418_ = lean_ptr_addr(v_key_416_);
v___x_419_ = lean_usize_dec_eq(v___x_417_, v___x_418_);
return v___x_419_;
}
case 1:
{
lean_object* v_node_420_; size_t v___x_421_; size_t v___x_422_; 
v_node_420_ = lean_ctor_get(v___x_415_, 0);
v___x_421_ = ((size_t)5ULL);
v___x_422_ = lean_usize_shift_right(v_x_408_, v___x_421_);
v_x_407_ = v_node_420_;
v_x_408_ = v___x_422_;
goto _start;
}
case 2:
{
uint8_t v___x_424_; 
v___x_424_ = 0;
return v___x_424_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_425_; uint8_t v___x_426_; size_t v_i_427_; uint8_t v___x_428_; 
v_ks_425_ = lean_ctor_get(v_x_407_, 0);
v___x_426_ = 0;
v_i_427_ = ((size_t)0ULL);
v___x_428_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0_spec__1___redArg(v_ks_425_, v_x_409_, v___x_426_, v_i_427_);
return v___x_428_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0___redArg___boxed(lean_object* v_x_429_, lean_object* v_x_430_, lean_object* v_x_431_){
_start:
{
size_t v_x_35960__boxed_432_; uint8_t v_res_433_; lean_object* v_r_434_; 
v_x_35960__boxed_432_ = lean_unbox_usize(v_x_430_);
lean_dec(v_x_430_);
v_res_433_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0___redArg(v_x_429_, v_x_35960__boxed_432_, v_x_431_);
lean_dec_ref(v_x_431_);
lean_dec_ref(v_x_429_);
v_r_434_ = lean_box(v_res_433_);
return v_r_434_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0___redArg(lean_object* v_x_435_, lean_object* v_x_436_){
_start:
{
size_t v___x_437_; size_t v___x_438_; size_t v___x_439_; uint64_t v___x_440_; size_t v___x_441_; uint8_t v___x_442_; 
v___x_437_ = lean_ptr_addr(v_x_436_);
v___x_438_ = ((size_t)3ULL);
v___x_439_ = lean_usize_shift_right(v___x_437_, v___x_438_);
v___x_440_ = lean_usize_to_uint64(v___x_439_);
v___x_441_ = lean_uint64_to_usize(v___x_440_);
v___x_442_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0___redArg(v_x_435_, v___x_441_, v_x_436_);
return v___x_442_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0___redArg___boxed(lean_object* v_x_443_, lean_object* v_x_444_){
_start:
{
uint8_t v_res_445_; lean_object* v_r_446_; 
v_res_445_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0___redArg(v_x_443_, v_x_444_);
lean_dec_ref(v_x_444_);
lean_dec_ref(v_x_443_);
v_r_446_ = lean_box(v_res_445_);
return v_r_446_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_AC_Expr_denoteExpr___at___00Lean_Meta_Grind_AC_internalize_spec__2(lean_object* v_e_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_, lean_object* v___y_453_, lean_object* v___y_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_){
_start:
{
if (lean_ptr_tag(v_e_447_) == 0)
{
lean_object* v_x_460_; lean_object* v___x_461_; lean_object* v___y_462_; uint8_t v___y_463_; 
v_x_460_ = lean_ctor_get(v_e_447_, 0);
v___x_461_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_ACM_getStruct(v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, v___y_456_, v___y_457_, v___y_458_);
v___y_462_ = _res.v0;
v___y_463_ = _res.v1;
}
if (v___y_463_ == 0)
{
lean_object* v_vars_464_; lean_object* v_size_465_; uint8_t v___x_466_; 
v_vars_464_ = lean_ctor_get(v___y_462_, 10);
lean_inc_ref(v_vars_464_);
lean_dec(v___y_462_);
v_size_465_ = lean_ctor_get(v_vars_464_, 2);
v___x_466_ = lean_nat_dec_lt(v_x_460_, v_size_465_);
if (v___x_466_ == 0)
{
lean_object* v___x_467_; uint8_t v_tag_468_; 
lean_dec_ref(v_vars_464_);
v___x_467_ = l_outOfBounds___redArg(v___x_461_);
v_tag_468_ = 0;
struct lean_results_1 _res = {v___x_467_, v_tag_468_};
return _res;
}
else
{
lean_object* v___x_469_; uint8_t v_tag_470_; 
v___x_469_ = l_Lean_PersistentArray_get_x21___redArg(v___x_461_, v_vars_464_, v_x_460_);
lean_dec_ref(v_vars_464_);
v_tag_470_ = 0;
struct lean_results_1 _res = {v___x_469_, v_tag_470_};
return _res;
}
}
else
{
uint8_t v_tag_471_; 
v_tag_471_ = 1;
struct lean_results_1 _res = {v___y_462_, v_tag_471_};
return _res;
}
}
else
{
lean_object* v_lhs_472_; lean_object* v_rhs_473_; lean_object* v___y_474_; uint8_t v___y_475_; 
v_lhs_472_ = lean_ctor_get(v_e_447_, 0);
v_rhs_473_ = lean_ctor_get(v_e_447_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_ACM_getStruct(v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, v___y_456_, v___y_457_, v___y_458_);
v___y_474_ = _res.v0;
v___y_475_ = _res.v1;
}
if (v___y_475_ == 0)
{
lean_object* v___y_476_; uint8_t v___y_477_; 
{
struct lean_results_1 _res = l_Lean_Grind_AC_Expr_denoteExpr___at___00Lean_Meta_Grind_AC_internalize_spec__2(v_lhs_472_, v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, v___y_456_, v___y_457_, v___y_458_);
v___y_476_ = _res.v0;
v___y_477_ = _res.v1;
}
if (v___y_477_ == 0)
{
lean_object* v___y_478_; uint8_t v___y_479_; 
{
struct lean_results_1 _res = l_Lean_Grind_AC_Expr_denoteExpr___at___00Lean_Meta_Grind_AC_internalize_spec__2(v_rhs_473_, v___y_448_, v___y_449_, v___y_450_, v___y_451_, v___y_452_, v___y_453_, v___y_454_, v___y_455_, v___y_456_, v___y_457_, v___y_458_);
v___y_478_ = _res.v0;
v___y_479_ = _res.v1;
}
if (v___y_479_ == 0)
{
lean_object* v_op_480_; lean_object* v___x_481_; uint8_t v_tag_482_; 
v_op_480_ = lean_ctor_get(v___y_474_, 3);
lean_inc_ref(v_op_480_);
lean_dec(v___y_474_);
v___x_481_ = l_Lean_mkAppB(v_op_480_, v___y_476_, v___y_478_);
v_tag_482_ = 0;
struct lean_results_1 _res = {v___x_481_, v_tag_482_};
return _res;
}
else
{
lean_dec(v___y_476_);
lean_dec(v___y_474_);
struct lean_results_1 _res = {v___y_478_, v___y_479_};
return _res;
}
}
else
{
lean_dec(v___y_474_);
struct lean_results_1 _res = {v___y_476_, v___y_477_};
return _res;
}
}
else
{
uint8_t v_tag_483_; 
v_tag_483_ = 1;
struct lean_results_1 _res = {v___y_474_, v_tag_483_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_AC_Expr_denoteExpr___at___00Lean_Meta_Grind_AC_internalize_spec__2___boxed(lean_object* v_e_484_, lean_object* v___y_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_){
_start:
{
lean_object* v_res_497_; 
{
struct lean_results_1 _res = l_Lean_Grind_AC_Expr_denoteExpr___at___00Lean_Meta_Grind_AC_internalize_spec__2(v_e_484_, v___y_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_);
v_res_497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_497_, 0, _res.v0);
}
lean_dec(v___y_495_);
lean_dec_ref(v___y_494_);
lean_dec(v___y_493_);
lean_dec_ref(v___y_492_);
lean_dec(v___y_491_);
lean_dec_ref(v___y_490_);
lean_dec(v___y_489_);
lean_dec_ref(v___y_488_);
lean_dec(v___y_487_);
lean_dec(v___y_486_);
lean_dec(v___y_485_);
lean_dec_ref(v_e_484_);
return v_res_497_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_AC_internalize___closed__6(void){
_start:
{
lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_508_ = ((lean_object*)(l_Lean_Meta_Grind_AC_internalize___closed__3));
v___x_509_ = ((lean_object*)(l_Lean_Meta_Grind_AC_internalize___closed__5));
v___x_510_ = l_Lean_Name_append(v___x_509_, v___x_508_);
return v___x_510_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_AC_internalize___closed__8(void){
_start:
{
lean_object* v___x_512_; lean_object* v___x_513_; 
v___x_512_ = ((lean_object*)(l_Lean_Meta_Grind_AC_internalize___closed__7));
v___x_513_ = l_Lean_stringToMessageData(v___x_512_);
return v___x_513_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_AC_internalize___closed__10(void){
_start:
{
lean_object* v___x_515_; lean_object* v___x_516_; 
v___x_515_ = ((lean_object*)(l_Lean_Meta_Grind_AC_internalize___closed__9));
v___x_516_ = l_Lean_stringToMessageData(v___x_515_);
return v___x_516_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_AC_internalize(lean_object* v_e_517_, lean_object* v_parent_x3f_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_){
_start:
{
lean_object* v___y_531_; lean_object* v___y_532_; lean_object* v___y_533_; lean_object* v___y_534_; lean_object* v___y_535_; lean_object* v___y_536_; lean_object* v___y_537_; lean_object* v___y_538_; lean_object* v___y_539_; lean_object* v___y_540_; lean_object* v___y_541_; lean_object* v___y_547_; uint8_t v___y_548_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_521_);
v___y_547_ = _res.v0;
v___y_548_ = _res.v1;
}
if (v___y_548_ == 0)
{
uint8_t v_ac_552_; 
v_ac_552_ = lean_ctor_get_uint8(v___y_547_, sizeof(void*)*19 + 27);
lean_dec(v___y_547_);
if (v_ac_552_ == 0)
{
lean_object* v___x_553_; uint8_t v_tag_554_; 
lean_dec_ref(v_e_517_);
v___x_553_ = lean_box(0);
v_tag_554_ = 0;
struct lean_results_1 _res = {v___x_553_, v_tag_554_};
return _res;
}
else
{
uint8_t v___x_555_; 
v___x_555_ = l_Lean_Expr_isApp(v_e_517_);
if (v___x_555_ == 0)
{
lean_dec_ref(v_e_517_);
goto v___jp_549_;
}
else
{
lean_object* v___x_556_; uint8_t v___x_557_; 
v___x_556_ = l_Lean_Expr_appFn_x21(v_e_517_);
v___x_557_ = l_Lean_Expr_isApp(v___x_556_);
if (v___x_557_ == 0)
{
lean_dec_ref(v___x_556_);
lean_dec_ref(v_e_517_);
goto v___jp_549_;
}
else
{
lean_object* v___x_558_; lean_object* v___y_559_; uint8_t v___y_560_; 
v___x_558_ = l_Lean_Expr_appFn_x21(v___x_556_);
lean_dec_ref(v___x_556_);
lean_inc_ref(v___x_558_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_getOpId_x3f(v___x_558_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_);
v___y_559_ = _res.v0;
v___y_560_ = _res.v1;
}
if (v___y_560_ == 0)
{
if (lean_obj_tag(v___y_559_) == 1)
{
lean_object* v_val_561_; lean_object* v___x_563_; uint8_t v_isShared_564_; uint8_t v_isSharedCheck_607_; 
v_val_561_ = lean_ctor_get(v___y_559_, 0);
v_isSharedCheck_607_ = !lean_is_exclusive(v___y_559_);
if (v_isSharedCheck_607_ == 0)
{
v___x_563_ = v___y_559_;
v_isShared_564_ = v_isSharedCheck_607_;
goto v_resetjp_562_;
}
else
{
lean_inc(v_val_561_);
lean_dec(v___y_559_);
v___x_563_ = lean_box(0);
v_isShared_564_ = v_isSharedCheck_607_;
goto v_resetjp_562_;
}
v_resetjp_562_:
{
lean_object* v___y_565_; uint8_t v___y_566_; uint8_t v___x_567_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_AC_Internalize_0__Lean_Meta_Grind_AC_isParentSameOpApp___redArg(v_parent_x3f_518_, v___x_558_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
lean_dec_ref(v___x_558_);
v___x_567_ = lean_unbox(v___y_565_);
lean_dec(v___y_565_);
if (v___x_567_ == 0)
{
lean_object* v___y_568_; uint8_t v___y_569_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_ACM_getStruct(v_val_561_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_);
v___y_568_ = _res.v0;
v___y_569_ = _res.v1;
}
if (v___y_569_ == 0)
{
lean_object* v_denote_570_; uint8_t v___x_571_; 
v_denote_570_ = lean_ctor_get(v___y_568_, 12);
lean_inc_ref(v_denote_570_);
lean_dec(v___y_568_);
v___x_571_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0___redArg(v_denote_570_, v_e_517_);
lean_dec_ref(v_denote_570_);
if (v___x_571_ == 0)
{
lean_object* v___y_572_; uint8_t v___y_573_; 
lean_inc_ref(v_e_517_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_reify(v_e_517_, v_val_561_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_);
v___y_572_ = _res.v0;
v___y_573_ = _res.v1;
}
if (v___y_573_ == 0)
{
lean_object* v___x_574_; lean_object* v___f_575_; lean_object* v___y_576_; uint8_t v___y_577_; 
v___x_574_ = lean_box(v___x_557_);
lean_inc(v___y_572_);
lean_inc_ref(v_e_517_);
v___f_575_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_AC_internalize___lam__0___boxed), 4, 3);
lean_closure_set(v___f_575_, 0, v_e_517_);
lean_closure_set(v___f_575_, 1, v___y_572_);
lean_closure_set(v___f_575_, 2, v___x_574_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_modifyStruct___redArg(v___f_575_, v_val_561_, v_a_519_);
v___y_576_ = _res.v0;
v___y_577_ = _res.v1;
}
if (v___y_577_ == 0)
{
lean_object* v_toCold_578_; lean_object* v_options_579_; uint8_t v_hasTrace_580_; 
lean_dec(v___y_576_);
v_toCold_578_ = lean_ctor_get(v_a_527_, 0);
v_options_579_ = lean_ctor_get(v_toCold_578_, 2);
v_hasTrace_580_ = lean_ctor_get_uint8(v_options_579_, sizeof(void*)*1);
if (v_hasTrace_580_ == 0)
{
lean_dec(v___y_572_);
lean_del_object(v___x_563_);
v___y_531_ = v_val_561_;
v___y_532_ = v_a_519_;
v___y_533_ = v_a_520_;
v___y_534_ = v_a_521_;
v___y_535_ = v_a_522_;
v___y_536_ = v_a_523_;
v___y_537_ = v_a_524_;
v___y_538_ = v_a_525_;
v___y_539_ = v_a_526_;
v___y_540_ = v_a_527_;
v___y_541_ = v_a_528_;
goto v___jp_530_;
}
else
{
lean_object* v_inheritedTraceOptions_581_; lean_object* v___x_582_; lean_object* v___x_583_; uint8_t v___x_584_; 
v_inheritedTraceOptions_581_ = lean_ctor_get(v_toCold_578_, 11);
v___x_582_ = ((lean_object*)(l_Lean_Meta_Grind_AC_internalize___closed__3));
v___x_583_ = lean_obj_once(&l_Lean_Meta_Grind_AC_internalize___closed__6, &l_Lean_Meta_Grind_AC_internalize___closed__6_once, _init_l_Lean_Meta_Grind_AC_internalize___closed__6);
v___x_584_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_581_, v_options_579_, v___x_583_);
if (v___x_584_ == 0)
{
lean_dec(v___y_572_);
lean_del_object(v___x_563_);
v___y_531_ = v_val_561_;
v___y_532_ = v_a_519_;
v___y_533_ = v_a_520_;
v___y_534_ = v_a_521_;
v___y_535_ = v_a_522_;
v___y_536_ = v_a_523_;
v___y_537_ = v_a_524_;
v___y_538_ = v_a_525_;
v___y_539_ = v_a_526_;
v___y_540_ = v_a_527_;
v___y_541_ = v_a_528_;
goto v___jp_530_;
}
else
{
lean_object* v___y_585_; uint8_t v___y_586_; 
{
struct lean_results_1 _res = l_Lean_Grind_AC_Expr_denoteExpr___at___00Lean_Meta_Grind_AC_internalize_spec__2(v___y_572_, v_val_561_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_);
v___y_585_ = _res.v0;
v___y_586_ = _res.v1;
}
lean_dec(v___y_572_);
if (v___y_586_ == 0)
{
lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_590_; 
v___x_587_ = lean_obj_once(&l_Lean_Meta_Grind_AC_internalize___closed__8, &l_Lean_Meta_Grind_AC_internalize___closed__8_once, _init_l_Lean_Meta_Grind_AC_internalize___closed__8);
v___x_588_ = l_Nat_reprFast(v_val_561_);
if (v_isShared_564_ == 0)
{
lean_ctor_set_tag(v___x_563_, 3);
lean_ctor_set(v___x_563_, 0, v___x_588_);
v___x_590_ = v___x_563_;
goto v_reusejp_589_;
}
else
{
lean_object* v_reuseFailAlloc_599_; 
v_reuseFailAlloc_599_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_599_, 0, v___x_588_);
v___x_590_ = v_reuseFailAlloc_599_;
goto v_reusejp_589_;
}
v_reusejp_589_:
{
lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___y_597_; uint8_t v___y_598_; 
v___x_591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_591_, 0, v___x_590_);
v___x_592_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_592_, 0, v___x_587_);
lean_ctor_set(v___x_592_, 1, v___x_591_);
v___x_593_ = lean_obj_once(&l_Lean_Meta_Grind_AC_internalize___closed__10, &l_Lean_Meta_Grind_AC_internalize___closed__10_once, _init_l_Lean_Meta_Grind_AC_internalize___closed__10);
v___x_594_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_594_, 0, v___x_592_);
lean_ctor_set(v___x_594_, 1, v___x_593_);
v___x_595_ = l_Lean_MessageData_ofExpr(v___y_585_);
v___x_596_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_596_, 0, v___x_594_);
lean_ctor_set(v___x_596_, 1, v___x_595_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___redArg(v___x_582_, v___x_596_, v_a_525_, v_a_526_, v_a_527_, v_a_528_);
v___y_597_ = _res.v0;
v___y_598_ = _res.v1;
}
if (v___y_598_ == 0)
{
lean_dec(v___y_597_);
v___y_531_ = v_val_561_;
v___y_532_ = v_a_519_;
v___y_533_ = v_a_520_;
v___y_534_ = v_a_521_;
v___y_535_ = v_a_522_;
v___y_536_ = v_a_523_;
v___y_537_ = v_a_524_;
v___y_538_ = v_a_525_;
v___y_539_ = v_a_526_;
v___y_540_ = v_a_527_;
v___y_541_ = v_a_528_;
goto v___jp_530_;
}
else
{
lean_dec(v_val_561_);
lean_dec_ref(v_e_517_);
struct lean_results_1 _res = {v___y_597_, v___y_598_};
return _res;
}
}
}
else
{
uint8_t v_tag_600_; 
lean_del_object(v___x_563_);
lean_dec(v_val_561_);
lean_dec_ref(v_e_517_);
v_tag_600_ = 1;
struct lean_results_1 _res = {v___y_585_, v_tag_600_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_572_);
lean_del_object(v___x_563_);
lean_dec(v_val_561_);
lean_dec_ref(v_e_517_);
struct lean_results_1 _res = {v___y_576_, v___y_577_};
return _res;
}
}
else
{
uint8_t v_tag_601_; 
lean_del_object(v___x_563_);
lean_dec(v_val_561_);
lean_dec_ref(v_e_517_);
v_tag_601_ = 1;
struct lean_results_1 _res = {v___y_572_, v_tag_601_};
return _res;
}
}
else
{
lean_object* v___x_602_; uint8_t v_tag_603_; 
lean_del_object(v___x_563_);
lean_dec(v_val_561_);
lean_dec_ref(v_e_517_);
v___x_602_ = lean_box(0);
v_tag_603_ = 0;
struct lean_results_1 _res = {v___x_602_, v_tag_603_};
return _res;
}
}
else
{
uint8_t v_tag_604_; 
lean_del_object(v___x_563_);
lean_dec(v_val_561_);
lean_dec_ref(v_e_517_);
v_tag_604_ = 1;
struct lean_results_1 _res = {v___y_568_, v_tag_604_};
return _res;
}
}
else
{
lean_object* v___x_605_; uint8_t v_tag_606_; 
lean_del_object(v___x_563_);
lean_dec(v_val_561_);
lean_dec_ref(v_e_517_);
v___x_605_ = lean_box(0);
v_tag_606_ = 0;
struct lean_results_1 _res = {v___x_605_, v_tag_606_};
return _res;
}
}
}
else
{
lean_object* v___x_608_; uint8_t v_tag_609_; 
lean_dec(v___y_559_);
lean_dec_ref(v___x_558_);
lean_dec_ref(v_e_517_);
v___x_608_ = lean_box(0);
v_tag_609_ = 0;
struct lean_results_1 _res = {v___x_608_, v_tag_609_};
return _res;
}
}
else
{
uint8_t v_tag_610_; 
lean_dec_ref(v___x_558_);
lean_dec_ref(v_e_517_);
v_tag_610_ = 1;
struct lean_results_1 _res = {v___y_559_, v_tag_610_};
return _res;
}
}
}
}
v___jp_549_:
{
lean_object* v___x_550_; uint8_t v_tag_551_; 
v___x_550_ = lean_box(0);
v_tag_551_ = 0;
struct lean_results_1 _res = {v___x_550_, v_tag_551_};
return _res;
}
}
else
{
uint8_t v_tag_611_; 
lean_dec_ref(v_e_517_);
v_tag_611_ = 1;
struct lean_results_1 _res = {v___y_547_, v_tag_611_};
return _res;
}
v___jp_530_:
{
lean_object* v___y_542_; uint8_t v___y_543_; 
lean_inc_ref(v_e_517_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_addTermOpId___redArg(v_e_517_, v___y_531_, v___y_532_);
v___y_542_ = _res.v0;
v___y_543_ = _res.v1;
}
lean_dec(v___y_531_);
if (v___y_543_ == 0)
{
lean_object* v___x_544_; 
lean_dec(v___y_542_);
v___x_544_ = l_Lean_Meta_Grind_AC_acExt;
return l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_544_, v_e_517_, v___y_532_, v___y_533_, v___y_534_, v___y_535_, v___y_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_);
}
else
{
lean_dec_ref(v_e_517_);
struct lean_results_1 _res = {v___y_542_, v___y_543_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_AC_internalize___boxed(lean_object* v_e_612_, lean_object* v_parent_x3f_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_){
_start:
{
lean_object* v_res_625_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_AC_internalize(v_e_612_, v_parent_x3f_613_, v_a_614_, v_a_615_, v_a_616_, v_a_617_, v_a_618_, v_a_619_, v_a_620_, v_a_621_, v_a_622_, v_a_623_);
v_res_625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_625_, 0, _res.v0);
}
lean_dec(v_a_623_);
lean_dec_ref(v_a_622_);
lean_dec(v_a_621_);
lean_dec_ref(v_a_620_);
lean_dec(v_a_619_);
lean_dec_ref(v_a_618_);
lean_dec(v_a_617_);
lean_dec_ref(v_a_616_);
lean_dec(v_a_615_);
lean_dec(v_a_614_);
lean_dec(v_parent_x3f_613_);
return v_res_625_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0(lean_object* v_00_u03b2_626_, lean_object* v_x_627_, lean_object* v_x_628_){
_start:
{
uint8_t v___x_629_; 
v___x_629_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0___redArg(v_x_627_, v_x_628_);
return v___x_629_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0___boxed(lean_object* v_00_u03b2_630_, lean_object* v_x_631_, lean_object* v_x_632_){
_start:
{
uint8_t v_res_633_; lean_object* v_r_634_; 
v_res_633_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0(v_00_u03b2_630_, v_x_631_, v_x_632_);
lean_dec_ref(v_x_632_);
lean_dec_ref(v_x_631_);
v_r_634_ = lean_box(v_res_633_);
return v_r_634_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1(lean_object* v_00_u03b2_635_, lean_object* v_x_636_, lean_object* v_x_637_, lean_object* v_x_638_){
_start:
{
lean_object* v___x_639_; 
v___x_639_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1___redArg(v_x_636_, v_x_637_, v_x_638_);
return v___x_639_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3(lean_object* v_cls_640_, lean_object* v_msg_641_, lean_object* v___y_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___redArg(v_cls_640_, v_msg_641_, v___y_649_, v___y_650_, v___y_651_, v___y_652_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3___boxed(lean_object* v_cls_656_, lean_object* v_msg_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_){
_start:
{
lean_object* v_res_670_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_AC_internalize_spec__3(v_cls_656_, v_msg_657_, v___y_658_, v___y_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_, v___y_666_, v___y_667_, v___y_668_);
v_res_670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_670_, 0, _res.v0);
}
lean_dec(v___y_668_);
lean_dec_ref(v___y_667_);
lean_dec(v___y_666_);
lean_dec_ref(v___y_665_);
lean_dec(v___y_664_);
lean_dec_ref(v___y_663_);
lean_dec(v___y_662_);
lean_dec_ref(v___y_661_);
lean_dec(v___y_660_);
lean_dec(v___y_659_);
lean_dec(v___y_658_);
return v_res_670_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0(lean_object* v_00_u03b2_671_, lean_object* v_x_672_, size_t v_x_673_, lean_object* v_x_674_){
_start:
{
uint8_t v___x_675_; 
v___x_675_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0___redArg(v_x_672_, v_x_673_, v_x_674_);
return v___x_675_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0___boxed(lean_object* v_00_u03b2_676_, lean_object* v_x_677_, lean_object* v_x_678_, lean_object* v_x_679_){
_start:
{
size_t v_x_36414__boxed_680_; uint8_t v_res_681_; lean_object* v_r_682_; 
v_x_36414__boxed_680_ = lean_unbox_usize(v_x_678_);
lean_dec(v_x_678_);
v_res_681_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0(v_00_u03b2_676_, v_x_677_, v_x_36414__boxed_680_, v_x_679_);
lean_dec_ref(v_x_679_);
lean_dec_ref(v_x_677_);
v_r_682_ = lean_box(v_res_681_);
return v_r_682_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2(lean_object* v_00_u03b2_683_, lean_object* v_x_684_, size_t v_x_685_, size_t v_x_686_, lean_object* v_x_687_, lean_object* v_x_688_){
_start:
{
lean_object* v___x_689_; 
v___x_689_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___redArg(v_x_684_, v_x_685_, v_x_686_, v_x_687_, v_x_688_);
return v___x_689_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2___boxed(lean_object* v_00_u03b2_690_, lean_object* v_x_691_, lean_object* v_x_692_, lean_object* v_x_693_, lean_object* v_x_694_, lean_object* v_x_695_){
_start:
{
size_t v_x_36425__boxed_696_; size_t v_x_36426__boxed_697_; lean_object* v_res_698_; 
v_x_36425__boxed_696_ = lean_unbox_usize(v_x_692_);
lean_dec(v_x_692_);
v_x_36426__boxed_697_ = lean_unbox_usize(v_x_693_);
lean_dec(v_x_693_);
v_res_698_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2(v_00_u03b2_690_, v_x_691_, v_x_36425__boxed_696_, v_x_36426__boxed_697_, v_x_694_, v_x_695_);
return v_res_698_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_699_, lean_object* v_keys_700_, lean_object* v_vals_701_, lean_object* v_heq_702_, lean_object* v_k_703_, uint8_t v_miss_704_, size_t v_i_705_){
_start:
{
uint8_t v___x_706_; 
v___x_706_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0_spec__1___redArg(v_keys_700_, v_k_703_, v_miss_704_, v_i_705_);
return v___x_706_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_707_, lean_object* v_keys_708_, lean_object* v_vals_709_, lean_object* v_heq_710_, lean_object* v_k_711_, lean_object* v_miss_712_, lean_object* v_i_713_){
_start:
{
uint8_t v_miss_boxed_714_; size_t v_i_boxed_715_; uint8_t v_res_716_; lean_object* v_r_717_; 
v_miss_boxed_714_ = lean_unbox(v_miss_712_);
v_i_boxed_715_ = lean_unbox_usize(v_i_713_);
lean_dec(v_i_713_);
v_res_716_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_AC_internalize_spec__0_spec__0_spec__1(v_00_u03b2_707_, v_keys_708_, v_vals_709_, v_heq_710_, v_k_711_, v_miss_boxed_714_, v_i_boxed_715_);
lean_dec_ref(v_k_711_);
lean_dec_ref(v_vals_709_);
lean_dec_ref(v_keys_708_);
v_r_717_ = lean_box(v_res_716_);
return v_r_717_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_718_, lean_object* v_n_719_, lean_object* v_k_720_, lean_object* v_v_721_){
_start:
{
lean_object* v___x_722_; 
v___x_722_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__4___redArg(v_n_719_, v_k_720_, v_v_721_);
return v___x_722_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_723_, size_t v_depth_724_, lean_object* v_keys_725_, lean_object* v_vals_726_, lean_object* v_heq_727_, lean_object* v_i_728_, lean_object* v_entries_729_){
_start:
{
lean_object* v___x_730_; 
v___x_730_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__5___redArg(v_depth_724_, v_keys_725_, v_vals_726_, v_i_728_, v_entries_729_);
return v___x_730_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_731_, lean_object* v_depth_732_, lean_object* v_keys_733_, lean_object* v_vals_734_, lean_object* v_heq_735_, lean_object* v_i_736_, lean_object* v_entries_737_){
_start:
{
size_t v_depth_boxed_738_; lean_object* v_res_739_; 
v_depth_boxed_738_ = lean_unbox_usize(v_depth_732_);
lean_dec(v_depth_732_);
v_res_739_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__5(v_00_u03b2_731_, v_depth_boxed_738_, v_keys_733_, v_vals_734_, v_heq_735_, v_i_736_, v_entries_737_);
lean_dec_ref(v_vals_734_);
lean_dec_ref(v_keys_733_);
return v_res_739_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__4_spec__8(lean_object* v_00_u03b2_740_, lean_object* v_x_741_, lean_object* v_x_742_, lean_object* v_x_743_, lean_object* v_x_744_){
_start:
{
lean_object* v___x_745_; 
v___x_745_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_AC_internalize_spec__1_spec__2_spec__4_spec__8___redArg(v_x_741_, v_x_742_, v_x_743_, v_x_744_);
return v___x_745_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_AC_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_AC_DenoteExpr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_AC_Internalize(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_AC_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_AC_DenoteExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_AC_Internalize(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_AC_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_AC_DenoteExpr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_AC_Internalize(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_AC_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_AC_DenoteExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_AC_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_AC_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_AC_Internalize(builtin);
}
#ifdef __cplusplus
}
#endif
