// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Relevance
// Imports: public import Lean.Meta.Tactic.Grind.Types import Init.Grind.Util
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_addNewRawFact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_CollectFVars_State_ofFVarSet(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_collectFVars(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Solvers_isRelevantAtom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isProp(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__2;
static lean_once_cell_t l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getRelationType_x3f___lam__0(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_getRelationType_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LT"};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(167, 219, 163, 240, 214, 155, 20, 230)}};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_getRelationType_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LE"};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(56, 234, 24, 243, 190, 246, 167, 77)}};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_getRelationType_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Ne"};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(161, 247, 70, 70, 118, 145, 235, 92)}};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__5_value;
static const lean_string_object l_Lean_Meta_Grind_getRelationType_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__6_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__7_value;
static const lean_string_object l_Lean_Meta_Grind_getRelationType_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Dvd"};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__8_value;
static const lean_string_object l_Lean_Meta_Grind_getRelationType_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "dvd"};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__8_value),LEAN_SCALAR_PTR_LITERAL(255, 71, 229, 107, 63, 192, 93, 62)}};
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__10_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__9_value),LEAN_SCALAR_PTR_LITERAL(233, 16, 181, 127, 123, 63, 3, 18)}};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__10_value;
static const lean_string_object l_Lean_Meta_Grind_getRelationType_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "GT"};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__11_value;
static const lean_string_object l_Lean_Meta_Grind_getRelationType_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "gt"};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__12_value;
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__11_value),LEAN_SCALAR_PTR_LITERAL(240, 16, 15, 58, 66, 186, 138, 31)}};
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__13_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__12_value),LEAN_SCALAR_PTR_LITERAL(239, 75, 137, 103, 59, 22, 209, 130)}};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__13_value;
static const lean_string_object l_Lean_Meta_Grind_getRelationType_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "GE"};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__14 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__14_value;
static const lean_string_object l_Lean_Meta_Grind_getRelationType_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ge"};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__15 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__15_value;
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__14_value),LEAN_SCALAR_PTR_LITERAL(74, 169, 4, 72, 62, 21, 91, 24)}};
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__16_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(71, 88, 92, 156, 129, 215, 23, 77)}};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__16 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__16_value;
static const lean_string_object l_Lean_Meta_Grind_getRelationType_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "lt"};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__17 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__17_value;
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__18_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__17_value),LEAN_SCALAR_PTR_LITERAL(54, 235, 251, 9, 4, 74, 57, 164)}};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__18 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__18_value;
static const lean_string_object l_Lean_Meta_Grind_getRelationType_x3f___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "le"};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__19 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__19_value;
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_ctor_object l_Lean_Meta_Grind_getRelationType_x3f___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__20_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__19_value),LEAN_SCALAR_PTR_LITERAL(109, 14, 90, 172, 72, 170, 136, 101)}};
static const lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__20 = (const lean_object*)&l_Lean_Meta_Grind_getRelationType_x3f___closed__20_value;
static lean_once_cell_t l_Lean_Meta_Grind_getRelationType_x3f___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_getRelationType_x3f___closed__21;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getRelationType_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getRelationType_x3f___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_isRelationOver(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isRelationOver___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "MatchCond"};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__4_value),LEAN_SCALAR_PTR_LITERAL(109, 233, 187, 249, 156, 65, 204, 232)}};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__5_value;
static const lean_string_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "alreadyNorm"};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__7_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__7_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__6_value),LEAN_SCALAR_PTR_LITERAL(243, 221, 60, 184, 251, 204, 208, 244)}};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__7_value;
static const lean_string_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Exists"};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__8_value;
static const lean_ctor_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__8_value),LEAN_SCALAR_PTR_LITERAL(65, 29, 48, 135, 199, 176, 149, 70)}};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__9_value;
static const lean_string_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Iff"};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__10_value;
static const lean_ctor_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__10_value),LEAN_SCALAR_PTR_LITERAL(19, 54, 203, 28, 77, 25, 163, 137)}};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__11_value;
static const lean_string_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Or"};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__12_value;
static const lean_ctor_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__12_value),LEAN_SCALAR_PTR_LITERAL(34, 237, 162, 225, 217, 98, 205, 196)}};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__13_value;
static const lean_string_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__14 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__14_value;
static const lean_ctor_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__14_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__15 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__15_value;
static const lean_string_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ite"};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__16 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__16_value;
static const lean_ctor_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__16_value),LEAN_SCALAR_PTR_LITERAL(15, 2, 151, 246, 61, 29, 192, 254)}};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__17 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__17_value;
static const lean_string_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__18 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__18_value;
static const lean_string_object l_Lean_Meta_Grind_Relevance_collectAtoms___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___closed__19 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__19_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_isBoolEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_isBoolEq___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_isBoolEq___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_isBoolEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_isBoolEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_isBoolEq___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_isBoolEq___closed__1_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_isBoolEq(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_isBoolEq___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg___lam__0(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Relevance_isRelevantAtom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_isRelevantAtom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getSkippedKeys_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getSkippedKeys_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_getSkippedKeys(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_getSkippedKeys___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_getRelevantKeys(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_getRelevantKeys___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Relevance_checkFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_checkFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1_spec__10___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__6(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__2(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_partition_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_partition_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "relevance"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__1_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2_value_aux_0),((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(207, 56, 25, 10, 38, 56, 154, 42)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2_value;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__3_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__4 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__4_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "asserting skipped fact"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__6 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__6_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__7;
static const lean_ctor_object l_Lean_Meta_Grind_Relevance_registerKeys___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_Relevance_registerKeys___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Relevance_registerKeys___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Relevance_registerKeys(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_registerKeys___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_checkIrrelevant_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkIrrelevant_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_skipFact___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "skipping"};
static const lean_object* l_Lean_Meta_Grind_skipFact___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_skipFact___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_skipFact___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_skipFact___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_skipFact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_skipFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_filterFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_filterFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_registerRelevantFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_registerRelevantFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__0_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__1_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__2_value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__2_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__5_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__5_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__5_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__6_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__4_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__5_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(195, 68, 87, 56, 63, 220, 109, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__6_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__6_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__7_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__6_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__3_value),LEAN_SCALAR_PTR_LITERAL(53, 20, 57, 191, 103, 250, 161, 8)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__7_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__7_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__8_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Relevance"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__8_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__8_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__9_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__7_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__8_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(39, 246, 157, 217, 11, 207, 193, 180)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__9_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__9_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__10_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__9_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(154, 116, 121, 69, 251, 111, 119, 240)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__10_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__10_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__10_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__2_value),LEAN_SCALAR_PTR_LITERAL(59, 126, 233, 74, 24, 69, 53, 212)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__12_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__11_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(83, 44, 47, 77, 136, 233, 227, 15)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__12_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__12_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__13_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__12_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__3_value),LEAN_SCALAR_PTR_LITERAL(5, 176, 143, 250, 73, 248, 6, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__13_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__13_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__14_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__14_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__14_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__15_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__13_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__14_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(140, 107, 244, 230, 42, 80, 202, 131)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__15_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__15_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__16_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__16_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__16_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__17_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__15_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__16_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(101, 23, 155, 79, 233, 232, 65, 217)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__17_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__17_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__18_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__17_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__2_value),LEAN_SCALAR_PTR_LITERAL(48, 20, 25, 28, 196, 196, 206, 17)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__18_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__18_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__19_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__18_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__3_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(60, 238, 37, 64, 112, 119, 115, 245)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__19_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__19_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__20_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__19_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__5_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(249, 12, 14, 38, 41, 76, 250, 50)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__20_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__20_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__21_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__20_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_Grind_Relevance_collectAtoms___closed__3_value),LEAN_SCALAR_PTR_LITERAL(183, 50, 147, 83, 179, 206, 46, 11)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__21_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__21_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__22_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__21_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__8_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(125, 118, 163, 218, 206, 174, 139, 33)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__22_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__22_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__24_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__24_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__24_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__26_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__26_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__26_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2____boxed(lean_object*);
static lean_object* _init_l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__2(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = ((lean_object*)(l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__1));
v___x_6_ = l_Lean_mkConst(v___x_5_, v___x_4_);
return v___x_6_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__3(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; 
v___x_7_ = lean_obj_once(&l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__2, &l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__2_once, _init_l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__2);
v___x_8_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_8_, 0, v___x_7_);
return v___x_8_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getRelationType_x3f___lam__0(lean_object* v_x_9_){
_start:
{
lean_object* v___x_10_; 
v___x_10_ = lean_obj_once(&l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__3, &l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__3_once, _init_l_Lean_Meta_Grind_getRelationType_x3f___lam__0___closed__3);
return v___x_10_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_getRelationType_x3f___closed__21(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; 
v___x_48_ = lean_box(0);
v___x_49_ = l_Lean_Meta_Grind_getRelationType_x3f___lam__0(v___x_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getRelationType_x3f(lean_object* v_e_50_){
_start:
{
lean_object* v_val_52_; lean_object* v___y_58_; lean_object* v___x_60_; uint8_t v___x_61_; 
v___x_60_ = l_Lean_Expr_cleanupAnnotations(v_e_50_);
v___x_61_ = l_Lean_Expr_isApp(v___x_60_);
if (v___x_61_ == 0)
{
lean_object* v___x_62_; 
lean_dec_ref(v___x_60_);
v___x_62_ = lean_box(0);
return v___x_62_;
}
else
{
lean_object* v___x_63_; uint8_t v___x_64_; 
v___x_63_ = l_Lean_Expr_appFnCleanup___redArg(v___x_60_);
lean_dec_ref(v___x_60_);
v___x_64_ = l_Lean_Expr_isApp(v___x_63_);
if (v___x_64_ == 0)
{
lean_object* v___x_65_; 
lean_dec_ref(v___x_63_);
v___x_65_ = lean_box(0);
return v___x_65_;
}
else
{
lean_object* v___x_66_; lean_object* v___x_67_; uint8_t v___x_68_; 
v___x_66_ = l_Lean_Expr_appFnCleanup___redArg(v___x_63_);
lean_dec_ref(v___x_63_);
v___x_67_ = ((lean_object*)(l_Lean_Meta_Grind_getRelationType_x3f___closed__1));
v___x_68_ = l_Lean_Expr_isConstOf(v___x_66_, v___x_67_);
if (v___x_68_ == 0)
{
lean_object* v___x_69_; uint8_t v___x_70_; 
v___x_69_ = ((lean_object*)(l_Lean_Meta_Grind_getRelationType_x3f___closed__3));
v___x_70_ = l_Lean_Expr_isConstOf(v___x_66_, v___x_69_);
if (v___x_70_ == 0)
{
uint8_t v___x_71_; 
v___x_71_ = l_Lean_Expr_isApp(v___x_66_);
if (v___x_71_ == 0)
{
lean_object* v___x_72_; 
lean_dec_ref(v___x_66_);
v___x_72_ = lean_box(0);
return v___x_72_;
}
else
{
lean_object* v_arg_73_; lean_object* v___x_74_; lean_object* v___x_75_; uint8_t v___x_76_; 
v_arg_73_ = lean_ctor_get(v___x_66_, 1);
lean_inc_ref(v_arg_73_);
v___x_74_ = l_Lean_Expr_appFnCleanup___redArg(v___x_66_);
lean_dec_ref(v___x_66_);
v___x_75_ = ((lean_object*)(l_Lean_Meta_Grind_getRelationType_x3f___closed__5));
v___x_76_ = l_Lean_Expr_isConstOf(v___x_74_, v___x_75_);
if (v___x_76_ == 0)
{
lean_object* v___x_77_; uint8_t v___x_78_; 
v___x_77_ = ((lean_object*)(l_Lean_Meta_Grind_getRelationType_x3f___closed__7));
v___x_78_ = l_Lean_Expr_isConstOf(v___x_74_, v___x_77_);
if (v___x_78_ == 0)
{
uint8_t v___x_79_; 
lean_dec_ref(v_arg_73_);
v___x_79_ = l_Lean_Expr_isApp(v___x_74_);
if (v___x_79_ == 0)
{
lean_object* v___x_80_; 
lean_dec_ref(v___x_74_);
v___x_80_ = lean_box(0);
return v___x_80_;
}
else
{
lean_object* v_arg_81_; lean_object* v___x_82_; lean_object* v___x_83_; uint8_t v___x_84_; 
v_arg_81_ = lean_ctor_get(v___x_74_, 1);
lean_inc_ref(v_arg_81_);
v___x_82_ = l_Lean_Expr_appFnCleanup___redArg(v___x_74_);
lean_dec_ref(v___x_74_);
v___x_83_ = ((lean_object*)(l_Lean_Meta_Grind_getRelationType_x3f___closed__10));
v___x_84_ = l_Lean_Expr_isConstOf(v___x_82_, v___x_83_);
if (v___x_84_ == 0)
{
lean_object* v___x_85_; uint8_t v___x_86_; 
v___x_85_ = ((lean_object*)(l_Lean_Meta_Grind_getRelationType_x3f___closed__13));
v___x_86_ = l_Lean_Expr_isConstOf(v___x_82_, v___x_85_);
if (v___x_86_ == 0)
{
lean_object* v___x_87_; uint8_t v___x_88_; 
v___x_87_ = ((lean_object*)(l_Lean_Meta_Grind_getRelationType_x3f___closed__16));
v___x_88_ = l_Lean_Expr_isConstOf(v___x_82_, v___x_87_);
if (v___x_88_ == 0)
{
lean_object* v___x_89_; uint8_t v___x_90_; 
v___x_89_ = ((lean_object*)(l_Lean_Meta_Grind_getRelationType_x3f___closed__18));
v___x_90_ = l_Lean_Expr_isConstOf(v___x_82_, v___x_89_);
if (v___x_90_ == 0)
{
lean_object* v___x_91_; uint8_t v___x_92_; 
v___x_91_ = ((lean_object*)(l_Lean_Meta_Grind_getRelationType_x3f___closed__20));
v___x_92_ = l_Lean_Expr_isConstOf(v___x_82_, v___x_91_);
lean_dec_ref(v___x_82_);
if (v___x_92_ == 0)
{
lean_object* v___x_93_; 
lean_dec_ref(v_arg_81_);
v___x_93_ = lean_box(0);
return v___x_93_;
}
else
{
v_val_52_ = v_arg_81_;
goto v___jp_51_;
}
}
else
{
lean_dec_ref(v___x_82_);
v_val_52_ = v_arg_81_;
goto v___jp_51_;
}
}
else
{
lean_dec_ref(v___x_82_);
v_val_52_ = v_arg_81_;
goto v___jp_51_;
}
}
else
{
lean_dec_ref(v___x_82_);
v_val_52_ = v_arg_81_;
goto v___jp_51_;
}
}
else
{
lean_dec_ref(v___x_82_);
v_val_52_ = v_arg_81_;
goto v___jp_51_;
}
}
}
else
{
lean_dec_ref(v___x_74_);
v_val_52_ = v_arg_73_;
goto v___jp_51_;
}
}
else
{
lean_dec_ref(v___x_74_);
v_val_52_ = v_arg_73_;
goto v___jp_51_;
}
}
}
else
{
lean_object* v___x_94_; 
lean_dec_ref(v___x_66_);
v___x_94_ = lean_obj_once(&l_Lean_Meta_Grind_getRelationType_x3f___closed__21, &l_Lean_Meta_Grind_getRelationType_x3f___closed__21_once, _init_l_Lean_Meta_Grind_getRelationType_x3f___closed__21);
v___y_58_ = v___x_94_;
goto v___jp_57_;
}
}
else
{
lean_object* v___x_95_; 
lean_dec_ref(v___x_66_);
v___x_95_ = lean_obj_once(&l_Lean_Meta_Grind_getRelationType_x3f___closed__21, &l_Lean_Meta_Grind_getRelationType_x3f___closed__21_once, _init_l_Lean_Meta_Grind_getRelationType_x3f___closed__21);
v___y_58_ = v___x_95_;
goto v___jp_57_;
}
}
}
v___jp_51_:
{
lean_object* v___x_53_; uint8_t v___x_54_; 
v___x_53_ = l_Lean_Expr_consumeMData(v_val_52_);
lean_dec_ref(v_val_52_);
v___x_54_ = l_Lean_Expr_hasLooseBVars(v___x_53_);
if (v___x_54_ == 0)
{
lean_object* v___x_55_; 
v___x_55_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_55_, 0, v___x_53_);
return v___x_55_;
}
else
{
lean_object* v___x_56_; 
lean_dec_ref(v___x_53_);
v___x_56_ = lean_box(0);
return v___x_56_;
}
}
v___jp_57_:
{
lean_object* v_val_59_; 
v_val_59_ = lean_ctor_get(v___y_58_, 0);
lean_inc(v_val_59_);
v_val_52_ = v_val_59_;
goto v___jp_51_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getRelationType_x3f___boxed(lean_object* v_e_96_){
_start:
{
lean_object* v_res_97_; 
v_res_97_ = l_Lean_Meta_Grind_getRelationType_x3f(v_e_96_);
lean_dec_ref(v_e_96_);
return v_res_97_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_isRelationOver(lean_object* v_e_98_, lean_object* v_p_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
lean_object* v___x_111_; 
v___x_111_ = l_Lean_Meta_Grind_getRelationType_x3f(v_e_98_);
if (lean_obj_tag(v___x_111_) == 1)
{
lean_object* v_val_112_; lean_object* v___x_113_; 
v_val_112_ = lean_ctor_get(v___x_111_, 0);
lean_inc(v_val_112_);
lean_dec_ref_known(v___x_111_, 1);
lean_inc(v_a_109_);
lean_inc_ref(v_a_108_);
lean_inc(v_a_107_);
lean_inc_ref(v_a_106_);
lean_inc(v_a_105_);
lean_inc_ref(v_a_104_);
lean_inc(v_a_103_);
lean_inc_ref(v_a_102_);
lean_inc(v_a_101_);
lean_inc(v_a_100_);
v___x_113_ = lean_apply_12(v_p_99_, v_val_112_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, v_a_109_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_113_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_113_);
lean_dec_ref(v___x_113_);
return _res;
}
else
{
uint8_t v___x_114_; uint8_t v_tag_115_; lean_object* v___x_116_; 
lean_dec(v___x_111_);
lean_dec_ref(v_p_99_);
v___x_114_ = 0;
v_tag_115_ = 0;
v___x_116_ = lean_box(v___x_114_);
struct lean_results_1 _res = {v___x_116_, v_tag_115_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isRelationOver___boxed(lean_object* v_e_117_, lean_object* v_p_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_){
_start:
{
lean_object* v_res_130_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isRelationOver(v_e_117_, v_p_118_, v_a_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_, v_a_124_, v_a_125_, v_a_126_, v_a_127_, v_a_128_);
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
lean_dec(v_a_128_);
lean_dec_ref(v_a_127_);
lean_dec(v_a_126_);
lean_dec_ref(v_a_125_);
lean_dec(v_a_124_);
lean_dec_ref(v_a_123_);
lean_dec(v_a_122_);
lean_dec_ref(v_a_121_);
lean_dec(v_a_120_);
lean_dec(v_a_119_);
lean_dec_ref(v_e_117_);
return v_res_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms(lean_object* v_e_163_, uint8_t v_quant_164_, lean_object* v_atoms_165_){
_start:
{
lean_object* v_p_181_; lean_object* v_q_182_; 
switch(lean_ptr_tag(v_e_163_))
{
case 10:
{
lean_object* v_expr_228_; 
v_expr_228_ = lean_ctor_get(v_e_163_, 1);
lean_inc_ref(v_expr_228_);
lean_dec_ref_known(v_e_163_, 2);
v_e_163_ = v_expr_228_;
goto _start;
}
case 7:
{
lean_object* v_binderType_230_; lean_object* v_body_231_; uint8_t v___x_232_; 
v_binderType_230_ = lean_ctor_get(v_e_163_, 1);
v_body_231_ = lean_ctor_get(v_e_163_, 2);
v___x_232_ = l_Lean_Expr_hasLooseBVars(v_body_231_);
if (v___x_232_ == 0)
{
lean_object* v___x_233_; 
lean_inc_ref(v_body_231_);
lean_inc_ref(v_binderType_230_);
lean_dec_ref_known(v_e_163_, 3);
v___x_233_ = l_Lean_Meta_Grind_Relevance_collectAtoms(v_binderType_230_, v_quant_164_, v_atoms_165_);
v_e_163_ = v_body_231_;
v_atoms_165_ = v___x_233_;
goto _start;
}
else
{
if (v_quant_164_ == 0)
{
lean_object* v___x_235_; 
v___x_235_ = lean_array_push(v_atoms_165_, v_e_163_);
return v___x_235_;
}
else
{
lean_inc_ref(v_body_231_);
lean_dec_ref_known(v_e_163_, 3);
v_e_163_ = v_body_231_;
goto _start;
}
}
}
case 8:
{
lean_object* v_value_237_; lean_object* v_body_238_; lean_object* v___x_239_; 
v_value_237_ = lean_ctor_get(v_e_163_, 2);
lean_inc_ref(v_value_237_);
v_body_238_ = lean_ctor_get(v_e_163_, 3);
lean_inc_ref(v_body_238_);
lean_dec_ref_known(v_e_163_, 4);
v___x_239_ = l_Lean_Meta_Grind_Relevance_collectAtoms(v_value_237_, v_quant_164_, v_atoms_165_);
v_e_163_ = v_body_238_;
v_atoms_165_ = v___x_239_;
goto _start;
}
case 4:
{
lean_object* v_declName_241_; 
v_declName_241_ = lean_ctor_get(v_e_163_, 0);
if (lean_obj_tag(v_declName_241_) == 1)
{
lean_object* v_pre_242_; 
v_pre_242_ = lean_ctor_get(v_declName_241_, 0);
if (lean_obj_tag(v_pre_242_) == 0)
{
lean_object* v_str_243_; lean_object* v___x_244_; uint8_t v___x_245_; 
v_str_243_ = lean_ctor_get(v_declName_241_, 1);
v___x_244_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_collectAtoms___closed__18));
v___x_245_ = lean_string_dec_eq(v_str_243_, v___x_244_);
if (v___x_245_ == 0)
{
lean_object* v___x_246_; uint8_t v___x_247_; 
v___x_246_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_collectAtoms___closed__19));
v___x_247_ = lean_string_dec_eq(v_str_243_, v___x_246_);
if (v___x_247_ == 0)
{
goto v___jp_185_;
}
else
{
lean_dec_ref_known(v_e_163_, 2);
return v_atoms_165_;
}
}
else
{
lean_dec_ref_known(v_e_163_, 2);
return v_atoms_165_;
}
}
else
{
goto v___jp_185_;
}
}
else
{
goto v___jp_185_;
}
}
default: 
{
goto v___jp_185_;
}
}
v___jp_166_:
{
lean_object* v___x_167_; lean_object* v___x_168_; uint8_t v___x_169_; 
v___x_167_ = ((lean_object*)(l_Lean_Meta_Grind_getRelationType_x3f___closed__7));
v___x_168_ = lean_unsigned_to_nat(3u);
v___x_169_ = l_Lean_Expr_isAppOfArity(v_e_163_, v___x_167_, v___x_168_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; 
v___x_170_ = lean_array_push(v_atoms_165_, v_e_163_);
return v___x_170_;
}
else
{
lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; uint8_t v___x_174_; 
v___x_171_ = l_Lean_Expr_appFn_x21(v_e_163_);
v___x_172_ = l_Lean_Expr_appFn_x21(v___x_171_);
v___x_173_ = l_Lean_Expr_appArg_x21(v___x_172_);
lean_dec_ref(v___x_172_);
v___x_174_ = l_Lean_Expr_isProp(v___x_173_);
lean_dec_ref(v___x_173_);
if (v___x_174_ == 0)
{
lean_object* v___x_175_; 
lean_dec_ref(v___x_171_);
v___x_175_ = lean_array_push(v_atoms_165_, v_e_163_);
return v___x_175_;
}
else
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_176_ = l_Lean_Expr_appArg_x21(v_e_163_);
lean_dec_ref(v_e_163_);
v___x_177_ = l_Lean_Expr_appArg_x21(v___x_171_);
lean_dec_ref(v___x_171_);
v___x_178_ = l_Lean_Meta_Grind_Relevance_collectAtoms(v___x_177_, v_quant_164_, v_atoms_165_);
v_e_163_ = v___x_176_;
v_atoms_165_ = v___x_178_;
goto _start;
}
}
}
v___jp_180_:
{
lean_object* v___x_183_; 
v___x_183_ = l_Lean_Meta_Grind_Relevance_collectAtoms(v_p_181_, v_quant_164_, v_atoms_165_);
v_e_163_ = v_q_182_;
v_atoms_165_ = v___x_183_;
goto _start;
}
v___jp_185_:
{
lean_object* v___x_186_; uint8_t v___x_187_; 
v___x_186_ = l_Lean_Expr_cleanupAnnotations(v_e_163_);
v___x_187_ = l_Lean_Expr_isApp(v___x_186_);
if (v___x_187_ == 0)
{
lean_dec_ref(v___x_186_);
goto v___jp_166_;
}
else
{
lean_object* v_arg_188_; lean_object* v___x_189_; lean_object* v___x_190_; uint8_t v___x_191_; 
v_arg_188_ = lean_ctor_get(v___x_186_, 1);
lean_inc_ref(v_arg_188_);
v___x_189_ = l_Lean_Expr_appFnCleanup___redArg(v___x_186_);
lean_dec_ref(v___x_186_);
v___x_190_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_collectAtoms___closed__1));
v___x_191_ = l_Lean_Expr_isConstOf(v___x_189_, v___x_190_);
if (v___x_191_ == 0)
{
lean_object* v___x_192_; uint8_t v___x_193_; 
v___x_192_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_collectAtoms___closed__5));
v___x_193_ = l_Lean_Expr_isConstOf(v___x_189_, v___x_192_);
if (v___x_193_ == 0)
{
lean_object* v___x_194_; uint8_t v___x_195_; 
v___x_194_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_collectAtoms___closed__7));
v___x_195_ = l_Lean_Expr_isConstOf(v___x_189_, v___x_194_);
if (v___x_195_ == 0)
{
uint8_t v___x_196_; 
v___x_196_ = l_Lean_Expr_isApp(v___x_189_);
if (v___x_196_ == 0)
{
lean_dec_ref(v___x_189_);
lean_dec_ref(v_arg_188_);
goto v___jp_166_;
}
else
{
lean_object* v___x_197_; lean_object* v___x_198_; uint8_t v___x_199_; 
v___x_197_ = l_Lean_Expr_appFnCleanup___redArg(v___x_189_);
v___x_198_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_collectAtoms___closed__9));
v___x_199_ = l_Lean_Expr_isConstOf(v___x_197_, v___x_198_);
if (v___x_199_ == 0)
{
lean_object* v_arg_200_; lean_object* v___x_201_; uint8_t v___x_202_; 
v_arg_200_ = lean_ctor_get(v___x_189_, 1);
lean_inc_ref(v_arg_200_);
lean_dec_ref(v___x_189_);
v___x_201_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_collectAtoms___closed__11));
v___x_202_ = l_Lean_Expr_isConstOf(v___x_197_, v___x_201_);
if (v___x_202_ == 0)
{
lean_object* v___x_203_; uint8_t v___x_204_; 
v___x_203_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_collectAtoms___closed__13));
v___x_204_ = l_Lean_Expr_isConstOf(v___x_197_, v___x_203_);
if (v___x_204_ == 0)
{
lean_object* v___x_205_; uint8_t v___x_206_; 
v___x_205_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_collectAtoms___closed__15));
v___x_206_ = l_Lean_Expr_isConstOf(v___x_197_, v___x_205_);
if (v___x_206_ == 0)
{
uint8_t v___x_207_; 
v___x_207_ = l_Lean_Expr_isApp(v___x_197_);
if (v___x_207_ == 0)
{
lean_dec_ref(v_arg_200_);
lean_dec_ref(v___x_197_);
lean_dec_ref(v_arg_188_);
goto v___jp_166_;
}
else
{
lean_object* v___x_208_; uint8_t v___x_209_; 
v___x_208_ = l_Lean_Expr_appFnCleanup___redArg(v___x_197_);
lean_dec_ref(v___x_197_);
v___x_209_ = l_Lean_Expr_isApp(v___x_208_);
if (v___x_209_ == 0)
{
lean_dec_ref(v___x_208_);
lean_dec_ref(v_arg_200_);
lean_dec_ref(v_arg_188_);
goto v___jp_166_;
}
else
{
lean_object* v___x_210_; uint8_t v___x_211_; 
v___x_210_ = l_Lean_Expr_appFnCleanup___redArg(v___x_208_);
v___x_211_ = l_Lean_Expr_isApp(v___x_210_);
if (v___x_211_ == 0)
{
lean_dec_ref(v___x_210_);
lean_dec_ref(v___x_208_);
lean_dec_ref(v_arg_200_);
lean_dec_ref(v_arg_188_);
goto v___jp_166_;
}
else
{
lean_object* v___x_212_; lean_object* v___x_213_; uint8_t v___x_214_; 
v___x_212_ = l_Lean_Expr_appFnCleanup___redArg(v___x_210_);
v___x_213_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_collectAtoms___closed__17));
v___x_214_ = l_Lean_Expr_isConstOf(v___x_212_, v___x_213_);
lean_dec_ref(v___x_212_);
if (v___x_214_ == 0)
{
lean_dec_ref(v___x_210_);
lean_dec_ref(v___x_208_);
lean_dec_ref(v_arg_200_);
lean_dec_ref(v_arg_188_);
goto v___jp_166_;
}
else
{
lean_object* v_arg_215_; uint8_t v___x_216_; 
v_arg_215_ = lean_ctor_get(v___x_210_, 1);
lean_inc_ref(v_arg_215_);
lean_dec_ref(v___x_210_);
v___x_216_ = l_Lean_Expr_isProp(v_arg_215_);
lean_dec_ref(v_arg_215_);
if (v___x_216_ == 0)
{
lean_object* v___x_217_; 
lean_dec_ref(v___x_208_);
lean_dec_ref(v_arg_200_);
lean_dec_ref(v_arg_188_);
v___x_217_ = lean_array_push(v_atoms_165_, v_e_163_);
return v___x_217_;
}
else
{
lean_object* v_arg_218_; lean_object* v___x_219_; lean_object* v___x_220_; 
lean_dec_ref(v_e_163_);
v_arg_218_ = lean_ctor_get(v___x_208_, 1);
lean_inc_ref(v_arg_218_);
lean_dec_ref(v___x_208_);
v___x_219_ = l_Lean_Meta_Grind_Relevance_collectAtoms(v_arg_218_, v_quant_164_, v_atoms_165_);
v___x_220_ = l_Lean_Meta_Grind_Relevance_collectAtoms(v_arg_200_, v_quant_164_, v___x_219_);
v_e_163_ = v_arg_188_;
v_atoms_165_ = v___x_220_;
goto _start;
}
}
}
}
}
}
else
{
lean_dec_ref(v___x_197_);
lean_dec_ref(v_e_163_);
v_p_181_ = v_arg_200_;
v_q_182_ = v_arg_188_;
goto v___jp_180_;
}
}
else
{
lean_dec_ref(v___x_197_);
lean_dec_ref(v_e_163_);
v_p_181_ = v_arg_200_;
v_q_182_ = v_arg_188_;
goto v___jp_180_;
}
}
else
{
lean_dec_ref(v___x_197_);
lean_dec_ref(v_e_163_);
v_p_181_ = v_arg_200_;
v_q_182_ = v_arg_188_;
goto v___jp_180_;
}
}
else
{
lean_dec_ref(v___x_197_);
lean_dec_ref(v___x_189_);
if (lean_ptr_tag(v_arg_188_) == 6)
{
lean_object* v_body_222_; 
lean_dec_ref(v_e_163_);
v_body_222_ = lean_ctor_get(v_arg_188_, 2);
lean_inc_ref(v_body_222_);
lean_dec_ref_known(v_arg_188_, 3);
v_e_163_ = v_body_222_;
goto _start;
}
else
{
lean_object* v___x_224_; 
lean_dec_ref(v_arg_188_);
v___x_224_ = lean_array_push(v_atoms_165_, v_e_163_);
return v___x_224_;
}
}
}
}
else
{
lean_dec_ref(v___x_189_);
lean_dec_ref(v_e_163_);
v_e_163_ = v_arg_188_;
goto _start;
}
}
else
{
lean_dec_ref(v___x_189_);
lean_dec_ref(v_e_163_);
v_e_163_ = v_arg_188_;
goto _start;
}
}
else
{
lean_dec_ref(v___x_189_);
lean_dec_ref(v_e_163_);
v_e_163_ = v_arg_188_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_collectAtoms___boxed(lean_object* v_e_248_, lean_object* v_quant_249_, lean_object* v_atoms_250_){
_start:
{
uint8_t v_quant_boxed_251_; lean_object* v_res_252_; 
v_quant_boxed_251_ = lean_unbox(v_quant_249_);
v_res_252_ = l_Lean_Meta_Grind_Relevance_collectAtoms(v_e_248_, v_quant_boxed_251_, v_atoms_250_);
return v_res_252_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_isBoolEq(lean_object* v_e_256_){
_start:
{
lean_object* v___x_257_; lean_object* v___x_258_; uint8_t v___x_259_; 
v___x_257_ = ((lean_object*)(l_Lean_Meta_Grind_getRelationType_x3f___closed__7));
v___x_258_ = lean_unsigned_to_nat(3u);
v___x_259_ = l_Lean_Expr_isAppOfArity(v_e_256_, v___x_257_, v___x_258_);
if (v___x_259_ == 0)
{
return v___x_259_;
}
else
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_260_ = l_Lean_Expr_appFn_x21(v_e_256_);
v___x_261_ = l_Lean_Expr_appFn_x21(v___x_260_);
lean_dec_ref(v___x_260_);
v___x_262_ = l_Lean_Expr_appArg_x21(v___x_261_);
lean_dec_ref(v___x_261_);
v___x_263_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_isBoolEq___closed__1));
v___x_264_ = l_Lean_Expr_isConstOf(v___x_262_, v___x_263_);
lean_dec_ref(v___x_262_);
return v___x_264_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_isBoolEq___boxed(lean_object* v_e_265_){
_start:
{
uint8_t v_res_266_; lean_object* v_r_267_; 
v_res_266_ = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_isBoolEq(v_e_265_);
lean_dec_ref(v_e_265_);
v_r_267_ = lean_box(v_res_266_);
return v_r_267_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg___lam__0(lean_object* v_relevantSymbols_268_, uint8_t v___x_269_, lean_object* v_x_270_){
_start:
{
if (lean_ptr_tag(v_x_270_) == 4)
{
lean_object* v_declName_271_; uint8_t v___x_272_; 
v_declName_271_ = lean_ctor_get(v_x_270_, 0);
v___x_272_ = l_Lean_NameSet_contains(v_relevantSymbols_268_, v_declName_271_);
return v___x_272_;
}
else
{
return v___x_269_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg___lam__0___boxed(lean_object* v_relevantSymbols_273_, lean_object* v___x_274_, lean_object* v_x_275_){
_start:
{
uint8_t v___x_1292__boxed_276_; uint8_t v_res_277_; lean_object* v_r_278_; 
v___x_1292__boxed_276_ = lean_unbox(v___x_274_);
v_res_277_ = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg___lam__0(v_relevantSymbols_273_, v___x_1292__boxed_276_, v_x_275_);
lean_dec_ref(v_x_275_);
lean_dec(v_relevantSymbols_273_);
v_r_278_ = lean_box(v_res_277_);
return v_r_278_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg(lean_object* v_e_279_, lean_object* v_a_280_){
_start:
{
lean_object* v_relevantSymbols_282_; 
v_relevantSymbols_282_ = lean_ctor_get(v_a_280_, 7);
if (!lean_is_scalar(v_relevantSymbols_282_))
{
uint8_t v___x_283_; lean_object* v___x_284_; lean_object* v___f_285_; lean_object* v___x_286_; 
v___x_283_ = 0;
v___x_284_ = lean_box(v___x_283_);
lean_inc_ref(v_relevantSymbols_282_);
v___f_285_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_285_, 0, v_relevantSymbols_282_);
lean_closure_set(v___f_285_, 1, v___x_284_);
v___x_286_ = lean_find_expr(v___f_285_, v_e_279_);
lean_dec_ref(v___f_285_);
if (!lean_is_scalar(v___x_286_))
{
uint8_t v___x_289_; uint8_t v_tag_290_; lean_object* v___x_291_; 
lean_dec_ref_known(v___x_286_, 1);
v___x_289_ = 1;
v_tag_290_ = 0;
v___x_291_ = lean_box(v___x_289_);
struct lean_results_1 _res = {v___x_291_, v_tag_290_};
return _res;
}
else
{
uint8_t v_tag_287_; lean_object* v___x_288_; 
v_tag_287_ = 0;
v___x_288_ = lean_box(v___x_283_);
struct lean_results_1 _res = {v___x_288_, v_tag_287_};
return _res;
}
}
else
{
uint8_t v___x_292_; uint8_t v_tag_293_; lean_object* v___x_294_; 
v___x_292_ = 0;
v_tag_293_ = 0;
v___x_294_ = lean_box(v___x_292_);
struct lean_results_1 _res = {v___x_294_, v_tag_293_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg___boxed(lean_object* v_e_295_, lean_object* v_a_296_, lean_object* v_a_297_){
_start:
{
lean_object* v_res_298_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg(v_e_295_, v_a_296_);
v_res_298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_298_, 0, _res.v0);
}
lean_dec_ref(v_a_296_);
lean_dec_ref(v_e_295_);
return v_res_298_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol(lean_object* v_e_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg(v_e_299_, v_a_302_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___boxed(lean_object* v_e_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_){
_start:
{
lean_object* v_res_325_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol(v_e_313_, v_a_314_, v_a_315_, v_a_316_, v_a_317_, v_a_318_, v_a_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_);
v_res_325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_325_, 0, _res.v0);
}
lean_dec(v_a_323_);
lean_dec_ref(v_a_322_);
lean_dec(v_a_321_);
lean_dec_ref(v_a_320_);
lean_dec(v_a_319_);
lean_dec_ref(v_a_318_);
lean_dec(v_a_317_);
lean_dec_ref(v_a_316_);
lean_dec(v_a_315_);
lean_dec(v_a_314_);
lean_dec_ref(v_e_313_);
return v_res_325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Relevance_isRelevantAtom(lean_object* v_e_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
uint8_t v___x_338_; uint8_t v___x_339_; 
v___x_338_ = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_isBoolEq(v_e_326_);
v___x_339_ = 1;
if (v___x_338_ == 0)
{
lean_object* v___y_340_; uint8_t v___y_341_; 
lean_inc_ref(v_e_326_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Solvers_isRelevantAtom(v_e_326_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_);
v___y_340_ = _res.v0;
v___y_341_ = _res.v1;
}
if (v___y_341_ == 0)
{
uint8_t v___x_342_; 
v___x_342_ = lean_unbox(v___y_340_);
lean_dec(v___y_340_);
if (v___x_342_ == 0)
{
lean_object* v___y_343_; uint8_t v___y_344_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg(v_e_326_, v_a_329_);
v___y_343_ = _res.v0;
v___y_344_ = _res.v1;
}
lean_dec_ref(v_e_326_);
struct lean_results_1 _res = {v___y_343_, v___y_344_};
return _res;
}
else
{
uint8_t v_tag_345_; lean_object* v___x_346_; 
lean_dec_ref(v_e_326_);
v_tag_345_ = 0;
v___x_346_ = lean_box(v___x_339_);
struct lean_results_1 _res = {v___x_346_, v_tag_345_};
return _res;
}
}
else
{
lean_dec_ref(v_e_326_);
struct lean_results_1 _res = {v___y_340_, v___y_341_};
return _res;
}
}
else
{
uint8_t v_tag_347_; lean_object* v___x_348_; 
lean_dec_ref(v_e_326_);
v_tag_347_ = 0;
v___x_348_ = lean_box(v___x_339_);
struct lean_results_1 _res = {v___x_348_, v_tag_347_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_isRelevantAtom___boxed(lean_object* v_e_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_){
_start:
{
lean_object* v_res_361_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Relevance_isRelevantAtom(v_e_349_, v_a_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_);
v_res_361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_361_, 0, _res.v0);
}
lean_dec(v_a_359_);
lean_dec_ref(v_a_358_);
lean_dec(v_a_357_);
lean_dec_ref(v_a_356_);
lean_dec(v_a_355_);
lean_dec_ref(v_a_354_);
lean_dec(v_a_353_);
lean_dec_ref(v_a_352_);
lean_dec(v_a_351_);
lean_dec(v_a_350_);
return v_res_361_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides(lean_object* v_e_364_){
_start:
{
lean_object* v___x_367_; uint8_t v___x_368_; 
v___x_367_ = l_Lean_Expr_cleanupAnnotations(v_e_364_);
v___x_368_ = l_Lean_Expr_isApp(v___x_367_);
if (v___x_368_ == 0)
{
lean_dec_ref(v___x_367_);
goto v___jp_365_;
}
else
{
lean_object* v___x_369_; uint8_t v___x_370_; 
v___x_369_ = l_Lean_Expr_appFnCleanup___redArg(v___x_367_);
v___x_370_ = l_Lean_Expr_isApp(v___x_369_);
if (v___x_370_ == 0)
{
lean_dec_ref(v___x_369_);
lean_dec_ref(v___x_367_);
goto v___jp_365_;
}
else
{
lean_object* v___x_371_; uint8_t v___x_372_; 
v___x_371_ = l_Lean_Expr_appFnCleanup___redArg(v___x_369_);
v___x_372_ = l_Lean_Expr_isApp(v___x_371_);
if (v___x_372_ == 0)
{
lean_dec_ref(v___x_371_);
lean_dec_ref(v___x_369_);
lean_dec_ref(v___x_367_);
goto v___jp_365_;
}
else
{
lean_object* v___x_373_; lean_object* v___x_374_; uint8_t v___x_375_; 
v___x_373_ = l_Lean_Expr_appFnCleanup___redArg(v___x_371_);
lean_dec_ref(v___x_371_);
v___x_374_ = ((lean_object*)(l_Lean_Meta_Grind_getRelationType_x3f___closed__7));
v___x_375_ = l_Lean_Expr_isConstOf(v___x_373_, v___x_374_);
lean_dec_ref(v___x_373_);
if (v___x_375_ == 0)
{
lean_dec_ref(v___x_369_);
lean_dec_ref(v___x_367_);
goto v___jp_365_;
}
else
{
lean_object* v_arg_376_; lean_object* v___y_378_; lean_object* v_arg_386_; uint8_t v___x_387_; 
v_arg_376_ = lean_ctor_get(v___x_367_, 1);
lean_inc_ref(v_arg_376_);
lean_dec_ref(v___x_367_);
v_arg_386_ = lean_ctor_get(v___x_369_, 1);
lean_inc_ref(v_arg_386_);
lean_dec_ref(v___x_369_);
v___x_387_ = l_Lean_Expr_isFVar(v_arg_386_);
if (v___x_387_ == 0)
{
lean_object* v___x_388_; 
lean_dec_ref(v_arg_386_);
v___x_388_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
v___y_378_ = v___x_388_;
goto v___jp_377_;
}
else
{
lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; 
v___x_389_ = lean_unsigned_to_nat(1u);
v___x_390_ = lean_mk_empty_array_with_capacity(v___x_389_);
v___x_391_ = lean_array_push(v___x_390_, v_arg_386_);
v___y_378_ = v___x_391_;
goto v___jp_377_;
}
v___jp_377_:
{
uint8_t v___x_379_; 
v___x_379_ = l_Lean_Expr_isFVar(v_arg_376_);
if (v___x_379_ == 0)
{
lean_object* v___x_380_; lean_object* v___x_381_; 
lean_dec_ref(v_arg_376_);
v___x_380_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
v___x_381_ = l_Array_append___redArg(v___y_378_, v___x_380_);
return v___x_381_;
}
else
{
lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_382_ = lean_unsigned_to_nat(1u);
v___x_383_ = lean_mk_empty_array_with_capacity(v___x_382_);
v___x_384_ = lean_array_push(v___x_383_, v_arg_376_);
v___x_385_ = l_Array_append___redArg(v___y_378_, v___x_384_);
lean_dec_ref(v___x_384_);
return v___x_385_;
}
}
}
}
}
}
v___jp_365_:
{
lean_object* v___x_366_; 
v___x_366_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
return v___x_366_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___boxed(lean_object* v_e_392_){
_start:
{
lean_object* v_res_393_; 
v_res_393_ = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides(v_e_392_);
lean_dec_ref(v_e_392_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getSkippedKeys_spec__0(lean_object* v_as_394_, size_t v_i_395_, size_t v_stop_396_, lean_object* v_b_397_){
_start:
{
lean_object* v___y_399_; uint8_t v___x_403_; 
v___x_403_ = lean_usize_dec_eq(v_i_395_, v_stop_396_);
if (v___x_403_ == 0)
{
lean_object* v___x_404_; uint8_t v___x_405_; 
v___x_404_ = lean_array_uget_borrowed(v_as_394_, v_i_395_);
v___x_405_ = l_Lean_Expr_hasLooseBVars(v___x_404_);
if (v___x_405_ == 0)
{
lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
lean_inc(v___x_404_);
v___x_406_ = lean_array_push(v_b_397_, v___x_404_);
v___x_407_ = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides(v___x_404_);
v___x_408_ = l_Array_append___redArg(v___x_406_, v___x_407_);
lean_dec_ref(v___x_407_);
v___y_399_ = v___x_408_;
goto v___jp_398_;
}
else
{
v___y_399_ = v_b_397_;
goto v___jp_398_;
}
}
else
{
return v_b_397_;
}
v___jp_398_:
{
size_t v___x_400_; size_t v___x_401_; 
v___x_400_ = ((size_t)1ULL);
v___x_401_ = lean_usize_add(v_i_395_, v___x_400_);
v_i_395_ = v___x_401_;
v_b_397_ = v___y_399_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getSkippedKeys_spec__0___boxed(lean_object* v_as_409_, lean_object* v_i_410_, lean_object* v_stop_411_, lean_object* v_b_412_){
_start:
{
size_t v_i_boxed_413_; size_t v_stop_boxed_414_; lean_object* v_res_415_; 
v_i_boxed_413_ = lean_unbox_usize(v_i_410_);
lean_dec(v_i_410_);
v_stop_boxed_414_ = lean_unbox_usize(v_stop_411_);
lean_dec(v_stop_411_);
v_res_415_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getSkippedKeys_spec__0(v_as_409_, v_i_boxed_413_, v_stop_boxed_414_, v_b_412_);
lean_dec_ref(v_as_409_);
return v_res_415_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_getSkippedKeys(lean_object* v_atoms_416_){
_start:
{
lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; uint8_t v___x_420_; 
v___x_417_ = lean_unsigned_to_nat(0u);
v___x_418_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
v___x_419_ = lean_array_get_size(v_atoms_416_);
v___x_420_ = lean_nat_dec_lt(v___x_417_, v___x_419_);
if (v___x_420_ == 0)
{
return v___x_418_;
}
else
{
size_t v___x_421_; size_t v___x_422_; lean_object* v___x_423_; 
v___x_421_ = ((size_t)0ULL);
v___x_422_ = lean_usize_of_nat(v___x_419_);
v___x_423_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getSkippedKeys_spec__0(v_atoms_416_, v___x_421_, v___x_422_, v___x_418_);
return v___x_423_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_getSkippedKeys___boxed(lean_object* v_atoms_424_){
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l_Lean_Meta_Grind_Relevance_getSkippedKeys(v_atoms_424_);
lean_dec_ref(v_atoms_424_);
return v_res_425_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__1(lean_object* v_as_426_, size_t v_i_427_, size_t v_stop_428_, lean_object* v_b_429_){
_start:
{
lean_object* v___y_431_; uint8_t v___x_435_; 
v___x_435_ = lean_usize_dec_eq(v_i_427_, v_stop_428_);
if (v___x_435_ == 0)
{
lean_object* v___x_436_; uint8_t v___x_437_; 
v___x_436_ = lean_array_uget_borrowed(v_as_426_, v_i_427_);
v___x_437_ = l_Lean_Expr_hasLooseBVars(v___x_436_);
if (v___x_437_ == 0)
{
lean_object* v___x_438_; 
lean_inc(v___x_436_);
v___x_438_ = lean_array_push(v_b_429_, v___x_436_);
v___y_431_ = v___x_438_;
goto v___jp_430_;
}
else
{
v___y_431_ = v_b_429_;
goto v___jp_430_;
}
}
else
{
return v_b_429_;
}
v___jp_430_:
{
size_t v___x_432_; size_t v___x_433_; 
v___x_432_ = ((size_t)1ULL);
v___x_433_ = lean_usize_add(v_i_427_, v___x_432_);
v_i_427_ = v___x_433_;
v_b_429_ = v___y_431_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__1___boxed(lean_object* v_as_439_, lean_object* v_i_440_, lean_object* v_stop_441_, lean_object* v_b_442_){
_start:
{
size_t v_i_boxed_443_; size_t v_stop_boxed_444_; lean_object* v_res_445_; 
v_i_boxed_443_ = lean_unbox_usize(v_i_440_);
lean_dec(v_i_440_);
v_stop_boxed_444_ = lean_unbox_usize(v_stop_441_);
lean_dec(v_stop_441_);
v_res_445_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__1(v_as_439_, v_i_boxed_443_, v_stop_boxed_444_, v_b_442_);
lean_dec_ref(v_as_439_);
return v_res_445_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__2(lean_object* v_as_446_, size_t v_i_447_, size_t v_stop_448_, lean_object* v_b_449_){
_start:
{
uint8_t v___x_450_; 
v___x_450_ = lean_usize_dec_eq(v_i_447_, v_stop_448_);
if (v___x_450_ == 0)
{
lean_object* v___x_451_; lean_object* v___x_452_; size_t v___x_453_; size_t v___x_454_; 
v___x_451_ = lean_array_uget_borrowed(v_as_446_, v_i_447_);
lean_inc(v___x_451_);
v___x_452_ = l_Lean_collectFVars(v_b_449_, v___x_451_);
v___x_453_ = ((size_t)1ULL);
v___x_454_ = lean_usize_add(v_i_447_, v___x_453_);
v_i_447_ = v___x_454_;
v_b_449_ = v___x_452_;
goto _start;
}
else
{
return v_b_449_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__2___boxed(lean_object* v_as_456_, lean_object* v_i_457_, lean_object* v_stop_458_, lean_object* v_b_459_){
_start:
{
size_t v_i_boxed_460_; size_t v_stop_boxed_461_; lean_object* v_res_462_; 
v_i_boxed_460_ = lean_unbox_usize(v_i_457_);
lean_dec(v_i_457_);
v_stop_boxed_461_ = lean_unbox_usize(v_stop_458_);
lean_dec(v_stop_458_);
v_res_462_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__2(v_as_456_, v_i_boxed_460_, v_stop_boxed_461_, v_b_459_);
lean_dec_ref(v_as_456_);
return v_res_462_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__0(lean_object* v_as_463_, size_t v_i_464_, size_t v_stop_465_, lean_object* v_b_466_){
_start:
{
uint8_t v___x_467_; 
v___x_467_ = lean_usize_dec_eq(v_i_464_, v_stop_465_);
if (v___x_467_ == 0)
{
lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; size_t v___x_471_; size_t v___x_472_; 
v___x_468_ = lean_array_uget_borrowed(v_as_463_, v_i_464_);
lean_inc(v___x_468_);
v___x_469_ = l_Lean_mkFVar(v___x_468_);
v___x_470_ = lean_array_push(v_b_466_, v___x_469_);
v___x_471_ = ((size_t)1ULL);
v___x_472_ = lean_usize_add(v_i_464_, v___x_471_);
v_i_464_ = v___x_472_;
v_b_466_ = v___x_470_;
goto _start;
}
else
{
return v_b_466_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__0___boxed(lean_object* v_as_474_, lean_object* v_i_475_, lean_object* v_stop_476_, lean_object* v_b_477_){
_start:
{
size_t v_i_boxed_478_; size_t v_stop_boxed_479_; lean_object* v_res_480_; 
v_i_boxed_478_ = lean_unbox_usize(v_i_475_);
lean_dec(v_i_475_);
v_stop_boxed_479_ = lean_unbox_usize(v_stop_476_);
lean_dec(v_stop_476_);
v_res_480_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__0(v_as_474_, v_i_boxed_478_, v_stop_boxed_479_, v_b_477_);
lean_dec_ref(v_as_474_);
return v_res_480_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__1(void){
_start:
{
lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; 
v___x_483_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__0));
v___x_484_ = lean_box(1);
v___x_485_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_484_, v___x_483_);
return v___x_485_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_getRelevantKeys(lean_object* v_atoms_486_){
_start:
{
lean_object* v___x_487_; lean_object* v___y_489_; lean_object* v___y_490_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___y_501_; uint8_t v___x_506_; 
v___x_487_ = lean_unsigned_to_nat(0u);
v___x_497_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__0));
v___x_498_ = lean_obj_once(&l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__1, &l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__1_once, _init_l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__1);
v___x_499_ = lean_array_get_size(v_atoms_486_);
v___x_506_ = lean_nat_dec_lt(v___x_487_, v___x_499_);
if (v___x_506_ == 0)
{
v___y_501_ = v___x_498_;
goto v___jp_500_;
}
else
{
size_t v___x_507_; size_t v___x_508_; lean_object* v___x_509_; 
v___x_507_ = ((size_t)0ULL);
v___x_508_ = lean_usize_of_nat(v___x_499_);
v___x_509_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__2(v_atoms_486_, v___x_507_, v___x_508_, v___x_498_);
v___y_501_ = v___x_509_;
goto v___jp_500_;
}
v___jp_488_:
{
lean_object* v_fvarIds_491_; lean_object* v___x_492_; uint8_t v___x_493_; 
v_fvarIds_491_ = lean_ctor_get(v___y_489_, 2);
lean_inc_ref(v_fvarIds_491_);
lean_dec_ref(v___y_489_);
v___x_492_ = lean_array_get_size(v_fvarIds_491_);
v___x_493_ = lean_nat_dec_lt(v___x_487_, v___x_492_);
if (v___x_493_ == 0)
{
lean_dec_ref(v_fvarIds_491_);
return v___y_490_;
}
else
{
size_t v___x_494_; size_t v___x_495_; lean_object* v___x_496_; 
v___x_494_ = ((size_t)0ULL);
v___x_495_ = lean_usize_of_nat(v___x_492_);
v___x_496_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__0(v_fvarIds_491_, v___x_494_, v___x_495_, v___y_490_);
lean_dec_ref(v_fvarIds_491_);
return v___x_496_;
}
}
v___jp_500_:
{
uint8_t v___x_502_; 
v___x_502_ = lean_nat_dec_lt(v___x_487_, v___x_499_);
if (v___x_502_ == 0)
{
v___y_489_ = v___y_501_;
v___y_490_ = v___x_497_;
goto v___jp_488_;
}
else
{
size_t v___x_503_; size_t v___x_504_; lean_object* v___x_505_; 
v___x_503_ = ((size_t)0ULL);
v___x_504_ = lean_usize_of_nat(v___x_499_);
v___x_505_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__1(v_atoms_486_, v___x_503_, v___x_504_, v___x_497_);
v___y_489_ = v___y_501_;
v___y_490_ = v___x_505_;
goto v___jp_488_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_getRelevantKeys___boxed(lean_object* v_atoms_510_){
_start:
{
lean_object* v_res_511_; 
v_res_511_ = l_Lean_Meta_Grind_Relevance_getRelevantKeys(v_atoms_510_);
lean_dec_ref(v_atoms_510_);
return v_res_511_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg(lean_object* v_keys_512_, lean_object* v_k_513_, uint8_t v_miss_514_, size_t v_i_515_){
_start:
{
size_t v___x_516_; uint8_t v___x_517_; 
v___x_516_ = lean_array_size(v_keys_512_);
v___x_517_ = lean_usize_dec_lt(v_i_515_, v___x_516_);
if (v___x_517_ == 0)
{
return v_miss_514_;
}
else
{
lean_object* v_key_518_; uint8_t v___x_519_; 
v_key_518_ = lean_array_uget_borrowed(v_keys_512_, v_i_515_);
v___x_519_ = lean_expr_eqv(v_k_513_, v_key_518_);
if (v___x_519_ == 0)
{
size_t v___x_520_; size_t v___x_521_; 
v___x_520_ = ((size_t)1ULL);
v___x_521_ = lean_usize_add(v_i_515_, v___x_520_);
v_i_515_ = v___x_521_;
goto _start;
}
else
{
return v___x_519_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_keys_523_, lean_object* v_k_524_, lean_object* v_miss_525_, lean_object* v_i_526_){
_start:
{
uint8_t v_miss_boxed_527_; size_t v_i_boxed_528_; uint8_t v_res_529_; lean_object* v_r_530_; 
v_miss_boxed_527_ = lean_unbox(v_miss_525_);
v_i_boxed_528_ = lean_unbox_usize(v_i_526_);
lean_dec(v_i_526_);
v_res_529_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg(v_keys_523_, v_k_524_, v_miss_boxed_527_, v_i_boxed_528_);
lean_dec_ref(v_k_524_);
lean_dec_ref(v_keys_523_);
v_r_530_ = lean_box(v_res_529_);
return v_r_530_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg(lean_object* v_x_531_, size_t v_x_532_, lean_object* v_x_533_){
_start:
{
if (lean_ptr_tag(v_x_531_) == 0)
{
lean_object* v_es_534_; lean_object* v___x_535_; size_t v___x_536_; size_t v___x_537_; lean_object* v_j_538_; lean_object* v___x_539_; 
v_es_534_ = lean_ctor_get(v_x_531_, 0);
v___x_535_ = lean_box(2);
v___x_536_ = ((size_t)31ULL);
v___x_537_ = lean_usize_land(v_x_532_, v___x_536_);
v_j_538_ = lean_usize_to_nat(v___x_537_);
v___x_539_ = lean_array_get_borrowed(v___x_535_, v_es_534_, v_j_538_);
lean_dec(v_j_538_);
switch(lean_obj_tag(v___x_539_))
{
case 0:
{
lean_object* v_key_540_; uint8_t v___x_541_; 
v_key_540_ = lean_ctor_get(v___x_539_, 0);
v___x_541_ = lean_expr_eqv(v_x_533_, v_key_540_);
return v___x_541_;
}
case 1:
{
lean_object* v_node_542_; size_t v___x_543_; size_t v___x_544_; 
v_node_542_ = lean_ctor_get(v___x_539_, 0);
v___x_543_ = ((size_t)5ULL);
v___x_544_ = lean_usize_shift_right(v_x_532_, v___x_543_);
v_x_531_ = v_node_542_;
v_x_532_ = v___x_544_;
goto _start;
}
case 2:
{
uint8_t v___x_546_; 
v___x_546_ = 0;
return v___x_546_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_547_; uint8_t v___x_548_; size_t v_i_549_; uint8_t v___x_550_; 
v_ks_547_ = lean_ctor_get(v_x_531_, 0);
v___x_548_ = 0;
v_i_549_ = ((size_t)0ULL);
v___x_550_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg(v_ks_547_, v_x_533_, v___x_548_, v_i_549_);
return v___x_550_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg___boxed(lean_object* v_x_551_, lean_object* v_x_552_, lean_object* v_x_553_){
_start:
{
size_t v_x_10031__boxed_554_; uint8_t v_res_555_; lean_object* v_r_556_; 
v_x_10031__boxed_554_ = lean_unbox_usize(v_x_552_);
lean_dec(v_x_552_);
v_res_555_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg(v_x_551_, v_x_10031__boxed_554_, v_x_553_);
lean_dec_ref(v_x_553_);
lean_dec_ref(v_x_551_);
v_r_556_ = lean_box(v_res_555_);
return v_r_556_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(lean_object* v_x_557_, lean_object* v_x_558_){
_start:
{
uint64_t v___x_559_; size_t v___x_560_; uint8_t v___x_561_; 
v___x_559_ = l_Lean_Expr_hash(v_x_558_);
v___x_560_ = lean_uint64_to_usize(v___x_559_);
v___x_561_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg(v_x_557_, v___x_560_, v_x_558_);
return v___x_561_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg___boxed(lean_object* v_x_562_, lean_object* v_x_563_){
_start:
{
uint8_t v_res_564_; lean_object* v_r_565_; 
v_res_564_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(v_x_562_, v_x_563_);
lean_dec_ref(v_x_563_);
lean_dec_ref(v_x_562_);
v_r_565_ = lean_box(v_res_564_);
return v_r_565_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2(lean_object* v___x_566_, lean_object* v_as_567_, size_t v_i_568_, size_t v_stop_569_){
_start:
{
uint8_t v___x_570_; 
v___x_570_ = lean_usize_dec_eq(v_i_568_, v_stop_569_);
if (v___x_570_ == 0)
{
lean_object* v___x_571_; uint8_t v___x_572_; 
v___x_571_ = lean_array_uget_borrowed(v_as_567_, v_i_568_);
v___x_572_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(v___x_566_, v___x_571_);
if (v___x_572_ == 0)
{
size_t v___x_573_; size_t v___x_574_; 
v___x_573_ = ((size_t)1ULL);
v___x_574_ = lean_usize_add(v_i_568_, v___x_573_);
v_i_568_ = v___x_574_;
goto _start;
}
else
{
return v___x_572_;
}
}
else
{
uint8_t v___x_576_; 
v___x_576_ = 0;
return v___x_576_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2___boxed(lean_object* v___x_577_, lean_object* v_as_578_, lean_object* v_i_579_, lean_object* v_stop_580_){
_start:
{
size_t v_i_boxed_581_; size_t v_stop_boxed_582_; uint8_t v_res_583_; lean_object* v_r_584_; 
v_i_boxed_581_ = lean_unbox_usize(v_i_579_);
lean_dec(v_i_579_);
v_stop_boxed_582_ = lean_unbox_usize(v_stop_580_);
lean_dec(v_stop_580_);
v_res_583_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2(v___x_577_, v_as_578_, v_i_boxed_581_, v_stop_boxed_582_);
lean_dec_ref(v_as_578_);
lean_dec_ref(v___x_577_);
v_r_584_ = lean_box(v_res_583_);
return v_r_584_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0(lean_object* v___x_588_, lean_object* v_as_589_, size_t v_sz_590_, size_t v_i_591_, lean_object* v_b_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
uint8_t v___x_604_; 
v___x_604_ = lean_usize_dec_lt(v_i_591_, v_sz_590_);
if (v___x_604_ == 0)
{
uint8_t v_tag_605_; 
lean_dec_ref(v___x_588_);
v_tag_605_ = 0;
struct lean_results_1 _res = {v_b_592_, v_tag_605_};
return _res;
}
else
{
lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v_a_608_; lean_object* v___y_609_; uint8_t v___y_610_; 
lean_dec_ref(v_b_592_);
v___x_606_ = lean_box(0);
v___x_607_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___closed__0));
v_a_608_ = lean_array_uget_borrowed(v_as_589_, v_i_591_);
lean_inc(v_a_608_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Relevance_isRelevantAtom(v_a_608_, v___y_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
v___y_609_ = _res.v0;
v___y_610_ = _res.v1;
}
if (v___y_610_ == 0)
{
uint8_t v___x_611_; 
v___x_611_ = lean_unbox(v___y_609_);
lean_dec(v___y_609_);
if (v___x_611_ == 0)
{
size_t v___x_612_; size_t v___x_613_; 
v___x_612_ = ((size_t)1ULL);
v___x_613_ = lean_usize_add(v_i_591_, v___x_612_);
v_i_591_ = v___x_613_;
v_b_592_ = v___x_607_;
goto _start;
}
else
{
lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; uint8_t v_tag_620_; 
v___x_616_ = lean_box(v___x_604_);
v___x_617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_617_, 0, v___x_616_);
lean_ctor_set(v___x_617_, 1, v___x_588_);
v___x_618_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_618_, 0, v___x_617_);
v___x_619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_619_, 0, v___x_618_);
lean_ctor_set(v___x_619_, 1, v___x_606_);
v_tag_620_ = 0;
struct lean_results_1 _res = {v___x_619_, v_tag_620_};
return _res;
}
}
else
{
uint8_t v_tag_621_; 
lean_dec_ref(v___x_588_);
v_tag_621_ = 1;
struct lean_results_1 _res = {v___y_609_, v_tag_621_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___boxed(lean_object* v___x_622_, lean_object* v_as_623_, lean_object* v_sz_624_, lean_object* v_i_625_, lean_object* v_b_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_, lean_object* v___y_636_, lean_object* v___y_637_){
_start:
{
size_t v_sz_boxed_638_; size_t v_i_boxed_639_; lean_object* v_res_640_; 
v_sz_boxed_638_ = lean_unbox_usize(v_sz_624_);
lean_dec(v_sz_624_);
v_i_boxed_639_ = lean_unbox_usize(v_i_625_);
lean_dec(v_i_625_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0(v___x_622_, v_as_623_, v_sz_boxed_638_, v_i_boxed_639_, v_b_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_, v___y_635_, v___y_636_);
v_res_640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_640_, 0, _res.v0);
}
lean_dec(v___y_636_);
lean_dec_ref(v___y_635_);
lean_dec(v___y_634_);
lean_dec_ref(v___y_633_);
lean_dec(v___y_632_);
lean_dec_ref(v___y_631_);
lean_dec(v___y_630_);
lean_dec_ref(v___y_629_);
lean_dec(v___y_628_);
lean_dec(v___y_627_);
lean_dec_ref(v_as_623_);
return v_res_640_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Relevance_checkFact(lean_object* v_prop_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_, lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v_a_650_, lean_object* v_a_651_){
_start:
{
lean_object* v___y_654_; uint8_t v___y_655_; lean_object* v___y_675_; uint8_t v___y_676_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_644_);
v___y_675_ = _res.v0;
v___y_676_ = _res.v1;
}
if (v___y_676_ == 0)
{
lean_object* v_ematch_677_; lean_object* v_genLocal_678_; lean_object* v___x_679_; uint8_t v___y_681_; uint8_t v___x_710_; 
v_ematch_677_ = lean_ctor_get(v___y_675_, 2);
lean_inc(v_ematch_677_);
v_genLocal_678_ = lean_ctor_get(v___y_675_, 4);
lean_inc(v_genLocal_678_);
lean_dec(v___y_675_);
v___x_679_ = lean_unsigned_to_nat(0u);
v___x_710_ = lean_nat_dec_lt(v___x_679_, v_ematch_677_);
lean_dec(v_ematch_677_);
if (v___x_710_ == 0)
{
lean_dec(v_genLocal_678_);
v___y_681_ = v___x_710_;
goto v___jp_680_;
}
else
{
uint8_t v___x_711_; 
v___x_711_ = lean_nat_dec_lt(v___x_679_, v_genLocal_678_);
lean_dec(v_genLocal_678_);
v___y_681_ = v___x_711_;
goto v___jp_680_;
}
v___jp_680_:
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; uint8_t v___x_685_; uint8_t v___x_686_; 
v___x_682_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
v___x_683_ = l_Lean_Meta_Grind_Relevance_collectAtoms(v_prop_641_, v___y_681_, v___x_682_);
v___x_684_ = lean_array_get_size(v___x_683_);
v___x_685_ = lean_nat_dec_eq(v___x_684_, v___x_679_);
v___x_686_ = 1;
if (v___x_685_ == 0)
{
lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; uint8_t v___x_690_; 
v___x_687_ = lean_st_ref_get(v_a_642_);
v___x_688_ = l_Lean_Meta_Grind_Relevance_getSkippedKeys(v___x_683_);
v___x_689_ = lean_array_get_size(v___x_688_);
v___x_690_ = lean_nat_dec_lt(v___x_679_, v___x_689_);
if (v___x_690_ == 0)
{
lean_dec_ref(v___x_688_);
lean_dec(v___x_687_);
v___y_654_ = v___x_683_;
v___y_655_ = v___x_690_;
goto v___jp_653_;
}
else
{
lean_object* v_toGoalState_691_; lean_object* v_relevance_692_; 
v_toGoalState_691_ = lean_ctor_get(v___x_687_, 0);
lean_inc_ref(v_toGoalState_691_);
lean_dec(v___x_687_);
v_relevance_692_ = lean_ctor_get(v_toGoalState_691_, 21);
lean_inc_ref(v_relevance_692_);
lean_dec_ref(v_toGoalState_691_);
if (v___x_690_ == 0)
{
lean_dec_ref(v_relevance_692_);
lean_dec_ref(v___x_688_);
v___y_654_ = v___x_683_;
v___y_655_ = v___x_690_;
goto v___jp_653_;
}
else
{
lean_object* v_keys_693_; lean_object* v___x_695_; uint8_t v_isShared_696_; uint8_t v_isSharedCheck_705_; 
v_keys_693_ = lean_ctor_get(v_relevance_692_, 0);
v_isSharedCheck_705_ = !lean_is_exclusive(v_relevance_692_);
if (v_isSharedCheck_705_ == 0)
{
lean_object* v_unused_706_; 
v_unused_706_ = lean_ctor_get(v_relevance_692_, 1);
lean_dec(v_unused_706_);
v___x_695_ = v_relevance_692_;
v_isShared_696_ = v_isSharedCheck_705_;
goto v_resetjp_694_;
}
else
{
lean_inc(v_keys_693_);
lean_dec(v_relevance_692_);
v___x_695_ = lean_box(0);
v_isShared_696_ = v_isSharedCheck_705_;
goto v_resetjp_694_;
}
v_resetjp_694_:
{
size_t v___x_697_; size_t v___x_698_; uint8_t v___x_699_; 
v___x_697_ = ((size_t)0ULL);
v___x_698_ = lean_usize_of_nat(v___x_689_);
v___x_699_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2(v_keys_693_, v___x_688_, v___x_697_, v___x_698_);
lean_dec_ref(v___x_688_);
lean_dec_ref(v_keys_693_);
if (v___x_699_ == 0)
{
lean_del_object(v___x_695_);
v___y_654_ = v___x_683_;
v___y_655_ = v___x_699_;
goto v___jp_653_;
}
else
{
lean_object* v___x_700_; lean_object* v___x_702_; 
v___x_700_ = lean_box(v___x_686_);
if (v_isShared_696_ == 0)
{
lean_ctor_set(v___x_695_, 1, v___x_683_);
lean_ctor_set(v___x_695_, 0, v___x_700_);
v___x_702_ = v___x_695_;
goto v_reusejp_701_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v___x_700_);
lean_ctor_set(v_reuseFailAlloc_704_, 1, v___x_683_);
v___x_702_ = v_reuseFailAlloc_704_;
goto v_reusejp_701_;
}
v_reusejp_701_:
{
uint8_t v_tag_703_; 
v_tag_703_ = 0;
struct lean_results_1 _res = {v___x_702_, v_tag_703_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_707_; lean_object* v___x_708_; uint8_t v_tag_709_; 
v___x_707_ = lean_box(v___x_686_);
v___x_708_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_708_, 0, v___x_707_);
lean_ctor_set(v___x_708_, 1, v___x_683_);
v_tag_709_ = 0;
struct lean_results_1 _res = {v___x_708_, v_tag_709_};
return _res;
}
}
}
else
{
uint8_t v_tag_712_; 
lean_dec_ref(v_prop_641_);
v_tag_712_ = 1;
struct lean_results_1 _res = {v___y_675_, v_tag_712_};
return _res;
}
v___jp_653_:
{
lean_object* v___x_656_; size_t v_sz_657_; size_t v___x_658_; lean_object* v___y_659_; uint8_t v___y_660_; 
v___x_656_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___closed__0));
v_sz_657_ = lean_array_size(v___y_654_);
v___x_658_ = ((size_t)0ULL);
lean_inc_ref(v___y_654_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0(v___y_654_, v___y_654_, v_sz_657_, v___x_658_, v___x_656_, v_a_642_, v_a_643_, v_a_644_, v_a_645_, v_a_646_, v_a_647_, v_a_648_, v_a_649_, v_a_650_, v_a_651_);
v___y_659_ = _res.v0;
v___y_660_ = _res.v1;
}
if (v___y_660_ == 0)
{
lean_object* v_fst_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_672_; 
v_fst_661_ = lean_ctor_get(v___y_659_, 0);
v_isSharedCheck_672_ = !lean_is_exclusive(v___y_659_);
if (v_isSharedCheck_672_ == 0)
{
lean_object* v_unused_673_; 
v_unused_673_ = lean_ctor_get(v___y_659_, 1);
lean_dec(v_unused_673_);
v___x_663_ = v___y_659_;
v_isShared_664_ = v_isSharedCheck_672_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_fst_661_);
lean_dec(v___y_659_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_672_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
if (!lean_is_scalar(v_fst_661_))
{
lean_object* v_val_670_; uint8_t v_tag_671_; 
lean_del_object(v___x_663_);
lean_dec_ref(v___y_654_);
v_val_670_ = lean_ctor_get(v_fst_661_, 0);
lean_inc(v_val_670_);
lean_dec_ref_known(v_fst_661_, 1);
v_tag_671_ = 0;
struct lean_results_1 _res = {v_val_670_, v_tag_671_};
return _res;
}
else
{
lean_object* v___x_665_; lean_object* v___x_667_; 
v___x_665_ = lean_box(v___y_655_);
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 1, v___y_654_);
lean_ctor_set(v___x_663_, 0, v___x_665_);
v___x_667_ = v___x_663_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v___x_665_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v___y_654_);
v___x_667_ = v_reuseFailAlloc_669_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
uint8_t v_tag_668_; 
v_tag_668_ = 0;
struct lean_results_1 _res = {v___x_667_, v_tag_668_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_674_; 
lean_dec_ref(v___y_654_);
v_tag_674_ = 1;
struct lean_results_1 _res = {v___y_659_, v_tag_674_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_checkFact___boxed(lean_object* v_prop_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_){
_start:
{
lean_object* v_res_725_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Relevance_checkFact(v_prop_713_, v_a_714_, v_a_715_, v_a_716_, v_a_717_, v_a_718_, v_a_719_, v_a_720_, v_a_721_, v_a_722_, v_a_723_);
v_res_725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_725_, 0, _res.v0);
}
lean_dec(v_a_723_);
lean_dec_ref(v_a_722_);
lean_dec(v_a_721_);
lean_dec_ref(v_a_720_);
lean_dec(v_a_719_);
lean_dec_ref(v_a_718_);
lean_dec(v_a_717_);
lean_dec_ref(v_a_716_);
lean_dec(v_a_715_);
lean_dec(v_a_714_);
return v_res_725_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1(lean_object* v_00_u03b2_726_, lean_object* v_x_727_, lean_object* v_x_728_){
_start:
{
uint8_t v___x_729_; 
v___x_729_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(v_x_727_, v_x_728_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___boxed(lean_object* v_00_u03b2_730_, lean_object* v_x_731_, lean_object* v_x_732_){
_start:
{
uint8_t v_res_733_; lean_object* v_r_734_; 
v_res_733_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1(v_00_u03b2_730_, v_x_731_, v_x_732_);
lean_dec_ref(v_x_732_);
lean_dec_ref(v_x_731_);
v_r_734_ = lean_box(v_res_733_);
return v_r_734_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1(lean_object* v_00_u03b2_735_, lean_object* v_x_736_, size_t v_x_737_, lean_object* v_x_738_){
_start:
{
uint8_t v___x_739_; 
v___x_739_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg(v_x_736_, v_x_737_, v_x_738_);
return v___x_739_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___boxed(lean_object* v_00_u03b2_740_, lean_object* v_x_741_, lean_object* v_x_742_, lean_object* v_x_743_){
_start:
{
size_t v_x_10321__boxed_744_; uint8_t v_res_745_; lean_object* v_r_746_; 
v_x_10321__boxed_744_ = lean_unbox_usize(v_x_742_);
lean_dec(v_x_742_);
v_res_745_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1(v_00_u03b2_740_, v_x_741_, v_x_10321__boxed_744_, v_x_743_);
lean_dec_ref(v_x_743_);
lean_dec_ref(v_x_741_);
v_r_746_ = lean_box(v_res_745_);
return v_r_746_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_747_, lean_object* v_keys_748_, lean_object* v_vals_749_, lean_object* v_heq_750_, lean_object* v_k_751_, uint8_t v_miss_752_, size_t v_i_753_){
_start:
{
uint8_t v___x_754_; 
v___x_754_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg(v_keys_748_, v_k_751_, v_miss_752_, v_i_753_);
return v___x_754_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_755_, lean_object* v_keys_756_, lean_object* v_vals_757_, lean_object* v_heq_758_, lean_object* v_k_759_, lean_object* v_miss_760_, lean_object* v_i_761_){
_start:
{
uint8_t v_miss_boxed_762_; size_t v_i_boxed_763_; uint8_t v_res_764_; lean_object* v_r_765_; 
v_miss_boxed_762_ = lean_unbox(v_miss_760_);
v_i_boxed_763_ = lean_unbox_usize(v_i_761_);
lean_dec(v_i_761_);
v_res_764_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2(v_00_u03b2_755_, v_keys_756_, v_vals_757_, v_heq_758_, v_k_759_, v_miss_boxed_762_, v_i_boxed_763_);
lean_dec_ref(v_k_759_);
lean_dec_ref(v_vals_757_);
lean_dec_ref(v_keys_756_);
v_r_765_ = lean_box(v_res_764_);
return v_r_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1_spec__10___redArg(lean_object* v_x_766_, lean_object* v_x_767_, lean_object* v_x_768_, lean_object* v_x_769_){
_start:
{
lean_object* v_ks_770_; lean_object* v_vs_771_; lean_object* v___x_773_; uint8_t v_isShared_774_; uint8_t v_isSharedCheck_795_; 
v_ks_770_ = lean_ctor_get(v_x_766_, 0);
v_vs_771_ = lean_ctor_get(v_x_766_, 1);
v_isSharedCheck_795_ = !lean_is_exclusive(v_x_766_);
if (v_isSharedCheck_795_ == 0)
{
v___x_773_ = v_x_766_;
v_isShared_774_ = v_isSharedCheck_795_;
goto v_resetjp_772_;
}
else
{
lean_inc(v_vs_771_);
lean_inc(v_ks_770_);
lean_dec(v_x_766_);
v___x_773_ = lean_box(0);
v_isShared_774_ = v_isSharedCheck_795_;
goto v_resetjp_772_;
}
v_resetjp_772_:
{
lean_object* v___x_775_; uint8_t v___x_776_; 
v___x_775_ = lean_array_get_size(v_ks_770_);
v___x_776_ = lean_nat_dec_lt(v_x_767_, v___x_775_);
if (v___x_776_ == 0)
{
lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_780_; 
lean_dec(v_x_767_);
v___x_777_ = lean_array_push(v_ks_770_, v_x_768_);
v___x_778_ = lean_array_push(v_vs_771_, v_x_769_);
if (v_isShared_774_ == 0)
{
lean_ctor_set(v___x_773_, 1, v___x_778_);
lean_ctor_set(v___x_773_, 0, v___x_777_);
v___x_780_ = v___x_773_;
goto v_reusejp_779_;
}
else
{
lean_object* v_reuseFailAlloc_781_; 
v_reuseFailAlloc_781_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_781_, 0, v___x_777_);
lean_ctor_set(v_reuseFailAlloc_781_, 1, v___x_778_);
v___x_780_ = v_reuseFailAlloc_781_;
goto v_reusejp_779_;
}
v_reusejp_779_:
{
return v___x_780_;
}
}
else
{
lean_object* v_k_x27_782_; uint8_t v___x_783_; 
v_k_x27_782_ = lean_array_fget_borrowed(v_ks_770_, v_x_767_);
v___x_783_ = lean_expr_eqv(v_x_768_, v_k_x27_782_);
if (v___x_783_ == 0)
{
lean_object* v___x_785_; 
if (v_isShared_774_ == 0)
{
v___x_785_ = v___x_773_;
goto v_reusejp_784_;
}
else
{
lean_object* v_reuseFailAlloc_789_; 
v_reuseFailAlloc_789_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_789_, 0, v_ks_770_);
lean_ctor_set(v_reuseFailAlloc_789_, 1, v_vs_771_);
v___x_785_ = v_reuseFailAlloc_789_;
goto v_reusejp_784_;
}
v_reusejp_784_:
{
lean_object* v___x_786_; lean_object* v___x_787_; 
v___x_786_ = lean_unsigned_to_nat(1u);
v___x_787_ = lean_nat_add(v_x_767_, v___x_786_);
lean_dec(v_x_767_);
v_x_766_ = v___x_785_;
v_x_767_ = v___x_787_;
goto _start;
}
}
else
{
lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_793_; 
v___x_790_ = lean_array_fset(v_ks_770_, v_x_767_, v_x_768_);
v___x_791_ = lean_array_fset(v_vs_771_, v_x_767_, v_x_769_);
lean_dec(v_x_767_);
if (v_isShared_774_ == 0)
{
lean_ctor_set(v___x_773_, 1, v___x_791_);
lean_ctor_set(v___x_773_, 0, v___x_790_);
v___x_793_ = v___x_773_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_794_; 
v_reuseFailAlloc_794_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_794_, 0, v___x_790_);
lean_ctor_set(v_reuseFailAlloc_794_, 1, v___x_791_);
v___x_793_ = v_reuseFailAlloc_794_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
return v___x_793_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1___redArg(lean_object* v_n_796_, lean_object* v_k_797_, lean_object* v_v_798_){
_start:
{
lean_object* v___x_799_; lean_object* v___x_800_; 
v___x_799_ = lean_unsigned_to_nat(0u);
v___x_800_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1_spec__10___redArg(v_n_796_, v___x_799_, v_k_797_, v_v_798_);
return v___x_800_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_801_; 
v___x_801_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_801_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(lean_object* v_x_802_, size_t v_x_803_, size_t v_x_804_, lean_object* v_x_805_, lean_object* v_x_806_){
_start:
{
if (lean_ptr_tag(v_x_802_) == 0)
{
lean_object* v_es_807_; size_t v___x_808_; size_t v___x_809_; lean_object* v_j_810_; lean_object* v___x_811_; uint8_t v___x_812_; 
v_es_807_ = lean_ctor_get(v_x_802_, 0);
v___x_808_ = ((size_t)31ULL);
v___x_809_ = lean_usize_land(v_x_803_, v___x_808_);
v_j_810_ = lean_usize_to_nat(v___x_809_);
v___x_811_ = lean_array_get_size(v_es_807_);
v___x_812_ = lean_nat_dec_lt(v_j_810_, v___x_811_);
if (v___x_812_ == 0)
{
lean_dec(v_j_810_);
lean_dec(v_x_806_);
lean_dec_ref(v_x_805_);
return v_x_802_;
}
else
{
lean_object* v___x_814_; uint8_t v_isShared_815_; uint8_t v_isSharedCheck_852_; 
lean_inc_ref(v_es_807_);
v_isSharedCheck_852_ = !lean_is_exclusive(v_x_802_);
if (v_isSharedCheck_852_ == 0)
{
lean_object* v_unused_853_; 
v_unused_853_ = lean_ctor_get(v_x_802_, 0);
lean_dec(v_unused_853_);
v___x_814_ = v_x_802_;
v_isShared_815_ = v_isSharedCheck_852_;
goto v_resetjp_813_;
}
else
{
lean_dec(v_x_802_);
v___x_814_ = lean_box(0);
v_isShared_815_ = v_isSharedCheck_852_;
goto v_resetjp_813_;
}
v_resetjp_813_:
{
lean_object* v_xs_816_; lean_object* v_v_817_; lean_object* v___x_818_; lean_object* v_xs_x27_819_; lean_object* v___y_821_; 
v_xs_816_ = lean_ensure_exclusive_array(v_es_807_);
v_v_817_ = lean_array_fget_borrowed(v_xs_816_, v_j_810_);
v___x_818_ = lean_box(0);
v_xs_x27_819_ = lean_array_fset_exclusive_no_dec(v_xs_816_, v_j_810_, v___x_818_);
switch(lean_obj_tag(v_v_817_))
{
case 0:
{
lean_object* v_key_826_; lean_object* v_val_827_; lean_object* v___x_829_; uint8_t v_isShared_830_; uint8_t v_isSharedCheck_837_; 
v_key_826_ = lean_ctor_get(v_v_817_, 0);
v_val_827_ = lean_ctor_get(v_v_817_, 1);
v_isSharedCheck_837_ = !lean_is_exclusive(v_v_817_);
if (v_isSharedCheck_837_ == 0)
{
v___x_829_ = v_v_817_;
v_isShared_830_ = v_isSharedCheck_837_;
goto v_resetjp_828_;
}
else
{
lean_inc(v_val_827_);
lean_inc(v_key_826_);
lean_dec(v_v_817_);
v___x_829_ = lean_box(0);
v_isShared_830_ = v_isSharedCheck_837_;
goto v_resetjp_828_;
}
v_resetjp_828_:
{
uint8_t v___x_831_; 
v___x_831_ = lean_expr_eqv(v_x_805_, v_key_826_);
if (v___x_831_ == 0)
{
lean_object* v___x_832_; lean_object* v___x_833_; 
lean_del_object(v___x_829_);
v___x_832_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_826_, v_val_827_, v_x_805_, v_x_806_);
v___x_833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_833_, 0, v___x_832_);
v___y_821_ = v___x_833_;
goto v___jp_820_;
}
else
{
lean_object* v___x_835_; 
lean_dec(v_val_827_);
lean_dec(v_key_826_);
if (v_isShared_830_ == 0)
{
lean_ctor_set(v___x_829_, 1, v_x_806_);
lean_ctor_set(v___x_829_, 0, v_x_805_);
v___x_835_ = v___x_829_;
goto v_reusejp_834_;
}
else
{
lean_object* v_reuseFailAlloc_836_; 
v_reuseFailAlloc_836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_836_, 0, v_x_805_);
lean_ctor_set(v_reuseFailAlloc_836_, 1, v_x_806_);
v___x_835_ = v_reuseFailAlloc_836_;
goto v_reusejp_834_;
}
v_reusejp_834_:
{
v___y_821_ = v___x_835_;
goto v___jp_820_;
}
}
}
}
case 1:
{
lean_object* v_node_838_; lean_object* v___x_840_; uint8_t v_isShared_841_; uint8_t v_isSharedCheck_850_; 
v_node_838_ = lean_ctor_get(v_v_817_, 0);
v_isSharedCheck_850_ = !lean_is_exclusive(v_v_817_);
if (v_isSharedCheck_850_ == 0)
{
v___x_840_ = v_v_817_;
v_isShared_841_ = v_isSharedCheck_850_;
goto v_resetjp_839_;
}
else
{
lean_inc(v_node_838_);
lean_dec(v_v_817_);
v___x_840_ = lean_box(0);
v_isShared_841_ = v_isSharedCheck_850_;
goto v_resetjp_839_;
}
v_resetjp_839_:
{
size_t v___x_842_; size_t v___x_843_; size_t v___x_844_; size_t v___x_845_; lean_object* v___x_846_; lean_object* v___x_848_; 
v___x_842_ = ((size_t)5ULL);
v___x_843_ = lean_usize_shift_right(v_x_803_, v___x_842_);
v___x_844_ = ((size_t)1ULL);
v___x_845_ = lean_usize_add(v_x_804_, v___x_844_);
v___x_846_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(v_node_838_, v___x_843_, v___x_845_, v_x_805_, v_x_806_);
if (v_isShared_841_ == 0)
{
lean_ctor_set(v___x_840_, 0, v___x_846_);
v___x_848_ = v___x_840_;
goto v_reusejp_847_;
}
else
{
lean_object* v_reuseFailAlloc_849_; 
v_reuseFailAlloc_849_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_849_, 0, v___x_846_);
v___x_848_ = v_reuseFailAlloc_849_;
goto v_reusejp_847_;
}
v_reusejp_847_:
{
v___y_821_ = v___x_848_;
goto v___jp_820_;
}
}
}
case 2:
{
lean_object* v___x_851_; 
v___x_851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_851_, 0, v_x_805_);
lean_ctor_set(v___x_851_, 1, v_x_806_);
v___y_821_ = v___x_851_;
goto v___jp_820_;
}
default: LEAN_UNREACHABLE();
}
v___jp_820_:
{
lean_object* v___x_822_; lean_object* v___x_824_; 
v___x_822_ = lean_array_fset(v_xs_x27_819_, v_j_810_, v___y_821_);
lean_dec(v_j_810_);
if (v_isShared_815_ == 0)
{
lean_ctor_set(v___x_814_, 0, v___x_822_);
v___x_824_ = v___x_814_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v___x_822_);
v___x_824_ = v_reuseFailAlloc_825_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
return v___x_824_;
}
}
}
}
}
else
{
lean_object* v_ks_854_; lean_object* v_vs_855_; lean_object* v___x_857_; uint8_t v_isShared_858_; uint8_t v_isSharedCheck_873_; 
v_ks_854_ = lean_ctor_get(v_x_802_, 0);
v_vs_855_ = lean_ctor_get(v_x_802_, 1);
v_isSharedCheck_873_ = !lean_is_exclusive(v_x_802_);
if (v_isSharedCheck_873_ == 0)
{
v___x_857_ = v_x_802_;
v_isShared_858_ = v_isSharedCheck_873_;
goto v_resetjp_856_;
}
else
{
lean_inc(v_vs_855_);
lean_inc(v_ks_854_);
lean_dec(v_x_802_);
v___x_857_ = lean_box(0);
v_isShared_858_ = v_isSharedCheck_873_;
goto v_resetjp_856_;
}
v_resetjp_856_:
{
lean_object* v___x_860_; 
if (v_isShared_858_ == 0)
{
v___x_860_ = v___x_857_;
goto v_reusejp_859_;
}
else
{
lean_object* v_reuseFailAlloc_872_; 
v_reuseFailAlloc_872_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_872_, 0, v_ks_854_);
lean_ctor_set(v_reuseFailAlloc_872_, 1, v_vs_855_);
v___x_860_ = v_reuseFailAlloc_872_;
goto v_reusejp_859_;
}
v_reusejp_859_:
{
lean_object* v_newNode_861_; size_t v___x_862_; uint8_t v___x_863_; 
v_newNode_861_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1___redArg(v___x_860_, v_x_805_, v_x_806_);
v___x_862_ = ((size_t)7ULL);
v___x_863_ = lean_usize_dec_le(v___x_862_, v_x_804_);
if (v___x_863_ == 0)
{
lean_object* v___x_864_; lean_object* v___x_865_; uint8_t v___x_866_; 
v___x_864_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_861_);
v___x_865_ = lean_unsigned_to_nat(4u);
v___x_866_ = lean_nat_dec_lt(v___x_864_, v___x_865_);
lean_dec(v___x_864_);
if (v___x_866_ == 0)
{
lean_object* v_ks_867_; lean_object* v_vs_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; 
v_ks_867_ = lean_ctor_get(v_newNode_861_, 0);
lean_inc_ref(v_ks_867_);
v_vs_868_ = lean_ctor_get(v_newNode_861_, 1);
lean_inc_ref(v_vs_868_);
lean_dec_ref(v_newNode_861_);
v___x_869_ = lean_unsigned_to_nat(0u);
v___x_870_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___closed__0);
v___x_871_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg(v_x_804_, v_ks_867_, v_vs_868_, v___x_869_, v___x_870_);
lean_dec_ref(v_vs_868_);
lean_dec_ref(v_ks_867_);
return v___x_871_;
}
else
{
return v_newNode_861_;
}
}
else
{
return v_newNode_861_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg(size_t v_depth_874_, lean_object* v_keys_875_, lean_object* v_vals_876_, lean_object* v_i_877_, lean_object* v_entries_878_){
_start:
{
lean_object* v___x_879_; uint8_t v___x_880_; 
v___x_879_ = lean_array_get_size(v_keys_875_);
v___x_880_ = lean_nat_dec_lt(v_i_877_, v___x_879_);
if (v___x_880_ == 0)
{
lean_dec(v_i_877_);
return v_entries_878_;
}
else
{
lean_object* v_k_881_; lean_object* v_v_882_; uint64_t v___x_883_; size_t v_h_884_; size_t v___x_885_; lean_object* v___x_886_; size_t v___x_887_; size_t v___x_888_; size_t v___x_889_; size_t v_h_890_; lean_object* v___x_891_; lean_object* v___x_892_; 
v_k_881_ = lean_array_fget_borrowed(v_keys_875_, v_i_877_);
v_v_882_ = lean_array_fget_borrowed(v_vals_876_, v_i_877_);
v___x_883_ = l_Lean_Expr_hash(v_k_881_);
v_h_884_ = lean_uint64_to_usize(v___x_883_);
v___x_885_ = ((size_t)5ULL);
v___x_886_ = lean_unsigned_to_nat(1u);
v___x_887_ = ((size_t)1ULL);
v___x_888_ = lean_usize_sub(v_depth_874_, v___x_887_);
v___x_889_ = lean_usize_mul(v___x_885_, v___x_888_);
v_h_890_ = lean_usize_shift_right(v_h_884_, v___x_889_);
v___x_891_ = lean_nat_add(v_i_877_, v___x_886_);
lean_dec(v_i_877_);
lean_inc(v_v_882_);
lean_inc(v_k_881_);
v___x_892_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(v_entries_878_, v_h_890_, v_depth_874_, v_k_881_, v_v_882_);
v_i_877_ = v___x_891_;
v_entries_878_ = v___x_892_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_894_, lean_object* v_keys_895_, lean_object* v_vals_896_, lean_object* v_i_897_, lean_object* v_entries_898_){
_start:
{
size_t v_depth_boxed_899_; lean_object* v_res_900_; 
v_depth_boxed_899_ = lean_unbox_usize(v_depth_894_);
lean_dec(v_depth_894_);
v_res_900_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg(v_depth_boxed_899_, v_keys_895_, v_vals_896_, v_i_897_, v_entries_898_);
lean_dec_ref(v_vals_896_);
lean_dec_ref(v_keys_895_);
return v_res_900_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___boxed(lean_object* v_x_901_, lean_object* v_x_902_, lean_object* v_x_903_, lean_object* v_x_904_, lean_object* v_x_905_){
_start:
{
size_t v_x_29388__boxed_906_; size_t v_x_29389__boxed_907_; lean_object* v_res_908_; 
v_x_29388__boxed_906_ = lean_unbox_usize(v_x_902_);
lean_dec(v_x_902_);
v_x_29389__boxed_907_ = lean_unbox_usize(v_x_903_);
lean_dec(v_x_903_);
v_res_908_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(v_x_901_, v_x_29388__boxed_906_, v_x_29389__boxed_907_, v_x_904_, v_x_905_);
return v_res_908_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0___redArg(lean_object* v_x_909_, lean_object* v_x_910_, lean_object* v_x_911_){
_start:
{
uint64_t v___x_912_; size_t v___x_913_; size_t v___x_914_; lean_object* v___x_915_; 
v___x_912_ = l_Lean_Expr_hash(v_x_910_);
v___x_913_ = lean_uint64_to_usize(v___x_912_);
v___x_914_ = ((size_t)1ULL);
v___x_915_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(v_x_909_, v___x_913_, v___x_914_, v_x_910_, v_x_911_);
return v___x_915_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__6(lean_object* v_as_916_, size_t v_i_917_, size_t v_stop_918_, lean_object* v_b_919_){
_start:
{
uint8_t v___x_920_; 
v___x_920_ = lean_usize_dec_eq(v_i_917_, v_stop_918_);
if (v___x_920_ == 0)
{
lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; size_t v___x_924_; size_t v___x_925_; 
v___x_921_ = lean_array_uget_borrowed(v_as_916_, v_i_917_);
v___x_922_ = lean_box(0);
lean_inc(v___x_921_);
v___x_923_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0___redArg(v_b_919_, v___x_921_, v___x_922_);
v___x_924_ = ((size_t)1ULL);
v___x_925_ = lean_usize_add(v_i_917_, v___x_924_);
v_i_917_ = v___x_925_;
v_b_919_ = v___x_923_;
goto _start;
}
else
{
return v_b_919_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__6___boxed(lean_object* v_as_927_, lean_object* v_i_928_, lean_object* v_stop_929_, lean_object* v_b_930_){
_start:
{
size_t v_i_boxed_931_; size_t v_stop_boxed_932_; lean_object* v_res_933_; 
v_i_boxed_931_ = lean_unbox_usize(v_i_928_);
lean_dec(v_i_928_);
v_stop_boxed_932_ = lean_unbox_usize(v_stop_929_);
lean_dec(v_stop_929_);
v_res_933_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__6(v_as_927_, v_i_boxed_931_, v_stop_boxed_932_, v_b_930_);
lean_dec_ref(v_as_927_);
return v_res_933_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1_spec__2(lean_object* v_a_934_, lean_object* v_as_935_, size_t v_i_936_, size_t v_stop_937_){
_start:
{
uint8_t v___x_938_; 
v___x_938_ = lean_usize_dec_eq(v_i_936_, v_stop_937_);
if (v___x_938_ == 0)
{
lean_object* v___x_939_; uint8_t v___x_940_; 
v___x_939_ = lean_array_uget_borrowed(v_as_935_, v_i_936_);
v___x_940_ = lean_expr_eqv(v_a_934_, v___x_939_);
if (v___x_940_ == 0)
{
size_t v___x_941_; size_t v___x_942_; 
v___x_941_ = ((size_t)1ULL);
v___x_942_ = lean_usize_add(v_i_936_, v___x_941_);
v_i_936_ = v___x_942_;
goto _start;
}
else
{
return v___x_940_;
}
}
else
{
uint8_t v___x_944_; 
v___x_944_ = 0;
return v___x_944_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1_spec__2___boxed(lean_object* v_a_945_, lean_object* v_as_946_, lean_object* v_i_947_, lean_object* v_stop_948_){
_start:
{
size_t v_i_boxed_949_; size_t v_stop_boxed_950_; uint8_t v_res_951_; lean_object* v_r_952_; 
v_i_boxed_949_ = lean_unbox_usize(v_i_947_);
lean_dec(v_i_947_);
v_stop_boxed_950_ = lean_unbox_usize(v_stop_948_);
lean_dec(v_stop_948_);
v_res_951_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1_spec__2(v_a_945_, v_as_946_, v_i_boxed_949_, v_stop_boxed_950_);
lean_dec_ref(v_as_946_);
lean_dec_ref(v_a_945_);
v_r_952_ = lean_box(v_res_951_);
return v_r_952_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1(lean_object* v_as_953_, lean_object* v_a_954_){
_start:
{
lean_object* v___x_955_; lean_object* v___x_956_; uint8_t v___x_957_; 
v___x_955_ = lean_unsigned_to_nat(0u);
v___x_956_ = lean_array_get_size(v_as_953_);
v___x_957_ = lean_nat_dec_lt(v___x_955_, v___x_956_);
if (v___x_957_ == 0)
{
return v___x_957_;
}
else
{
size_t v___x_958_; size_t v___x_959_; uint8_t v___x_960_; 
v___x_958_ = ((size_t)0ULL);
v___x_959_ = lean_usize_of_nat(v___x_956_);
v___x_960_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1_spec__2(v_a_954_, v_as_953_, v___x_958_, v___x_959_);
return v___x_960_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1___boxed(lean_object* v_as_961_, lean_object* v_a_962_){
_start:
{
uint8_t v_res_963_; lean_object* v_r_964_; 
v_res_963_ = l_Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1(v_as_961_, v_a_962_);
lean_dec_ref(v_a_962_);
lean_dec_ref(v_as_961_);
v_r_964_ = lean_box(v_res_963_);
return v_r_964_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__2(lean_object* v___y_965_, lean_object* v_as_966_, size_t v_i_967_, size_t v_stop_968_){
_start:
{
uint8_t v___x_969_; 
v___x_969_ = lean_usize_dec_eq(v_i_967_, v_stop_968_);
if (v___x_969_ == 0)
{
lean_object* v___x_970_; uint8_t v___x_971_; 
v___x_970_ = lean_array_uget_borrowed(v_as_966_, v_i_967_);
v___x_971_ = l_Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1(v___y_965_, v___x_970_);
if (v___x_971_ == 0)
{
size_t v___x_972_; size_t v___x_973_; 
v___x_972_ = ((size_t)1ULL);
v___x_973_ = lean_usize_add(v_i_967_, v___x_972_);
v_i_967_ = v___x_973_;
goto _start;
}
else
{
return v___x_971_;
}
}
else
{
uint8_t v___x_975_; 
v___x_975_ = 0;
return v___x_975_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__2___boxed(lean_object* v___y_976_, lean_object* v_as_977_, lean_object* v_i_978_, lean_object* v_stop_979_){
_start:
{
size_t v_i_boxed_980_; size_t v_stop_boxed_981_; uint8_t v_res_982_; lean_object* v_r_983_; 
v_i_boxed_980_ = lean_unbox_usize(v_i_978_);
lean_dec(v_i_978_);
v_stop_boxed_981_ = lean_unbox_usize(v_stop_979_);
lean_dec(v_stop_979_);
v_res_982_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__2(v___y_976_, v_as_977_, v_i_boxed_980_, v_stop_boxed_981_);
lean_dec_ref(v_as_977_);
lean_dec_ref(v___y_976_);
v_r_983_ = lean_box(v_res_982_);
return v_r_983_;
}
}
LEAN_EXPORT lean_object* l_List_partition_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__3(lean_object* v___y_984_, lean_object* v_a_985_, lean_object* v_a_986_){
_start:
{
if (!lean_is_scalar(v_a_985_))
{
lean_object* v_head_998_; lean_object* v_tail_999_; lean_object* v___x_1001_; uint8_t v_isShared_1002_; uint8_t v_isSharedCheck_1027_; 
v_head_998_ = lean_ctor_get(v_a_985_, 0);
v_tail_999_ = lean_ctor_get(v_a_985_, 1);
v_isSharedCheck_1027_ = !lean_is_exclusive(v_a_985_);
if (v_isSharedCheck_1027_ == 0)
{
v___x_1001_ = v_a_985_;
v_isShared_1002_ = v_isSharedCheck_1027_;
goto v_resetjp_1000_;
}
else
{
lean_inc(v_tail_999_);
lean_inc(v_head_998_);
lean_dec(v_a_985_);
v___x_1001_ = lean_box(0);
v_isShared_1002_ = v_isSharedCheck_1027_;
goto v_resetjp_1000_;
}
v_resetjp_1000_:
{
lean_object* v_fst_1003_; lean_object* v_snd_1004_; lean_object* v___x_1006_; uint8_t v_isShared_1007_; uint8_t v_isSharedCheck_1026_; 
v_fst_1003_ = lean_ctor_get(v_a_986_, 0);
v_snd_1004_ = lean_ctor_get(v_a_986_, 1);
v_isSharedCheck_1026_ = !lean_is_exclusive(v_a_986_);
if (v_isSharedCheck_1026_ == 0)
{
v___x_1006_ = v_a_986_;
v_isShared_1007_ = v_isSharedCheck_1026_;
goto v_resetjp_1005_;
}
else
{
lean_inc(v_snd_1004_);
lean_inc(v_fst_1003_);
lean_dec(v_a_986_);
v___x_1006_ = lean_box(0);
v_isShared_1007_ = v_isSharedCheck_1026_;
goto v_resetjp_1005_;
}
v_resetjp_1005_:
{
lean_object* v_keys_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; uint8_t v___x_1019_; 
v_keys_1016_ = lean_ctor_get(v_head_998_, 4);
v___x_1017_ = lean_unsigned_to_nat(0u);
v___x_1018_ = lean_array_get_size(v_keys_1016_);
v___x_1019_ = lean_nat_dec_lt(v___x_1017_, v___x_1018_);
if (v___x_1019_ == 0)
{
goto v___jp_1008_;
}
else
{
if (v___x_1019_ == 0)
{
goto v___jp_1008_;
}
else
{
size_t v___x_1020_; size_t v___x_1021_; uint8_t v___x_1022_; 
v___x_1020_ = ((size_t)0ULL);
v___x_1021_ = lean_usize_of_nat(v___x_1018_);
v___x_1022_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__2(v___y_984_, v_keys_1016_, v___x_1020_, v___x_1021_);
if (v___x_1022_ == 0)
{
goto v___jp_1008_;
}
else
{
lean_object* v___x_1023_; lean_object* v___x_1024_; 
lean_del_object(v___x_1006_);
lean_del_object(v___x_1001_);
v___x_1023_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1023_, 0, v_head_998_);
lean_ctor_set(v___x_1023_, 1, v_fst_1003_);
v___x_1024_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
lean_ctor_set(v___x_1024_, 1, v_snd_1004_);
v_a_985_ = v_tail_999_;
v_a_986_ = v___x_1024_;
goto _start;
}
}
}
v___jp_1008_:
{
lean_object* v___x_1010_; 
if (v_isShared_1002_ == 0)
{
lean_ctor_set(v___x_1001_, 1, v_snd_1004_);
v___x_1010_ = v___x_1001_;
goto v_reusejp_1009_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v_head_998_);
lean_ctor_set(v_reuseFailAlloc_1015_, 1, v_snd_1004_);
v___x_1010_ = v_reuseFailAlloc_1015_;
goto v_reusejp_1009_;
}
v_reusejp_1009_:
{
lean_object* v___x_1012_; 
if (v_isShared_1007_ == 0)
{
lean_ctor_set(v___x_1006_, 1, v___x_1010_);
v___x_1012_ = v___x_1006_;
goto v_reusejp_1011_;
}
else
{
lean_object* v_reuseFailAlloc_1014_; 
v_reuseFailAlloc_1014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1014_, 0, v_fst_1003_);
lean_ctor_set(v_reuseFailAlloc_1014_, 1, v___x_1010_);
v___x_1012_ = v_reuseFailAlloc_1014_;
goto v_reusejp_1011_;
}
v_reusejp_1011_:
{
v_a_985_ = v_tail_999_;
v_a_986_ = v___x_1012_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v_fst_987_; lean_object* v_snd_988_; lean_object* v___x_990_; uint8_t v_isShared_991_; uint8_t v_isSharedCheck_997_; 
v_fst_987_ = lean_ctor_get(v_a_986_, 0);
v_snd_988_ = lean_ctor_get(v_a_986_, 1);
v_isSharedCheck_997_ = !lean_is_exclusive(v_a_986_);
if (v_isSharedCheck_997_ == 0)
{
v___x_990_ = v_a_986_;
v_isShared_991_ = v_isSharedCheck_997_;
goto v_resetjp_989_;
}
else
{
lean_inc(v_snd_988_);
lean_inc(v_fst_987_);
lean_dec(v_a_986_);
v___x_990_ = lean_box(0);
v_isShared_991_ = v_isSharedCheck_997_;
goto v_resetjp_989_;
}
v_resetjp_989_:
{
lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_995_; 
v___x_992_ = l_List_reverse___redArg(v_fst_987_);
v___x_993_ = l_List_reverse___redArg(v_snd_988_);
if (v_isShared_991_ == 0)
{
lean_ctor_set(v___x_990_, 1, v___x_993_);
lean_ctor_set(v___x_990_, 0, v___x_992_);
v___x_995_ = v___x_990_;
goto v_reusejp_994_;
}
else
{
lean_object* v_reuseFailAlloc_996_; 
v_reuseFailAlloc_996_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_996_, 0, v___x_992_);
lean_ctor_set(v_reuseFailAlloc_996_, 1, v___x_993_);
v___x_995_ = v_reuseFailAlloc_996_;
goto v_reusejp_994_;
}
v_reusejp_994_:
{
return v___x_995_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_partition_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__3___boxed(lean_object* v___y_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_){
_start:
{
lean_object* v_res_1031_; 
v_res_1031_ = l_List_partition_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__3(v___y_1028_, v_a_1029_, v_a_1030_);
lean_dec_ref(v___y_1028_);
return v_res_1031_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6(lean_object* v_msgData_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_){
_start:
{
lean_object* v___x_1038_; lean_object* v_env_1039_; uint8_t v___x_1040_; lean_object* v_env_1041_; lean_object* v___x_1042_; lean_object* v_toCold_1043_; lean_object* v_mctx_1044_; lean_object* v_lctx_1045_; lean_object* v_options_1046_; lean_object* v___x_1047_; lean_object* v___x_1048_; uint8_t v_tag_1049_; 
v___x_1038_ = lean_st_ref_get(v___y_1036_);
v_env_1039_ = lean_ctor_get(v___x_1038_, 0);
lean_inc_ref(v_env_1039_);
lean_dec(v___x_1038_);
v___x_1040_ = 0;
v_env_1041_ = l_Lean_Environment_setRecordingDeps(v_env_1039_, v___x_1040_);
v___x_1042_ = lean_st_ref_get(v___y_1034_);
v_toCold_1043_ = lean_ctor_get(v___y_1035_, 0);
v_mctx_1044_ = lean_ctor_get(v___x_1042_, 0);
lean_inc_ref(v_mctx_1044_);
lean_dec(v___x_1042_);
v_lctx_1045_ = lean_ctor_get(v___y_1033_, 2);
v_options_1046_ = lean_ctor_get(v_toCold_1043_, 2);
lean_inc_ref(v_options_1046_);
lean_inc_ref(v_lctx_1045_);
v___x_1047_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1047_, 0, v_env_1041_);
lean_ctor_set(v___x_1047_, 1, v_mctx_1044_);
lean_ctor_set(v___x_1047_, 2, v_lctx_1045_);
lean_ctor_set(v___x_1047_, 3, v_options_1046_);
v___x_1048_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1048_, 0, v___x_1047_);
lean_ctor_set(v___x_1048_, 1, v_msgData_1032_);
v_tag_1049_ = 0;
struct lean_results_1 _res = {v___x_1048_, v_tag_1049_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6___boxed(lean_object* v_msgData_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_){
_start:
{
lean_object* v_res_1056_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6(v_msgData_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_);
v_res_1056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1056_, 0, _res.v0);
}
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
lean_dec(v___y_1052_);
lean_dec_ref(v___y_1051_);
return v_res_1056_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(lean_object* v_cls_1060_, lean_object* v_msg_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_){
_start:
{
lean_object* v_ref_1067_; lean_object* v___y_1068_; uint8_t v___y_1069_; lean_object* v___x_1070_; lean_object* v_traceState_1071_; lean_object* v_env_1072_; lean_object* v_nextMacroScope_1073_; lean_object* v_ngen_1074_; lean_object* v_auxDeclNGen_1075_; lean_object* v_cache_1076_; lean_object* v_recordedDeps_1077_; lean_object* v_messages_1078_; lean_object* v_infoState_1079_; lean_object* v_snapshotTasks_1080_; lean_object* v___x_1082_; uint8_t v_isShared_1083_; uint8_t v_isSharedCheck_1108_; 
v_ref_1067_ = lean_ctor_get(v___y_1064_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6(v_msg_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_);
v___y_1068_ = _res.v0;
v___y_1069_ = _res.v1;
}
v___x_1070_ = lean_st_ref_take(v___y_1065_);
v_traceState_1071_ = lean_ctor_get(v___x_1070_, 4);
v_env_1072_ = lean_ctor_get(v___x_1070_, 0);
v_nextMacroScope_1073_ = lean_ctor_get(v___x_1070_, 1);
v_ngen_1074_ = lean_ctor_get(v___x_1070_, 2);
v_auxDeclNGen_1075_ = lean_ctor_get(v___x_1070_, 3);
v_cache_1076_ = lean_ctor_get(v___x_1070_, 5);
v_recordedDeps_1077_ = lean_ctor_get(v___x_1070_, 6);
v_messages_1078_ = lean_ctor_get(v___x_1070_, 7);
v_infoState_1079_ = lean_ctor_get(v___x_1070_, 8);
v_snapshotTasks_1080_ = lean_ctor_get(v___x_1070_, 9);
v_isSharedCheck_1108_ = !lean_is_exclusive(v___x_1070_);
if (v_isSharedCheck_1108_ == 0)
{
v___x_1082_ = v___x_1070_;
v_isShared_1083_ = v_isSharedCheck_1108_;
goto v_resetjp_1081_;
}
else
{
lean_inc(v_snapshotTasks_1080_);
lean_inc(v_infoState_1079_);
lean_inc(v_messages_1078_);
lean_inc(v_recordedDeps_1077_);
lean_inc(v_cache_1076_);
lean_inc(v_traceState_1071_);
lean_inc(v_auxDeclNGen_1075_);
lean_inc(v_ngen_1074_);
lean_inc(v_nextMacroScope_1073_);
lean_inc(v_env_1072_);
lean_dec(v___x_1070_);
v___x_1082_ = lean_box(0);
v_isShared_1083_ = v_isSharedCheck_1108_;
goto v_resetjp_1081_;
}
v_resetjp_1081_:
{
uint64_t v_tid_1084_; lean_object* v_traces_1085_; lean_object* v___x_1087_; uint8_t v_isShared_1088_; uint8_t v_isSharedCheck_1107_; 
v_tid_1084_ = lean_ctor_get_uint64(v_traceState_1071_, sizeof(void*)*1);
v_traces_1085_ = lean_ctor_get(v_traceState_1071_, 0);
v_isSharedCheck_1107_ = !lean_is_exclusive(v_traceState_1071_);
if (v_isSharedCheck_1107_ == 0)
{
v___x_1087_ = v_traceState_1071_;
v_isShared_1088_ = v_isSharedCheck_1107_;
goto v_resetjp_1086_;
}
else
{
lean_inc(v_traces_1085_);
lean_dec(v_traceState_1071_);
v___x_1087_ = lean_box(0);
v_isShared_1088_ = v_isSharedCheck_1107_;
goto v_resetjp_1086_;
}
v_resetjp_1086_:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; double v___x_1091_; uint8_t v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1100_; 
v___x_1089_ = lean_box(0);
v___x_1090_ = lean_box(0);
v___x_1091_ = lean_float_of_bits(0ULL);
v___x_1092_ = 0;
v___x_1093_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__0));
v___x_1094_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1094_, 0, v_cls_1060_);
lean_ctor_set(v___x_1094_, 1, v___x_1090_);
lean_ctor_set(v___x_1094_, 2, v___x_1093_);
lean_ctor_set_float(v___x_1094_, sizeof(void*)*3, v___x_1091_);
lean_ctor_set_float(v___x_1094_, sizeof(void*)*3 + 8, v___x_1091_);
lean_ctor_set_uint8(v___x_1094_, sizeof(void*)*3 + 16, v___x_1092_);
v___x_1095_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__1));
v___x_1096_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1096_, 0, v___x_1094_);
lean_ctor_set(v___x_1096_, 1, v___y_1068_);
lean_ctor_set(v___x_1096_, 2, v___x_1095_);
lean_inc(v_ref_1067_);
v___x_1097_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1097_, 0, v_ref_1067_);
lean_ctor_set(v___x_1097_, 1, v___x_1096_);
v___x_1098_ = l_Lean_PersistentArray_push___redArg(v_traces_1085_, v___x_1097_);
if (v_isShared_1088_ == 0)
{
lean_ctor_set(v___x_1087_, 0, v___x_1098_);
v___x_1100_ = v___x_1087_;
goto v_reusejp_1099_;
}
else
{
lean_object* v_reuseFailAlloc_1106_; 
v_reuseFailAlloc_1106_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1106_, 0, v___x_1098_);
lean_ctor_set_uint64(v_reuseFailAlloc_1106_, sizeof(void*)*1, v_tid_1084_);
v___x_1100_ = v_reuseFailAlloc_1106_;
goto v_reusejp_1099_;
}
v_reusejp_1099_:
{
lean_object* v___x_1102_; 
if (v_isShared_1083_ == 0)
{
lean_ctor_set(v___x_1082_, 4, v___x_1100_);
v___x_1102_ = v___x_1082_;
goto v_reusejp_1101_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v_env_1072_);
lean_ctor_set(v_reuseFailAlloc_1105_, 1, v_nextMacroScope_1073_);
lean_ctor_set(v_reuseFailAlloc_1105_, 2, v_ngen_1074_);
lean_ctor_set(v_reuseFailAlloc_1105_, 3, v_auxDeclNGen_1075_);
lean_ctor_set(v_reuseFailAlloc_1105_, 4, v___x_1100_);
lean_ctor_set(v_reuseFailAlloc_1105_, 5, v_cache_1076_);
lean_ctor_set(v_reuseFailAlloc_1105_, 6, v_recordedDeps_1077_);
lean_ctor_set(v_reuseFailAlloc_1105_, 7, v_messages_1078_);
lean_ctor_set(v_reuseFailAlloc_1105_, 8, v_infoState_1079_);
lean_ctor_set(v_reuseFailAlloc_1105_, 9, v_snapshotTasks_1080_);
v___x_1102_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1101_;
}
v_reusejp_1101_:
{
lean_object* v___x_1103_; uint8_t v_tag_1104_; 
v___x_1103_ = lean_st_ref_put(v___y_1065_, v___x_1102_);
v_tag_1104_ = 0;
struct lean_results_1 _res = {v___x_1089_, v_tag_1104_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___boxed(lean_object* v_cls_1109_, lean_object* v_msg_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_){
_start:
{
lean_object* v_res_1116_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(v_cls_1109_, v_msg_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_);
v_res_1116_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1116_, 0, _res.v0);
}
lean_dec(v___y_1114_);
lean_dec_ref(v___y_1113_);
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
return v_res_1116_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__7(lean_object* v___x_1117_, lean_object* v_as_1118_, size_t v_i_1119_, size_t v_stop_1120_, lean_object* v_b_1121_){
_start:
{
lean_object* v___y_1123_; uint8_t v___x_1127_; 
v___x_1127_ = lean_usize_dec_eq(v_i_1119_, v_stop_1120_);
if (v___x_1127_ == 0)
{
lean_object* v_keys_1128_; lean_object* v___x_1129_; uint8_t v___x_1130_; 
v_keys_1128_ = lean_ctor_get(v___x_1117_, 0);
v___x_1129_ = lean_array_uget_borrowed(v_as_1118_, v_i_1119_);
v___x_1130_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(v_keys_1128_, v___x_1129_);
if (v___x_1130_ == 0)
{
lean_object* v___x_1131_; 
lean_inc(v___x_1129_);
v___x_1131_ = lean_array_push(v_b_1121_, v___x_1129_);
v___y_1123_ = v___x_1131_;
goto v___jp_1122_;
}
else
{
v___y_1123_ = v_b_1121_;
goto v___jp_1122_;
}
}
else
{
return v_b_1121_;
}
v___jp_1122_:
{
size_t v___x_1124_; size_t v___x_1125_; 
v___x_1124_ = ((size_t)1ULL);
v___x_1125_ = lean_usize_add(v_i_1119_, v___x_1124_);
v_i_1119_ = v___x_1125_;
v_b_1121_ = v___y_1123_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__7___boxed(lean_object* v___x_1132_, lean_object* v_as_1133_, lean_object* v_i_1134_, lean_object* v_stop_1135_, lean_object* v_b_1136_){
_start:
{
size_t v_i_boxed_1137_; size_t v_stop_boxed_1138_; lean_object* v_res_1139_; 
v_i_boxed_1137_ = lean_unbox_usize(v_i_1134_);
lean_dec(v_i_1134_);
v_stop_boxed_1138_ = lean_unbox_usize(v_stop_1135_);
lean_dec(v_stop_1135_);
v_res_1139_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__7(v___x_1132_, v_as_1133_, v_i_boxed_1137_, v_stop_boxed_1138_, v_b_1136_);
lean_dec_ref(v_as_1133_);
lean_dec_ref(v___x_1132_);
return v_res_1139_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; 
v___x_1148_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2));
v___x_1149_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__4));
v___x_1150_ = l_Lean_Name_append(v___x_1149_, v___x_1148_);
return v___x_1150_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__7(void){
_start:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; 
v___x_1152_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__6));
v___x_1153_ = l_Lean_stringToMessageData(v___x_1152_);
return v___x_1153_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Relevance_registerKeys(lean_object* v_keys_1156_, lean_object* v_generation_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_, lean_object* v_a_1160_, lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_){
_start:
{
lean_object* v___x_1169_; lean_object* v_toGoalState_1170_; lean_object* v_relevance_1171_; lean_object* v___y_1173_; lean_object* v___y_1174_; lean_object* v___x_1297_; lean_object* v___y_1299_; lean_object* v___x_1309_; lean_object* v___x_1310_; uint8_t v___x_1311_; 
v___x_1169_ = lean_st_ref_get(v_a_1158_);
v_toGoalState_1170_ = lean_ctor_get(v___x_1169_, 0);
lean_inc_ref(v_toGoalState_1170_);
lean_dec(v___x_1169_);
v_relevance_1171_ = lean_ctor_get(v_toGoalState_1170_, 21);
lean_inc_ref(v_relevance_1171_);
lean_dec_ref(v_toGoalState_1170_);
v___x_1297_ = lean_unsigned_to_nat(0u);
v___x_1309_ = lean_array_get_size(v_keys_1156_);
v___x_1310_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
v___x_1311_ = lean_nat_dec_lt(v___x_1297_, v___x_1309_);
if (v___x_1311_ == 0)
{
v___y_1299_ = v___x_1310_;
goto v___jp_1298_;
}
else
{
size_t v___x_1312_; size_t v___x_1313_; lean_object* v___x_1314_; 
v___x_1312_ = ((size_t)0ULL);
v___x_1313_ = lean_usize_of_nat(v___x_1309_);
v___x_1314_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__7(v_relevance_1171_, v_keys_1156_, v___x_1312_, v___x_1313_, v___x_1310_);
v___y_1299_ = v___x_1314_;
goto v___jp_1298_;
}
v___jp_1172_:
{
lean_object* v___x_1175_; lean_object* v_toGoalState_1176_; lean_object* v_relevance_1177_; lean_object* v_mvarId_1178_; lean_object* v___x_1180_; uint8_t v_isShared_1181_; uint8_t v_isSharedCheck_1295_; 
v___x_1175_ = lean_st_ref_take(v_a_1158_);
v_toGoalState_1176_ = lean_ctor_get(v___x_1175_, 0);
lean_inc_ref(v_toGoalState_1176_);
v_relevance_1177_ = lean_ctor_get(v_toGoalState_1176_, 21);
lean_inc_ref(v_relevance_1177_);
v_mvarId_1178_ = lean_ctor_get(v___x_1175_, 1);
v_isSharedCheck_1295_ = !lean_is_exclusive(v___x_1175_);
if (v_isSharedCheck_1295_ == 0)
{
lean_object* v_unused_1296_; 
v_unused_1296_ = lean_ctor_get(v___x_1175_, 0);
lean_dec(v_unused_1296_);
v___x_1180_ = v___x_1175_;
v_isShared_1181_ = v_isSharedCheck_1295_;
goto v_resetjp_1179_;
}
else
{
lean_inc(v_mvarId_1178_);
lean_dec(v___x_1175_);
v___x_1180_ = lean_box(0);
v_isShared_1181_ = v_isSharedCheck_1295_;
goto v_resetjp_1179_;
}
v_resetjp_1179_:
{
lean_object* v_nextDeclIdx_1182_; lean_object* v_enodeMap_1183_; lean_object* v_exprs_1184_; lean_object* v_parents_1185_; lean_object* v_congrTable_1186_; lean_object* v_appMap_1187_; lean_object* v_indicesFound_1188_; lean_object* v_toProcess_1189_; lean_object* v_internalizing_1190_; uint8_t v_inconsistent_1191_; lean_object* v_nextIdx_1192_; lean_object* v_newRawFacts_1193_; lean_object* v_facts_1194_; lean_object* v_extThms_1195_; lean_object* v_numExtInstances_1196_; lean_object* v_ematch_1197_; lean_object* v_inj_1198_; lean_object* v_split_1199_; lean_object* v_clean_1200_; lean_object* v_sstates_1201_; lean_object* v_goalStack_1202_; uint64_t v_introBase_1203_; lean_object* v_numIntros_1204_; lean_object* v___x_1206_; uint8_t v_isShared_1207_; uint8_t v_isSharedCheck_1293_; 
v_nextDeclIdx_1182_ = lean_ctor_get(v_toGoalState_1176_, 0);
v_enodeMap_1183_ = lean_ctor_get(v_toGoalState_1176_, 1);
v_exprs_1184_ = lean_ctor_get(v_toGoalState_1176_, 2);
v_parents_1185_ = lean_ctor_get(v_toGoalState_1176_, 3);
v_congrTable_1186_ = lean_ctor_get(v_toGoalState_1176_, 4);
v_appMap_1187_ = lean_ctor_get(v_toGoalState_1176_, 5);
v_indicesFound_1188_ = lean_ctor_get(v_toGoalState_1176_, 6);
v_toProcess_1189_ = lean_ctor_get(v_toGoalState_1176_, 7);
v_internalizing_1190_ = lean_ctor_get(v_toGoalState_1176_, 8);
v_inconsistent_1191_ = lean_ctor_get_uint8(v_toGoalState_1176_, sizeof(void*)*22 + 8);
v_nextIdx_1192_ = lean_ctor_get(v_toGoalState_1176_, 9);
v_newRawFacts_1193_ = lean_ctor_get(v_toGoalState_1176_, 10);
v_facts_1194_ = lean_ctor_get(v_toGoalState_1176_, 11);
v_extThms_1195_ = lean_ctor_get(v_toGoalState_1176_, 12);
v_numExtInstances_1196_ = lean_ctor_get(v_toGoalState_1176_, 13);
v_ematch_1197_ = lean_ctor_get(v_toGoalState_1176_, 14);
v_inj_1198_ = lean_ctor_get(v_toGoalState_1176_, 15);
v_split_1199_ = lean_ctor_get(v_toGoalState_1176_, 16);
v_clean_1200_ = lean_ctor_get(v_toGoalState_1176_, 17);
v_sstates_1201_ = lean_ctor_get(v_toGoalState_1176_, 18);
v_goalStack_1202_ = lean_ctor_get(v_toGoalState_1176_, 19);
v_introBase_1203_ = lean_ctor_get_uint64(v_toGoalState_1176_, sizeof(void*)*22);
v_numIntros_1204_ = lean_ctor_get(v_toGoalState_1176_, 20);
v_isSharedCheck_1293_ = !lean_is_exclusive(v_toGoalState_1176_);
if (v_isSharedCheck_1293_ == 0)
{
lean_object* v_unused_1294_; 
v_unused_1294_ = lean_ctor_get(v_toGoalState_1176_, 21);
lean_dec(v_unused_1294_);
v___x_1206_ = v_toGoalState_1176_;
v_isShared_1207_ = v_isSharedCheck_1293_;
goto v_resetjp_1205_;
}
else
{
lean_inc(v_numIntros_1204_);
lean_inc(v_goalStack_1202_);
lean_inc(v_sstates_1201_);
lean_inc(v_clean_1200_);
lean_inc(v_split_1199_);
lean_inc(v_inj_1198_);
lean_inc(v_ematch_1197_);
lean_inc(v_numExtInstances_1196_);
lean_inc(v_extThms_1195_);
lean_inc(v_facts_1194_);
lean_inc(v_newRawFacts_1193_);
lean_inc(v_nextIdx_1192_);
lean_inc(v_internalizing_1190_);
lean_inc(v_toProcess_1189_);
lean_inc(v_indicesFound_1188_);
lean_inc(v_appMap_1187_);
lean_inc(v_congrTable_1186_);
lean_inc(v_parents_1185_);
lean_inc(v_exprs_1184_);
lean_inc(v_enodeMap_1183_);
lean_inc(v_nextDeclIdx_1182_);
lean_dec(v_toGoalState_1176_);
v___x_1206_ = lean_box(0);
v_isShared_1207_ = v_isSharedCheck_1293_;
goto v_resetjp_1205_;
}
v_resetjp_1205_:
{
lean_object* v_skipped_1208_; lean_object* v___x_1210_; uint8_t v_isShared_1211_; uint8_t v_isSharedCheck_1291_; 
v_skipped_1208_ = lean_ctor_get(v_relevance_1177_, 1);
v_isSharedCheck_1291_ = !lean_is_exclusive(v_relevance_1177_);
if (v_isSharedCheck_1291_ == 0)
{
lean_object* v_unused_1292_; 
v_unused_1292_ = lean_ctor_get(v_relevance_1177_, 0);
lean_dec(v_unused_1292_);
v___x_1210_ = v_relevance_1177_;
v_isShared_1211_ = v_isSharedCheck_1291_;
goto v_resetjp_1209_;
}
else
{
lean_inc(v_skipped_1208_);
lean_dec(v_relevance_1177_);
v___x_1210_ = lean_box(0);
v_isShared_1211_ = v_isSharedCheck_1291_;
goto v_resetjp_1209_;
}
v_resetjp_1209_:
{
lean_object* v___x_1213_; 
if (v_isShared_1211_ == 0)
{
lean_ctor_set(v___x_1210_, 0, v___y_1174_);
v___x_1213_ = v___x_1210_;
goto v_reusejp_1212_;
}
else
{
lean_object* v_reuseFailAlloc_1290_; 
v_reuseFailAlloc_1290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1290_, 0, v___y_1174_);
lean_ctor_set(v_reuseFailAlloc_1290_, 1, v_skipped_1208_);
v___x_1213_ = v_reuseFailAlloc_1290_;
goto v_reusejp_1212_;
}
v_reusejp_1212_:
{
lean_object* v___x_1215_; 
if (v_isShared_1207_ == 0)
{
lean_ctor_set(v___x_1206_, 21, v___x_1213_);
v___x_1215_ = v___x_1206_;
goto v_reusejp_1214_;
}
else
{
lean_object* v_reuseFailAlloc_1289_; 
v_reuseFailAlloc_1289_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_1289_, 0, v_nextDeclIdx_1182_);
lean_ctor_set(v_reuseFailAlloc_1289_, 1, v_enodeMap_1183_);
lean_ctor_set(v_reuseFailAlloc_1289_, 2, v_exprs_1184_);
lean_ctor_set(v_reuseFailAlloc_1289_, 3, v_parents_1185_);
lean_ctor_set(v_reuseFailAlloc_1289_, 4, v_congrTable_1186_);
lean_ctor_set(v_reuseFailAlloc_1289_, 5, v_appMap_1187_);
lean_ctor_set(v_reuseFailAlloc_1289_, 6, v_indicesFound_1188_);
lean_ctor_set(v_reuseFailAlloc_1289_, 7, v_toProcess_1189_);
lean_ctor_set(v_reuseFailAlloc_1289_, 8, v_internalizing_1190_);
lean_ctor_set(v_reuseFailAlloc_1289_, 9, v_nextIdx_1192_);
lean_ctor_set(v_reuseFailAlloc_1289_, 10, v_newRawFacts_1193_);
lean_ctor_set(v_reuseFailAlloc_1289_, 11, v_facts_1194_);
lean_ctor_set(v_reuseFailAlloc_1289_, 12, v_extThms_1195_);
lean_ctor_set(v_reuseFailAlloc_1289_, 13, v_numExtInstances_1196_);
lean_ctor_set(v_reuseFailAlloc_1289_, 14, v_ematch_1197_);
lean_ctor_set(v_reuseFailAlloc_1289_, 15, v_inj_1198_);
lean_ctor_set(v_reuseFailAlloc_1289_, 16, v_split_1199_);
lean_ctor_set(v_reuseFailAlloc_1289_, 17, v_clean_1200_);
lean_ctor_set(v_reuseFailAlloc_1289_, 18, v_sstates_1201_);
lean_ctor_set(v_reuseFailAlloc_1289_, 19, v_goalStack_1202_);
lean_ctor_set(v_reuseFailAlloc_1289_, 20, v_numIntros_1204_);
lean_ctor_set(v_reuseFailAlloc_1289_, 21, v___x_1213_);
lean_ctor_set_uint8(v_reuseFailAlloc_1289_, sizeof(void*)*22 + 8, v_inconsistent_1191_);
lean_ctor_set_uint64(v_reuseFailAlloc_1289_, sizeof(void*)*22, v_introBase_1203_);
v___x_1215_ = v_reuseFailAlloc_1289_;
goto v_reusejp_1214_;
}
v_reusejp_1214_:
{
lean_object* v___x_1217_; 
if (v_isShared_1181_ == 0)
{
lean_ctor_set(v___x_1180_, 0, v___x_1215_);
v___x_1217_ = v___x_1180_;
goto v_reusejp_1216_;
}
else
{
lean_object* v_reuseFailAlloc_1288_; 
v_reuseFailAlloc_1288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1288_, 0, v___x_1215_);
lean_ctor_set(v_reuseFailAlloc_1288_, 1, v_mvarId_1178_);
v___x_1217_ = v_reuseFailAlloc_1288_;
goto v_reusejp_1216_;
}
v_reusejp_1216_:
{
lean_object* v___x_1218_; lean_object* v_skipped_1219_; uint8_t v___x_1220_; 
v___x_1218_ = lean_st_ref_put(v_a_1158_, v___x_1217_);
v_skipped_1219_ = lean_ctor_get(v_relevance_1171_, 1);
lean_inc(v_skipped_1219_);
lean_dec_ref(v_relevance_1171_);
v___x_1220_ = l_List_isEmpty___redArg(v_skipped_1219_);
if (v___x_1220_ == 0)
{
lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v_fst_1223_; lean_object* v_snd_1224_; uint8_t v___x_1225_; 
v___x_1221_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_registerKeys___closed__0));
v___x_1222_ = l_List_partition_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__3(v___y_1173_, v_skipped_1219_, v___x_1221_);
lean_dec_ref(v___y_1173_);
v_fst_1223_ = lean_ctor_get(v___x_1222_, 0);
lean_inc(v_fst_1223_);
v_snd_1224_ = lean_ctor_get(v___x_1222_, 1);
lean_inc(v_snd_1224_);
lean_dec_ref(v___x_1222_);
v___x_1225_ = l_List_isEmpty___redArg(v_fst_1223_);
if (v___x_1225_ == 0)
{
lean_object* v___x_1226_; lean_object* v_toGoalState_1227_; lean_object* v_relevance_1228_; lean_object* v_mvarId_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1282_; 
v___x_1226_ = lean_st_ref_take(v_a_1158_);
v_toGoalState_1227_ = lean_ctor_get(v___x_1226_, 0);
lean_inc_ref(v_toGoalState_1227_);
v_relevance_1228_ = lean_ctor_get(v_toGoalState_1227_, 21);
lean_inc_ref(v_relevance_1228_);
v_mvarId_1229_ = lean_ctor_get(v___x_1226_, 1);
v_isSharedCheck_1282_ = !lean_is_exclusive(v___x_1226_);
if (v_isSharedCheck_1282_ == 0)
{
lean_object* v_unused_1283_; 
v_unused_1283_ = lean_ctor_get(v___x_1226_, 0);
lean_dec(v_unused_1283_);
v___x_1231_ = v___x_1226_;
v_isShared_1232_ = v_isSharedCheck_1282_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_mvarId_1229_);
lean_dec(v___x_1226_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1282_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v_nextDeclIdx_1233_; lean_object* v_enodeMap_1234_; lean_object* v_exprs_1235_; lean_object* v_parents_1236_; lean_object* v_congrTable_1237_; lean_object* v_appMap_1238_; lean_object* v_indicesFound_1239_; lean_object* v_toProcess_1240_; lean_object* v_internalizing_1241_; uint8_t v_inconsistent_1242_; lean_object* v_nextIdx_1243_; lean_object* v_newRawFacts_1244_; lean_object* v_facts_1245_; lean_object* v_extThms_1246_; lean_object* v_numExtInstances_1247_; lean_object* v_ematch_1248_; lean_object* v_inj_1249_; lean_object* v_split_1250_; lean_object* v_clean_1251_; lean_object* v_sstates_1252_; lean_object* v_goalStack_1253_; uint64_t v_introBase_1254_; lean_object* v_numIntros_1255_; lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1280_; 
v_nextDeclIdx_1233_ = lean_ctor_get(v_toGoalState_1227_, 0);
v_enodeMap_1234_ = lean_ctor_get(v_toGoalState_1227_, 1);
v_exprs_1235_ = lean_ctor_get(v_toGoalState_1227_, 2);
v_parents_1236_ = lean_ctor_get(v_toGoalState_1227_, 3);
v_congrTable_1237_ = lean_ctor_get(v_toGoalState_1227_, 4);
v_appMap_1238_ = lean_ctor_get(v_toGoalState_1227_, 5);
v_indicesFound_1239_ = lean_ctor_get(v_toGoalState_1227_, 6);
v_toProcess_1240_ = lean_ctor_get(v_toGoalState_1227_, 7);
v_internalizing_1241_ = lean_ctor_get(v_toGoalState_1227_, 8);
v_inconsistent_1242_ = lean_ctor_get_uint8(v_toGoalState_1227_, sizeof(void*)*22 + 8);
v_nextIdx_1243_ = lean_ctor_get(v_toGoalState_1227_, 9);
v_newRawFacts_1244_ = lean_ctor_get(v_toGoalState_1227_, 10);
v_facts_1245_ = lean_ctor_get(v_toGoalState_1227_, 11);
v_extThms_1246_ = lean_ctor_get(v_toGoalState_1227_, 12);
v_numExtInstances_1247_ = lean_ctor_get(v_toGoalState_1227_, 13);
v_ematch_1248_ = lean_ctor_get(v_toGoalState_1227_, 14);
v_inj_1249_ = lean_ctor_get(v_toGoalState_1227_, 15);
v_split_1250_ = lean_ctor_get(v_toGoalState_1227_, 16);
v_clean_1251_ = lean_ctor_get(v_toGoalState_1227_, 17);
v_sstates_1252_ = lean_ctor_get(v_toGoalState_1227_, 18);
v_goalStack_1253_ = lean_ctor_get(v_toGoalState_1227_, 19);
v_introBase_1254_ = lean_ctor_get_uint64(v_toGoalState_1227_, sizeof(void*)*22);
v_numIntros_1255_ = lean_ctor_get(v_toGoalState_1227_, 20);
v_isSharedCheck_1280_ = !lean_is_exclusive(v_toGoalState_1227_);
if (v_isSharedCheck_1280_ == 0)
{
lean_object* v_unused_1281_; 
v_unused_1281_ = lean_ctor_get(v_toGoalState_1227_, 21);
lean_dec(v_unused_1281_);
v___x_1257_ = v_toGoalState_1227_;
v_isShared_1258_ = v_isSharedCheck_1280_;
goto v_resetjp_1256_;
}
else
{
lean_inc(v_numIntros_1255_);
lean_inc(v_goalStack_1253_);
lean_inc(v_sstates_1252_);
lean_inc(v_clean_1251_);
lean_inc(v_split_1250_);
lean_inc(v_inj_1249_);
lean_inc(v_ematch_1248_);
lean_inc(v_numExtInstances_1247_);
lean_inc(v_extThms_1246_);
lean_inc(v_facts_1245_);
lean_inc(v_newRawFacts_1244_);
lean_inc(v_nextIdx_1243_);
lean_inc(v_internalizing_1241_);
lean_inc(v_toProcess_1240_);
lean_inc(v_indicesFound_1239_);
lean_inc(v_appMap_1238_);
lean_inc(v_congrTable_1237_);
lean_inc(v_parents_1236_);
lean_inc(v_exprs_1235_);
lean_inc(v_enodeMap_1234_);
lean_inc(v_nextDeclIdx_1233_);
lean_dec(v_toGoalState_1227_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1280_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
lean_object* v_keys_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1278_; 
v_keys_1259_ = lean_ctor_get(v_relevance_1228_, 0);
v_isSharedCheck_1278_ = !lean_is_exclusive(v_relevance_1228_);
if (v_isSharedCheck_1278_ == 0)
{
lean_object* v_unused_1279_; 
v_unused_1279_ = lean_ctor_get(v_relevance_1228_, 1);
lean_dec(v_unused_1279_);
v___x_1261_ = v_relevance_1228_;
v_isShared_1262_ = v_isSharedCheck_1278_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_keys_1259_);
lean_dec(v_relevance_1228_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1278_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
lean_object* v___x_1264_; 
if (v_isShared_1262_ == 0)
{
lean_ctor_set(v___x_1261_, 1, v_snd_1224_);
v___x_1264_ = v___x_1261_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1277_; 
v_reuseFailAlloc_1277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1277_, 0, v_keys_1259_);
lean_ctor_set(v_reuseFailAlloc_1277_, 1, v_snd_1224_);
v___x_1264_ = v_reuseFailAlloc_1277_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
lean_object* v___x_1266_; 
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 21, v___x_1264_);
v___x_1266_ = v___x_1257_;
goto v_reusejp_1265_;
}
else
{
lean_object* v_reuseFailAlloc_1276_; 
v_reuseFailAlloc_1276_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_1276_, 0, v_nextDeclIdx_1233_);
lean_ctor_set(v_reuseFailAlloc_1276_, 1, v_enodeMap_1234_);
lean_ctor_set(v_reuseFailAlloc_1276_, 2, v_exprs_1235_);
lean_ctor_set(v_reuseFailAlloc_1276_, 3, v_parents_1236_);
lean_ctor_set(v_reuseFailAlloc_1276_, 4, v_congrTable_1237_);
lean_ctor_set(v_reuseFailAlloc_1276_, 5, v_appMap_1238_);
lean_ctor_set(v_reuseFailAlloc_1276_, 6, v_indicesFound_1239_);
lean_ctor_set(v_reuseFailAlloc_1276_, 7, v_toProcess_1240_);
lean_ctor_set(v_reuseFailAlloc_1276_, 8, v_internalizing_1241_);
lean_ctor_set(v_reuseFailAlloc_1276_, 9, v_nextIdx_1243_);
lean_ctor_set(v_reuseFailAlloc_1276_, 10, v_newRawFacts_1244_);
lean_ctor_set(v_reuseFailAlloc_1276_, 11, v_facts_1245_);
lean_ctor_set(v_reuseFailAlloc_1276_, 12, v_extThms_1246_);
lean_ctor_set(v_reuseFailAlloc_1276_, 13, v_numExtInstances_1247_);
lean_ctor_set(v_reuseFailAlloc_1276_, 14, v_ematch_1248_);
lean_ctor_set(v_reuseFailAlloc_1276_, 15, v_inj_1249_);
lean_ctor_set(v_reuseFailAlloc_1276_, 16, v_split_1250_);
lean_ctor_set(v_reuseFailAlloc_1276_, 17, v_clean_1251_);
lean_ctor_set(v_reuseFailAlloc_1276_, 18, v_sstates_1252_);
lean_ctor_set(v_reuseFailAlloc_1276_, 19, v_goalStack_1253_);
lean_ctor_set(v_reuseFailAlloc_1276_, 20, v_numIntros_1255_);
lean_ctor_set(v_reuseFailAlloc_1276_, 21, v___x_1264_);
lean_ctor_set_uint8(v_reuseFailAlloc_1276_, sizeof(void*)*22 + 8, v_inconsistent_1242_);
lean_ctor_set_uint64(v_reuseFailAlloc_1276_, sizeof(void*)*22, v_introBase_1254_);
v___x_1266_ = v_reuseFailAlloc_1276_;
goto v_reusejp_1265_;
}
v_reusejp_1265_:
{
lean_object* v___x_1268_; 
if (v_isShared_1232_ == 0)
{
lean_ctor_set(v___x_1231_, 0, v___x_1266_);
v___x_1268_ = v___x_1231_;
goto v_reusejp_1267_;
}
else
{
lean_object* v_reuseFailAlloc_1275_; 
v_reuseFailAlloc_1275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1275_, 0, v___x_1266_);
lean_ctor_set(v_reuseFailAlloc_1275_, 1, v_mvarId_1229_);
v___x_1268_ = v_reuseFailAlloc_1275_;
goto v_reusejp_1267_;
}
v_reusejp_1267_:
{
lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___y_1272_; uint8_t v___y_1273_; 
v___x_1269_ = lean_st_ref_put(v_a_1158_, v___x_1268_);
v___x_1270_ = l_List_reverse___redArg(v_fst_1223_);
v___x_1271_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg(v_generation_1157_, v___x_1270_, v___x_1271_, v_a_1158_, v_a_1159_, v_a_1160_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_);
v___y_1272_ = _res.v0;
v___y_1273_ = _res.v1;
}
lean_dec(v___x_1270_);
if (v___y_1273_ == 0)
{
uint8_t v_tag_1274_; 
lean_dec(v___y_1272_);
v_tag_1274_ = 0;
struct lean_results_1 _res = {v___x_1271_, v_tag_1274_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1272_, v___y_1273_};
return _res;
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
lean_object* v___x_1284_; uint8_t v_tag_1285_; 
lean_dec(v_snd_1224_);
lean_dec(v_fst_1223_);
lean_dec(v_generation_1157_);
v___x_1284_ = lean_box(0);
v_tag_1285_ = 0;
struct lean_results_1 _res = {v___x_1284_, v_tag_1285_};
return _res;
}
}
else
{
lean_object* v___x_1286_; uint8_t v_tag_1287_; 
lean_dec(v_skipped_1219_);
lean_dec_ref(v___y_1173_);
lean_dec(v_generation_1157_);
v___x_1286_ = lean_box(0);
v_tag_1287_ = 0;
struct lean_results_1 _res = {v___x_1286_, v_tag_1287_};
return _res;
}
}
}
}
}
}
}
}
v___jp_1298_:
{
lean_object* v___x_1300_; uint8_t v___x_1301_; 
v___x_1300_ = lean_array_get_size(v___y_1299_);
v___x_1301_ = lean_nat_dec_eq(v___x_1300_, v___x_1297_);
if (v___x_1301_ == 0)
{
lean_object* v_keys_1302_; uint8_t v___x_1303_; 
v_keys_1302_ = lean_ctor_get(v_relevance_1171_, 0);
v___x_1303_ = lean_nat_dec_lt(v___x_1297_, v___x_1300_);
if (v___x_1303_ == 0)
{
lean_inc_ref(v_keys_1302_);
v___y_1173_ = v___y_1299_;
v___y_1174_ = v_keys_1302_;
goto v___jp_1172_;
}
else
{
size_t v___x_1304_; size_t v___x_1305_; lean_object* v___x_1306_; 
v___x_1304_ = ((size_t)0ULL);
v___x_1305_ = lean_usize_of_nat(v___x_1300_);
lean_inc_ref(v_keys_1302_);
v___x_1306_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__6(v___y_1299_, v___x_1304_, v___x_1305_, v_keys_1302_);
v___y_1173_ = v___y_1299_;
v___y_1174_ = v___x_1306_;
goto v___jp_1172_;
}
}
else
{
lean_object* v___x_1307_; uint8_t v_tag_1308_; 
lean_dec_ref(v___y_1299_);
lean_dec_ref(v_relevance_1171_);
lean_dec(v_generation_1157_);
v___x_1307_ = lean_box(0);
v_tag_1308_ = 0;
struct lean_results_1 _res = {v___x_1307_, v_tag_1308_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg(lean_object* v_generation_1315_, lean_object* v_as_x27_1316_, lean_object* v_b_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_, lean_object* v___y_1327_){
_start:
{
if (!lean_is_scalar(v_as_x27_1316_))
{
lean_object* v_toCold_1330_; lean_object* v_options_1331_; lean_object* v_head_1332_; lean_object* v_tail_1333_; lean_object* v_inheritedTraceOptions_1334_; uint8_t v_hasTrace_1335_; lean_object* v___x_1336_; lean_object* v___y_1338_; lean_object* v___y_1339_; lean_object* v___y_1340_; lean_object* v___y_1341_; lean_object* v___y_1342_; lean_object* v___y_1343_; lean_object* v___y_1344_; lean_object* v___y_1345_; lean_object* v___y_1346_; lean_object* v___y_1347_; lean_object* v___y_1348_; lean_object* v___y_1349_; lean_object* v___y_1350_; lean_object* v___y_1351_; lean_object* v___y_1362_; lean_object* v___y_1363_; lean_object* v___y_1364_; lean_object* v___y_1365_; lean_object* v___y_1366_; lean_object* v___y_1367_; lean_object* v___y_1368_; lean_object* v___y_1369_; lean_object* v___y_1370_; lean_object* v___y_1371_; 
v_toCold_1330_ = lean_ctor_get(v___y_1326_, 0);
v_options_1331_ = lean_ctor_get(v_toCold_1330_, 2);
v_head_1332_ = lean_ctor_get(v_as_x27_1316_, 0);
v_tail_1333_ = lean_ctor_get(v_as_x27_1316_, 1);
v_inheritedTraceOptions_1334_ = lean_ctor_get(v_toCold_1330_, 11);
v_hasTrace_1335_ = lean_ctor_get_uint8(v_options_1331_, sizeof(void*)*1);
v___x_1336_ = lean_box(0);
if (v_hasTrace_1335_ == 0)
{
v___y_1362_ = v___y_1318_;
v___y_1363_ = v___y_1319_;
v___y_1364_ = v___y_1320_;
v___y_1365_ = v___y_1321_;
v___y_1366_ = v___y_1322_;
v___y_1367_ = v___y_1323_;
v___y_1368_ = v___y_1324_;
v___y_1369_ = v___y_1325_;
v___y_1370_ = v___y_1326_;
v___y_1371_ = v___y_1327_;
goto v___jp_1361_;
}
else
{
lean_object* v___x_1377_; lean_object* v___x_1378_; uint8_t v___x_1379_; 
v___x_1377_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2));
v___x_1378_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5, &l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5);
v___x_1379_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1334_, v_options_1331_, v___x_1378_);
if (v___x_1379_ == 0)
{
v___y_1362_ = v___y_1318_;
v___y_1363_ = v___y_1319_;
v___y_1364_ = v___y_1320_;
v___y_1365_ = v___y_1321_;
v___y_1366_ = v___y_1322_;
v___y_1367_ = v___y_1323_;
v___y_1368_ = v___y_1324_;
v___y_1369_ = v___y_1325_;
v___y_1370_ = v___y_1326_;
v___y_1371_ = v___y_1327_;
goto v___jp_1361_;
}
else
{
lean_object* v_prop_1380_; lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___y_1384_; uint8_t v___y_1385_; 
v_prop_1380_ = lean_ctor_get(v_head_1332_, 1);
v___x_1381_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__7, &l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__7_once, _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__7);
lean_inc_ref(v_prop_1380_);
v___x_1382_ = l_Lean_indentExpr(v_prop_1380_);
v___x_1383_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1383_, 0, v___x_1381_);
lean_ctor_set(v___x_1383_, 1, v___x_1382_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(v___x_1377_, v___x_1383_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_);
v___y_1384_ = _res.v0;
v___y_1385_ = _res.v1;
}
if (v___y_1385_ == 0)
{
lean_dec(v___y_1384_);
v___y_1362_ = v___y_1318_;
v___y_1363_ = v___y_1319_;
v___y_1364_ = v___y_1320_;
v___y_1365_ = v___y_1321_;
v___y_1366_ = v___y_1322_;
v___y_1367_ = v___y_1323_;
v___y_1368_ = v___y_1324_;
v___y_1369_ = v___y_1325_;
v___y_1370_ = v___y_1326_;
v___y_1371_ = v___y_1327_;
goto v___jp_1361_;
}
else
{
lean_dec(v_generation_1315_);
struct lean_results_1 _res = {v___y_1384_, v___y_1385_};
return _res;
}
}
}
v___jp_1337_:
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___y_1354_; uint8_t v___y_1355_; 
v___x_1352_ = lean_box(6);
v___x_1353_ = lean_box(1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addNewRawFact___redArg(v___y_1341_, v___y_1349_, v___y_1351_, v___x_1352_, v___x_1353_, v___y_1345_, v___y_1350_, v___y_1346_, v___y_1343_, v___y_1348_, v___y_1338_);
v___y_1354_ = _res.v0;
v___y_1355_ = _res.v1;
}
if (v___y_1355_ == 0)
{
lean_object* v___x_1356_; lean_object* v___y_1357_; uint8_t v___y_1358_; 
lean_dec(v___y_1354_);
v___x_1356_ = l_Lean_Meta_Grind_Relevance_getRelevantKeys(v___y_1344_);
lean_dec_ref(v___y_1344_);
lean_inc(v_generation_1315_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Relevance_registerKeys(v___x_1356_, v_generation_1315_, v___y_1345_, v___y_1339_, v___y_1350_, v___y_1347_, v___y_1342_, v___y_1340_, v___y_1346_, v___y_1343_, v___y_1348_, v___y_1338_);
v___y_1357_ = _res.v0;
v___y_1358_ = _res.v1;
}
lean_dec_ref(v___x_1356_);
if (v___y_1358_ == 0)
{
lean_dec(v___y_1357_);
v_as_x27_1316_ = v_tail_1333_;
v_b_1317_ = v___x_1336_;
goto _start;
}
else
{
lean_dec(v_generation_1315_);
struct lean_results_1 _res = {v___y_1357_, v___y_1358_};
return _res;
}
}
else
{
lean_dec_ref(v___y_1344_);
lean_dec(v_generation_1315_);
struct lean_results_1 _res = {v___y_1354_, v___y_1355_};
return _res;
}
}
v___jp_1361_:
{
lean_object* v_proof_1372_; lean_object* v_prop_1373_; lean_object* v_generation_1374_; lean_object* v_atoms_1375_; uint8_t v___x_1376_; 
v_proof_1372_ = lean_ctor_get(v_head_1332_, 0);
v_prop_1373_ = lean_ctor_get(v_head_1332_, 1);
v_generation_1374_ = lean_ctor_get(v_head_1332_, 2);
v_atoms_1375_ = lean_ctor_get(v_head_1332_, 3);
v___x_1376_ = lean_nat_dec_le(v_generation_1315_, v_generation_1374_);
if (v___x_1376_ == 0)
{
lean_inc(v_generation_1315_);
lean_inc_ref(v_prop_1373_);
lean_inc_ref(v_atoms_1375_);
lean_inc_ref(v_proof_1372_);
v___y_1338_ = v___y_1371_;
v___y_1339_ = v___y_1363_;
v___y_1340_ = v___y_1367_;
v___y_1341_ = v_proof_1372_;
v___y_1342_ = v___y_1366_;
v___y_1343_ = v___y_1369_;
v___y_1344_ = v_atoms_1375_;
v___y_1345_ = v___y_1362_;
v___y_1346_ = v___y_1368_;
v___y_1347_ = v___y_1365_;
v___y_1348_ = v___y_1370_;
v___y_1349_ = v_prop_1373_;
v___y_1350_ = v___y_1364_;
v___y_1351_ = v_generation_1315_;
goto v___jp_1337_;
}
else
{
lean_inc(v_generation_1374_);
lean_inc_ref(v_prop_1373_);
lean_inc_ref(v_atoms_1375_);
lean_inc_ref(v_proof_1372_);
v___y_1338_ = v___y_1371_;
v___y_1339_ = v___y_1363_;
v___y_1340_ = v___y_1367_;
v___y_1341_ = v_proof_1372_;
v___y_1342_ = v___y_1366_;
v___y_1343_ = v___y_1369_;
v___y_1344_ = v_atoms_1375_;
v___y_1345_ = v___y_1362_;
v___y_1346_ = v___y_1368_;
v___y_1347_ = v___y_1365_;
v___y_1348_ = v___y_1370_;
v___y_1349_ = v_prop_1373_;
v___y_1350_ = v___y_1364_;
v___y_1351_ = v_generation_1374_;
goto v___jp_1337_;
}
}
}
else
{
uint8_t v_tag_1329_; 
lean_dec(v_generation_1315_);
v_tag_1329_ = 0;
struct lean_results_1 _res = {v_b_1317_, v_tag_1329_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___boxed(lean_object* v_generation_1386_, lean_object* v_as_x27_1387_, lean_object* v_b_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_){
_start:
{
lean_object* v_res_1400_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg(v_generation_1386_, v_as_x27_1387_, v_b_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_);
v_res_1400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1400_, 0, _res.v0);
}
lean_dec(v___y_1398_);
lean_dec_ref(v___y_1397_);
lean_dec(v___y_1396_);
lean_dec_ref(v___y_1395_);
lean_dec(v___y_1394_);
lean_dec_ref(v___y_1393_);
lean_dec(v___y_1392_);
lean_dec_ref(v___y_1391_);
lean_dec(v___y_1390_);
lean_dec(v___y_1389_);
lean_dec(v_as_x27_1387_);
return v_res_1400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_registerKeys___boxed(lean_object* v_keys_1401_, lean_object* v_generation_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_, lean_object* v_a_1406_, lean_object* v_a_1407_, lean_object* v_a_1408_, lean_object* v_a_1409_, lean_object* v_a_1410_, lean_object* v_a_1411_, lean_object* v_a_1412_, lean_object* v_a_1413_){
_start:
{
lean_object* v_res_1414_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Relevance_registerKeys(v_keys_1401_, v_generation_1402_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_, v_a_1407_, v_a_1408_, v_a_1409_, v_a_1410_, v_a_1411_, v_a_1412_);
v_res_1414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1414_, 0, _res.v0);
}
lean_dec(v_a_1412_);
lean_dec_ref(v_a_1411_);
lean_dec(v_a_1410_);
lean_dec_ref(v_a_1409_);
lean_dec(v_a_1408_);
lean_dec_ref(v_a_1407_);
lean_dec(v_a_1406_);
lean_dec_ref(v_a_1405_);
lean_dec(v_a_1404_);
lean_dec(v_a_1403_);
lean_dec_ref(v_keys_1401_);
return v_res_1414_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0(lean_object* v_00_u03b2_1415_, lean_object* v_x_1416_, lean_object* v_x_1417_, lean_object* v_x_1418_){
_start:
{
lean_object* v___x_1419_; 
v___x_1419_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0___redArg(v_x_1416_, v_x_1417_, v_x_1418_);
return v___x_1419_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4(lean_object* v_cls_1420_, lean_object* v_msg_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(v_cls_1420_, v_msg_1421_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___boxed(lean_object* v_cls_1435_, lean_object* v_msg_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_){
_start:
{
lean_object* v_res_1448_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4(v_cls_1435_, v_msg_1436_, v___y_1437_, v___y_1438_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_);
v_res_1448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1448_, 0, _res.v0);
}
lean_dec(v___y_1446_);
lean_dec_ref(v___y_1445_);
lean_dec(v___y_1444_);
lean_dec_ref(v___y_1443_);
lean_dec(v___y_1442_);
lean_dec_ref(v___y_1441_);
lean_dec(v___y_1440_);
lean_dec_ref(v___y_1439_);
lean_dec(v___y_1438_);
lean_dec(v___y_1437_);
return v_res_1448_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5(lean_object* v_generation_1449_, lean_object* v_as_1450_, lean_object* v_as_x27_1451_, lean_object* v_b_1452_, lean_object* v_a_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg(v_generation_1449_, v_as_x27_1451_, v_b_1452_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_, v___y_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___boxed(lean_object* v_generation_1467_, lean_object* v_as_1468_, lean_object* v_as_x27_1469_, lean_object* v_b_1470_, lean_object* v_a_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_){
_start:
{
lean_object* v_res_1483_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5(v_generation_1467_, v_as_1468_, v_as_x27_1469_, v_b_1470_, v_a_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_);
v_res_1483_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1483_, 0, _res.v0);
}
lean_dec(v___y_1481_);
lean_dec_ref(v___y_1480_);
lean_dec(v___y_1479_);
lean_dec_ref(v___y_1478_);
lean_dec(v___y_1477_);
lean_dec_ref(v___y_1476_);
lean_dec(v___y_1475_);
lean_dec_ref(v___y_1474_);
lean_dec(v___y_1473_);
lean_dec(v___y_1472_);
lean_dec(v_as_x27_1469_);
lean_dec(v_as_1468_);
return v_res_1483_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0(lean_object* v_00_u03b2_1484_, lean_object* v_x_1485_, size_t v_x_1486_, size_t v_x_1487_, lean_object* v_x_1488_, lean_object* v_x_1489_){
_start:
{
lean_object* v___x_1490_; 
v___x_1490_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(v_x_1485_, v_x_1486_, v_x_1487_, v_x_1488_, v_x_1489_);
return v___x_1490_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1491_, lean_object* v_x_1492_, lean_object* v_x_1493_, lean_object* v_x_1494_, lean_object* v_x_1495_, lean_object* v_x_1496_){
_start:
{
size_t v_x_30300__boxed_1497_; size_t v_x_30301__boxed_1498_; lean_object* v_res_1499_; 
v_x_30300__boxed_1497_ = lean_unbox_usize(v_x_1493_);
lean_dec(v_x_1493_);
v_x_30301__boxed_1498_ = lean_unbox_usize(v_x_1494_);
lean_dec(v_x_1494_);
v_res_1499_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0(v_00_u03b2_1491_, v_x_1492_, v_x_30300__boxed_1497_, v_x_30301__boxed_1498_, v_x_1495_, v_x_1496_);
return v_res_1499_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1500_, lean_object* v_n_1501_, lean_object* v_k_1502_, lean_object* v_v_1503_){
_start:
{
lean_object* v___x_1504_; 
v___x_1504_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1___redArg(v_n_1501_, v_k_1502_, v_v_1503_);
return v___x_1504_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1505_, size_t v_depth_1506_, lean_object* v_keys_1507_, lean_object* v_vals_1508_, lean_object* v_heq_1509_, lean_object* v_i_1510_, lean_object* v_entries_1511_){
_start:
{
lean_object* v___x_1512_; 
v___x_1512_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg(v_depth_1506_, v_keys_1507_, v_vals_1508_, v_i_1510_, v_entries_1511_);
return v___x_1512_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1513_, lean_object* v_depth_1514_, lean_object* v_keys_1515_, lean_object* v_vals_1516_, lean_object* v_heq_1517_, lean_object* v_i_1518_, lean_object* v_entries_1519_){
_start:
{
size_t v_depth_boxed_1520_; lean_object* v_res_1521_; 
v_depth_boxed_1520_ = lean_unbox_usize(v_depth_1514_);
lean_dec(v_depth_1514_);
v_res_1521_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2(v_00_u03b2_1513_, v_depth_boxed_1520_, v_keys_1515_, v_vals_1516_, v_heq_1517_, v_i_1518_, v_entries_1519_);
lean_dec_ref(v_vals_1516_);
lean_dec_ref(v_keys_1515_);
return v_res_1521_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1_spec__10(lean_object* v_00_u03b2_1522_, lean_object* v_x_1523_, lean_object* v_x_1524_, lean_object* v_x_1525_, lean_object* v_x_1526_){
_start:
{
lean_object* v___x_1527_; 
v___x_1527_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1_spec__10___redArg(v_x_1523_, v_x_1524_, v_x_1525_, v_x_1526_);
return v___x_1527_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(lean_object* v_e_1528_, lean_object* v___y_1529_){
_start:
{
uint8_t v___x_1531_; 
v___x_1531_ = l_Lean_Expr_hasMVar(v_e_1528_);
if (v___x_1531_ == 0)
{
uint8_t v_tag_1532_; 
v_tag_1532_ = 0;
struct lean_results_1 _res = {v_e_1528_, v_tag_1532_};
return _res;
}
else
{
lean_object* v___x_1533_; lean_object* v_mctx_1534_; lean_object* v___x_1535_; lean_object* v_fst_1536_; lean_object* v_snd_1537_; lean_object* v___x_1538_; lean_object* v_cache_1539_; lean_object* v_zetaDeltaFVarIds_1540_; lean_object* v_postponed_1541_; lean_object* v_diag_1542_; lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1551_; 
v___x_1533_ = lean_st_ref_get(v___y_1529_);
v_mctx_1534_ = lean_ctor_get(v___x_1533_, 0);
lean_inc_ref(v_mctx_1534_);
lean_dec(v___x_1533_);
v___x_1535_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1528_, v_mctx_1534_);
v_fst_1536_ = lean_ctor_get(v___x_1535_, 0);
lean_inc(v_fst_1536_);
v_snd_1537_ = lean_ctor_get(v___x_1535_, 1);
lean_inc(v_snd_1537_);
lean_dec_ref(v___x_1535_);
v___x_1538_ = lean_st_ref_take(v___y_1529_);
v_cache_1539_ = lean_ctor_get(v___x_1538_, 1);
v_zetaDeltaFVarIds_1540_ = lean_ctor_get(v___x_1538_, 2);
v_postponed_1541_ = lean_ctor_get(v___x_1538_, 3);
v_diag_1542_ = lean_ctor_get(v___x_1538_, 4);
v_isSharedCheck_1551_ = !lean_is_exclusive(v___x_1538_);
if (v_isSharedCheck_1551_ == 0)
{
lean_object* v_unused_1552_; 
v_unused_1552_ = lean_ctor_get(v___x_1538_, 0);
lean_dec(v_unused_1552_);
v___x_1544_ = v___x_1538_;
v_isShared_1545_ = v_isSharedCheck_1551_;
goto v_resetjp_1543_;
}
else
{
lean_inc(v_diag_1542_);
lean_inc(v_postponed_1541_);
lean_inc(v_zetaDeltaFVarIds_1540_);
lean_inc(v_cache_1539_);
lean_dec(v___x_1538_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1551_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
lean_object* v___x_1547_; 
if (v_isShared_1545_ == 0)
{
lean_ctor_set(v___x_1544_, 0, v_snd_1537_);
v___x_1547_ = v___x_1544_;
goto v_reusejp_1546_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v_snd_1537_);
lean_ctor_set(v_reuseFailAlloc_1550_, 1, v_cache_1539_);
lean_ctor_set(v_reuseFailAlloc_1550_, 2, v_zetaDeltaFVarIds_1540_);
lean_ctor_set(v_reuseFailAlloc_1550_, 3, v_postponed_1541_);
lean_ctor_set(v_reuseFailAlloc_1550_, 4, v_diag_1542_);
v___x_1547_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1546_;
}
v_reusejp_1546_:
{
lean_object* v___x_1548_; uint8_t v_tag_1549_; 
v___x_1548_ = lean_st_ref_put(v___y_1529_, v___x_1547_);
v_tag_1549_ = 0;
struct lean_results_1 _res = {v_fst_1536_, v_tag_1549_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg___boxed(lean_object* v_e_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_){
_start:
{
lean_object* v_res_1556_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(v_e_1553_, v___y_1554_);
v_res_1556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1556_, 0, _res.v0);
}
lean_dec(v___y_1554_);
return v_res_1556_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0(lean_object* v_e_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(v_e_1557_, v___y_1565_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___boxed(lean_object* v_e_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_){
_start:
{
lean_object* v_res_1583_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0(v_e_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_);
v_res_1583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1583_, 0, _res.v0);
}
lean_dec(v___y_1581_);
lean_dec_ref(v___y_1580_);
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
lean_dec(v___y_1577_);
lean_dec_ref(v___y_1576_);
lean_dec(v___y_1575_);
lean_dec_ref(v___y_1574_);
lean_dec(v___y_1573_);
lean_dec(v___y_1572_);
return v_res_1583_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_checkIrrelevant_x3f(lean_object* v_prop_1584_, lean_object* v_generation_1585_, lean_object* v_a_1586_, lean_object* v_a_1587_, lean_object* v_a_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_, lean_object* v_a_1591_, lean_object* v_a_1592_, lean_object* v_a_1593_, lean_object* v_a_1594_, lean_object* v_a_1595_){
_start:
{
uint8_t v_filterFacts_1597_; 
v_filterFacts_1597_ = lean_ctor_get_uint8(v_a_1588_, sizeof(void*)*13);
if (v_filterFacts_1597_ == 0)
{
lean_object* v___x_1598_; uint8_t v_tag_1599_; 
lean_dec(v_generation_1585_);
lean_dec_ref(v_prop_1584_);
v___x_1598_ = lean_box(0);
v_tag_1599_ = 0;
struct lean_results_1 _res = {v___x_1598_, v_tag_1599_};
return _res;
}
else
{
lean_object* v___y_1600_; uint8_t v___y_1601_; lean_object* v___y_1602_; uint8_t v___y_1603_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(v_prop_1584_, v_a_1593_);
v___y_1600_ = _res.v0;
v___y_1601_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Relevance_checkFact(v___y_1600_, v_a_1586_, v_a_1587_, v_a_1588_, v_a_1589_, v_a_1590_, v_a_1591_, v_a_1592_, v_a_1593_, v_a_1594_, v_a_1595_);
v___y_1602_ = _res.v0;
v___y_1603_ = _res.v1;
}
if (v___y_1603_ == 0)
{
lean_object* v_fst_1604_; uint8_t v___x_1605_; 
v_fst_1604_ = lean_ctor_get(v___y_1602_, 0);
v___x_1605_ = lean_unbox(v_fst_1604_);
if (v___x_1605_ == 0)
{
lean_object* v_snd_1606_; lean_object* v___x_1607_; uint8_t v_tag_1608_; 
lean_dec(v_generation_1585_);
v_snd_1606_ = lean_ctor_get(v___y_1602_, 1);
lean_inc(v_snd_1606_);
lean_dec(v___y_1602_);
v___x_1607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1607_, 0, v_snd_1606_);
v_tag_1608_ = 0;
struct lean_results_1 _res = {v___x_1607_, v_tag_1608_};
return _res;
}
else
{
lean_object* v_snd_1609_; lean_object* v___x_1610_; lean_object* v___y_1611_; uint8_t v___y_1612_; 
v_snd_1609_ = lean_ctor_get(v___y_1602_, 1);
lean_inc(v_snd_1609_);
lean_dec(v___y_1602_);
v___x_1610_ = l_Lean_Meta_Grind_Relevance_getRelevantKeys(v_snd_1609_);
lean_dec(v_snd_1609_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Relevance_registerKeys(v___x_1610_, v_generation_1585_, v_a_1586_, v_a_1587_, v_a_1588_, v_a_1589_, v_a_1590_, v_a_1591_, v_a_1592_, v_a_1593_, v_a_1594_, v_a_1595_);
v___y_1611_ = _res.v0;
v___y_1612_ = _res.v1;
}
lean_dec_ref(v___x_1610_);
if (v___y_1612_ == 0)
{
lean_object* v___x_1613_; uint8_t v_tag_1614_; 
lean_dec(v___y_1611_);
v___x_1613_ = lean_box(0);
v_tag_1614_ = 0;
struct lean_results_1 _res = {v___x_1613_, v_tag_1614_};
return _res;
}
else
{
uint8_t v_tag_1615_; 
v_tag_1615_ = 1;
struct lean_results_1 _res = {v___y_1611_, v_tag_1615_};
return _res;
}
}
}
else
{
uint8_t v_tag_1616_; 
lean_dec(v_generation_1585_);
v_tag_1616_ = 1;
struct lean_results_1 _res = {v___y_1602_, v_tag_1616_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkIrrelevant_x3f___boxed(lean_object* v_prop_1617_, lean_object* v_generation_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_){
_start:
{
lean_object* v_res_1630_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_checkIrrelevant_x3f(v_prop_1617_, v_generation_1618_, v_a_1619_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_);
v_res_1630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1630_, 0, _res.v0);
}
lean_dec(v_a_1628_);
lean_dec_ref(v_a_1627_);
lean_dec(v_a_1626_);
lean_dec_ref(v_a_1625_);
lean_dec(v_a_1624_);
lean_dec_ref(v_a_1623_);
lean_dec(v_a_1622_);
lean_dec_ref(v_a_1621_);
lean_dec(v_a_1620_);
lean_dec(v_a_1619_);
return v_res_1630_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_skipFact___redArg___closed__1(void){
_start:
{
lean_object* v___x_1632_; lean_object* v___x_1633_; 
v___x_1632_ = ((lean_object*)(l_Lean_Meta_Grind_skipFact___redArg___closed__0));
v___x_1633_ = l_Lean_stringToMessageData(v___x_1632_);
return v___x_1633_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_skipFact___redArg(lean_object* v_proof_1634_, lean_object* v_prop_1635_, lean_object* v_atoms_1636_, lean_object* v_generation_1637_, lean_object* v_a_1638_, lean_object* v_a_1639_, lean_object* v_a_1640_, lean_object* v_a_1641_, lean_object* v_a_1642_){
_start:
{
lean_object* v___y_1645_; lean_object* v_toCold_1704_; lean_object* v_options_1705_; uint8_t v_hasTrace_1706_; 
v_toCold_1704_ = lean_ctor_get(v_a_1641_, 0);
v_options_1705_ = lean_ctor_get(v_toCold_1704_, 2);
v_hasTrace_1706_ = lean_ctor_get_uint8(v_options_1705_, sizeof(void*)*1);
if (v_hasTrace_1706_ == 0)
{
v___y_1645_ = v_a_1638_;
goto v___jp_1644_;
}
else
{
lean_object* v_inheritedTraceOptions_1707_; lean_object* v_cls_1708_; lean_object* v___x_1709_; uint8_t v___x_1710_; 
v_inheritedTraceOptions_1707_ = lean_ctor_get(v_toCold_1704_, 11);
v_cls_1708_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2));
v___x_1709_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5, &l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5);
v___x_1710_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1707_, v_options_1705_, v___x_1709_);
if (v___x_1710_ == 0)
{
v___y_1645_ = v_a_1638_;
goto v___jp_1644_;
}
else
{
lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___y_1714_; uint8_t v___y_1715_; 
v___x_1711_ = lean_obj_once(&l_Lean_Meta_Grind_skipFact___redArg___closed__1, &l_Lean_Meta_Grind_skipFact___redArg___closed__1_once, _init_l_Lean_Meta_Grind_skipFact___redArg___closed__1);
lean_inc_ref(v_prop_1635_);
v___x_1712_ = l_Lean_indentExpr(v_prop_1635_);
v___x_1713_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1713_, 0, v___x_1711_);
lean_ctor_set(v___x_1713_, 1, v___x_1712_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(v_cls_1708_, v___x_1713_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_);
v___y_1714_ = _res.v0;
v___y_1715_ = _res.v1;
}
if (v___y_1715_ == 0)
{
lean_dec(v___y_1714_);
v___y_1645_ = v_a_1638_;
goto v___jp_1644_;
}
else
{
lean_dec(v_generation_1637_);
lean_dec_ref(v_atoms_1636_);
lean_dec_ref(v_prop_1635_);
lean_dec_ref(v_proof_1634_);
struct lean_results_1 _res = {v___y_1714_, v___y_1715_};
return _res;
}
}
}
v___jp_1644_:
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v_toGoalState_1648_; lean_object* v_relevance_1649_; lean_object* v_mvarId_1650_; lean_object* v___x_1652_; uint8_t v_isShared_1653_; uint8_t v_isSharedCheck_1702_; 
v___x_1646_ = l_Lean_Meta_Grind_Relevance_getSkippedKeys(v_atoms_1636_);
v___x_1647_ = lean_st_ref_take(v___y_1645_);
v_toGoalState_1648_ = lean_ctor_get(v___x_1647_, 0);
lean_inc_ref(v_toGoalState_1648_);
v_relevance_1649_ = lean_ctor_get(v_toGoalState_1648_, 21);
lean_inc_ref(v_relevance_1649_);
v_mvarId_1650_ = lean_ctor_get(v___x_1647_, 1);
v_isSharedCheck_1702_ = !lean_is_exclusive(v___x_1647_);
if (v_isSharedCheck_1702_ == 0)
{
lean_object* v_unused_1703_; 
v_unused_1703_ = lean_ctor_get(v___x_1647_, 0);
lean_dec(v_unused_1703_);
v___x_1652_ = v___x_1647_;
v_isShared_1653_ = v_isSharedCheck_1702_;
goto v_resetjp_1651_;
}
else
{
lean_inc(v_mvarId_1650_);
lean_dec(v___x_1647_);
v___x_1652_ = lean_box(0);
v_isShared_1653_ = v_isSharedCheck_1702_;
goto v_resetjp_1651_;
}
v_resetjp_1651_:
{
lean_object* v_nextDeclIdx_1654_; lean_object* v_enodeMap_1655_; lean_object* v_exprs_1656_; lean_object* v_parents_1657_; lean_object* v_congrTable_1658_; lean_object* v_appMap_1659_; lean_object* v_indicesFound_1660_; lean_object* v_toProcess_1661_; lean_object* v_internalizing_1662_; uint8_t v_inconsistent_1663_; lean_object* v_nextIdx_1664_; lean_object* v_newRawFacts_1665_; lean_object* v_facts_1666_; lean_object* v_extThms_1667_; lean_object* v_numExtInstances_1668_; lean_object* v_ematch_1669_; lean_object* v_inj_1670_; lean_object* v_split_1671_; lean_object* v_clean_1672_; lean_object* v_sstates_1673_; lean_object* v_goalStack_1674_; uint64_t v_introBase_1675_; lean_object* v_numIntros_1676_; lean_object* v___x_1678_; uint8_t v_isShared_1679_; uint8_t v_isSharedCheck_1700_; 
v_nextDeclIdx_1654_ = lean_ctor_get(v_toGoalState_1648_, 0);
v_enodeMap_1655_ = lean_ctor_get(v_toGoalState_1648_, 1);
v_exprs_1656_ = lean_ctor_get(v_toGoalState_1648_, 2);
v_parents_1657_ = lean_ctor_get(v_toGoalState_1648_, 3);
v_congrTable_1658_ = lean_ctor_get(v_toGoalState_1648_, 4);
v_appMap_1659_ = lean_ctor_get(v_toGoalState_1648_, 5);
v_indicesFound_1660_ = lean_ctor_get(v_toGoalState_1648_, 6);
v_toProcess_1661_ = lean_ctor_get(v_toGoalState_1648_, 7);
v_internalizing_1662_ = lean_ctor_get(v_toGoalState_1648_, 8);
v_inconsistent_1663_ = lean_ctor_get_uint8(v_toGoalState_1648_, sizeof(void*)*22 + 8);
v_nextIdx_1664_ = lean_ctor_get(v_toGoalState_1648_, 9);
v_newRawFacts_1665_ = lean_ctor_get(v_toGoalState_1648_, 10);
v_facts_1666_ = lean_ctor_get(v_toGoalState_1648_, 11);
v_extThms_1667_ = lean_ctor_get(v_toGoalState_1648_, 12);
v_numExtInstances_1668_ = lean_ctor_get(v_toGoalState_1648_, 13);
v_ematch_1669_ = lean_ctor_get(v_toGoalState_1648_, 14);
v_inj_1670_ = lean_ctor_get(v_toGoalState_1648_, 15);
v_split_1671_ = lean_ctor_get(v_toGoalState_1648_, 16);
v_clean_1672_ = lean_ctor_get(v_toGoalState_1648_, 17);
v_sstates_1673_ = lean_ctor_get(v_toGoalState_1648_, 18);
v_goalStack_1674_ = lean_ctor_get(v_toGoalState_1648_, 19);
v_introBase_1675_ = lean_ctor_get_uint64(v_toGoalState_1648_, sizeof(void*)*22);
v_numIntros_1676_ = lean_ctor_get(v_toGoalState_1648_, 20);
v_isSharedCheck_1700_ = !lean_is_exclusive(v_toGoalState_1648_);
if (v_isSharedCheck_1700_ == 0)
{
lean_object* v_unused_1701_; 
v_unused_1701_ = lean_ctor_get(v_toGoalState_1648_, 21);
lean_dec(v_unused_1701_);
v___x_1678_ = v_toGoalState_1648_;
v_isShared_1679_ = v_isSharedCheck_1700_;
goto v_resetjp_1677_;
}
else
{
lean_inc(v_numIntros_1676_);
lean_inc(v_goalStack_1674_);
lean_inc(v_sstates_1673_);
lean_inc(v_clean_1672_);
lean_inc(v_split_1671_);
lean_inc(v_inj_1670_);
lean_inc(v_ematch_1669_);
lean_inc(v_numExtInstances_1668_);
lean_inc(v_extThms_1667_);
lean_inc(v_facts_1666_);
lean_inc(v_newRawFacts_1665_);
lean_inc(v_nextIdx_1664_);
lean_inc(v_internalizing_1662_);
lean_inc(v_toProcess_1661_);
lean_inc(v_indicesFound_1660_);
lean_inc(v_appMap_1659_);
lean_inc(v_congrTable_1658_);
lean_inc(v_parents_1657_);
lean_inc(v_exprs_1656_);
lean_inc(v_enodeMap_1655_);
lean_inc(v_nextDeclIdx_1654_);
lean_dec(v_toGoalState_1648_);
v___x_1678_ = lean_box(0);
v_isShared_1679_ = v_isSharedCheck_1700_;
goto v_resetjp_1677_;
}
v_resetjp_1677_:
{
lean_object* v_keys_1680_; lean_object* v_skipped_1681_; lean_object* v___x_1683_; uint8_t v_isShared_1684_; uint8_t v_isSharedCheck_1699_; 
v_keys_1680_ = lean_ctor_get(v_relevance_1649_, 0);
v_skipped_1681_ = lean_ctor_get(v_relevance_1649_, 1);
v_isSharedCheck_1699_ = !lean_is_exclusive(v_relevance_1649_);
if (v_isSharedCheck_1699_ == 0)
{
v___x_1683_ = v_relevance_1649_;
v_isShared_1684_ = v_isSharedCheck_1699_;
goto v_resetjp_1682_;
}
else
{
lean_inc(v_skipped_1681_);
lean_inc(v_keys_1680_);
lean_dec(v_relevance_1649_);
v___x_1683_ = lean_box(0);
v_isShared_1684_ = v_isSharedCheck_1699_;
goto v_resetjp_1682_;
}
v_resetjp_1682_:
{
lean_object* v___x_1685_; lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1689_; 
v___x_1685_ = lean_box(0);
v___x_1686_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1686_, 0, v_proof_1634_);
lean_ctor_set(v___x_1686_, 1, v_prop_1635_);
lean_ctor_set(v___x_1686_, 2, v_generation_1637_);
lean_ctor_set(v___x_1686_, 3, v_atoms_1636_);
lean_ctor_set(v___x_1686_, 4, v___x_1646_);
v___x_1687_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1687_, 0, v___x_1686_);
lean_ctor_set(v___x_1687_, 1, v_skipped_1681_);
if (v_isShared_1684_ == 0)
{
lean_ctor_set(v___x_1683_, 1, v___x_1687_);
v___x_1689_ = v___x_1683_;
goto v_reusejp_1688_;
}
else
{
lean_object* v_reuseFailAlloc_1698_; 
v_reuseFailAlloc_1698_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1698_, 0, v_keys_1680_);
lean_ctor_set(v_reuseFailAlloc_1698_, 1, v___x_1687_);
v___x_1689_ = v_reuseFailAlloc_1698_;
goto v_reusejp_1688_;
}
v_reusejp_1688_:
{
lean_object* v___x_1691_; 
if (v_isShared_1679_ == 0)
{
lean_ctor_set(v___x_1678_, 21, v___x_1689_);
v___x_1691_ = v___x_1678_;
goto v_reusejp_1690_;
}
else
{
lean_object* v_reuseFailAlloc_1697_; 
v_reuseFailAlloc_1697_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_1697_, 0, v_nextDeclIdx_1654_);
lean_ctor_set(v_reuseFailAlloc_1697_, 1, v_enodeMap_1655_);
lean_ctor_set(v_reuseFailAlloc_1697_, 2, v_exprs_1656_);
lean_ctor_set(v_reuseFailAlloc_1697_, 3, v_parents_1657_);
lean_ctor_set(v_reuseFailAlloc_1697_, 4, v_congrTable_1658_);
lean_ctor_set(v_reuseFailAlloc_1697_, 5, v_appMap_1659_);
lean_ctor_set(v_reuseFailAlloc_1697_, 6, v_indicesFound_1660_);
lean_ctor_set(v_reuseFailAlloc_1697_, 7, v_toProcess_1661_);
lean_ctor_set(v_reuseFailAlloc_1697_, 8, v_internalizing_1662_);
lean_ctor_set(v_reuseFailAlloc_1697_, 9, v_nextIdx_1664_);
lean_ctor_set(v_reuseFailAlloc_1697_, 10, v_newRawFacts_1665_);
lean_ctor_set(v_reuseFailAlloc_1697_, 11, v_facts_1666_);
lean_ctor_set(v_reuseFailAlloc_1697_, 12, v_extThms_1667_);
lean_ctor_set(v_reuseFailAlloc_1697_, 13, v_numExtInstances_1668_);
lean_ctor_set(v_reuseFailAlloc_1697_, 14, v_ematch_1669_);
lean_ctor_set(v_reuseFailAlloc_1697_, 15, v_inj_1670_);
lean_ctor_set(v_reuseFailAlloc_1697_, 16, v_split_1671_);
lean_ctor_set(v_reuseFailAlloc_1697_, 17, v_clean_1672_);
lean_ctor_set(v_reuseFailAlloc_1697_, 18, v_sstates_1673_);
lean_ctor_set(v_reuseFailAlloc_1697_, 19, v_goalStack_1674_);
lean_ctor_set(v_reuseFailAlloc_1697_, 20, v_numIntros_1676_);
lean_ctor_set(v_reuseFailAlloc_1697_, 21, v___x_1689_);
lean_ctor_set_uint8(v_reuseFailAlloc_1697_, sizeof(void*)*22 + 8, v_inconsistent_1663_);
lean_ctor_set_uint64(v_reuseFailAlloc_1697_, sizeof(void*)*22, v_introBase_1675_);
v___x_1691_ = v_reuseFailAlloc_1697_;
goto v_reusejp_1690_;
}
v_reusejp_1690_:
{
lean_object* v___x_1693_; 
if (v_isShared_1653_ == 0)
{
lean_ctor_set(v___x_1652_, 0, v___x_1691_);
v___x_1693_ = v___x_1652_;
goto v_reusejp_1692_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v___x_1691_);
lean_ctor_set(v_reuseFailAlloc_1696_, 1, v_mvarId_1650_);
v___x_1693_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1692_;
}
v_reusejp_1692_:
{
lean_object* v___x_1694_; uint8_t v_tag_1695_; 
v___x_1694_ = lean_st_ref_put(v___y_1645_, v___x_1693_);
v_tag_1695_ = 0;
struct lean_results_1 _res = {v___x_1685_, v_tag_1695_};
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact___redArg___boxed(lean_object* v_proof_1716_, lean_object* v_prop_1717_, lean_object* v_atoms_1718_, lean_object* v_generation_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_){
_start:
{
lean_object* v_res_1726_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_skipFact___redArg(v_proof_1716_, v_prop_1717_, v_atoms_1718_, v_generation_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_);
v_res_1726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1726_, 0, _res.v0);
}
lean_dec(v_a_1724_);
lean_dec_ref(v_a_1723_);
lean_dec(v_a_1722_);
lean_dec_ref(v_a_1721_);
lean_dec(v_a_1720_);
return v_res_1726_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_skipFact(lean_object* v_proof_1727_, lean_object* v_prop_1728_, lean_object* v_atoms_1729_, lean_object* v_generation_1730_, lean_object* v_a_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_){
_start:
{
return l_Lean_Meta_Grind_skipFact___redArg(v_proof_1727_, v_prop_1728_, v_atoms_1729_, v_generation_1730_, v_a_1731_, v_a_1737_, v_a_1738_, v_a_1739_, v_a_1740_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact___boxed(lean_object* v_proof_1744_, lean_object* v_prop_1745_, lean_object* v_atoms_1746_, lean_object* v_generation_1747_, lean_object* v_a_1748_, lean_object* v_a_1749_, lean_object* v_a_1750_, lean_object* v_a_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_, lean_object* v_a_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_){
_start:
{
lean_object* v_res_1759_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_skipFact(v_proof_1744_, v_prop_1745_, v_atoms_1746_, v_generation_1747_, v_a_1748_, v_a_1749_, v_a_1750_, v_a_1751_, v_a_1752_, v_a_1753_, v_a_1754_, v_a_1755_, v_a_1756_, v_a_1757_);
v_res_1759_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1759_, 0, _res.v0);
}
lean_dec(v_a_1757_);
lean_dec_ref(v_a_1756_);
lean_dec(v_a_1755_);
lean_dec_ref(v_a_1754_);
lean_dec(v_a_1753_);
lean_dec_ref(v_a_1752_);
lean_dec(v_a_1751_);
lean_dec_ref(v_a_1750_);
lean_dec(v_a_1749_);
lean_dec(v_a_1748_);
return v_res_1759_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_filterFact(lean_object* v_prop_1760_, lean_object* v_proof_1761_, lean_object* v_generation_1762_, lean_object* v_a_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_, lean_object* v_a_1766_, lean_object* v_a_1767_, lean_object* v_a_1768_, lean_object* v_a_1769_, lean_object* v_a_1770_, lean_object* v_a_1771_, lean_object* v_a_1772_){
_start:
{
lean_object* v___y_1774_; uint8_t v___y_1775_; 
lean_inc(v_generation_1762_);
lean_inc_ref(v_prop_1760_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_checkIrrelevant_x3f(v_prop_1760_, v_generation_1762_, v_a_1763_, v_a_1764_, v_a_1765_, v_a_1766_, v_a_1767_, v_a_1768_, v_a_1769_, v_a_1770_, v_a_1771_, v_a_1772_);
v___y_1774_ = _res.v0;
v___y_1775_ = _res.v1;
}
if (v___y_1775_ == 0)
{
if (lean_obj_tag(v___y_1774_) == 1)
{
lean_object* v_val_1776_; lean_object* v___y_1777_; uint8_t v___y_1778_; 
v_val_1776_ = lean_ctor_get(v___y_1774_, 0);
lean_inc(v_val_1776_);
lean_dec_ref_known(v___y_1774_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_skipFact___redArg(v_proof_1761_, v_prop_1760_, v_val_1776_, v_generation_1762_, v_a_1763_, v_a_1769_, v_a_1770_, v_a_1771_, v_a_1772_);
v___y_1777_ = _res.v0;
v___y_1778_ = _res.v1;
}
if (v___y_1778_ == 0)
{
uint8_t v___x_1779_; uint8_t v_tag_1780_; lean_object* v___x_1781_; 
lean_dec(v___y_1777_);
v___x_1779_ = 0;
v_tag_1780_ = 0;
v___x_1781_ = lean_box(v___x_1779_);
struct lean_results_1 _res = {v___x_1781_, v_tag_1780_};
return _res;
}
else
{
uint8_t v_tag_1782_; 
v_tag_1782_ = 1;
struct lean_results_1 _res = {v___y_1777_, v_tag_1782_};
return _res;
}
}
else
{
uint8_t v___x_1783_; uint8_t v_tag_1784_; lean_object* v___x_1785_; 
lean_dec(v___y_1774_);
lean_dec(v_generation_1762_);
lean_dec_ref(v_proof_1761_);
lean_dec_ref(v_prop_1760_);
v___x_1783_ = 1;
v_tag_1784_ = 0;
v___x_1785_ = lean_box(v___x_1783_);
struct lean_results_1 _res = {v___x_1785_, v_tag_1784_};
return _res;
}
}
else
{
uint8_t v_tag_1786_; 
lean_dec(v_generation_1762_);
lean_dec_ref(v_proof_1761_);
lean_dec_ref(v_prop_1760_);
v_tag_1786_ = 1;
struct lean_results_1 _res = {v___y_1774_, v_tag_1786_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_filterFact___boxed(lean_object* v_prop_1787_, lean_object* v_proof_1788_, lean_object* v_generation_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_, lean_object* v_a_1800_){
_start:
{
lean_object* v_res_1801_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_filterFact(v_prop_1787_, v_proof_1788_, v_generation_1789_, v_a_1790_, v_a_1791_, v_a_1792_, v_a_1793_, v_a_1794_, v_a_1795_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_);
v_res_1801_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1801_, 0, _res.v0);
}
lean_dec(v_a_1799_);
lean_dec_ref(v_a_1798_);
lean_dec(v_a_1797_);
lean_dec_ref(v_a_1796_);
lean_dec(v_a_1795_);
lean_dec_ref(v_a_1794_);
lean_dec(v_a_1793_);
lean_dec_ref(v_a_1792_);
lean_dec(v_a_1791_);
lean_dec(v_a_1790_);
return v_res_1801_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_registerRelevantFact(lean_object* v_prop_1802_, lean_object* v_generation_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_, lean_object* v_a_1812_, lean_object* v_a_1813_){
_start:
{
uint8_t v_filterFacts_1815_; 
v_filterFacts_1815_ = lean_ctor_get_uint8(v_a_1806_, sizeof(void*)*13);
if (v_filterFacts_1815_ == 0)
{
lean_object* v___x_1816_; uint8_t v_tag_1817_; 
lean_dec(v_generation_1803_);
lean_dec_ref(v_prop_1802_);
v___x_1816_ = lean_box(0);
v_tag_1817_ = 0;
struct lean_results_1 _res = {v___x_1816_, v_tag_1817_};
return _res;
}
else
{
lean_object* v___y_1818_; uint8_t v___y_1819_; lean_object* v___y_1820_; uint8_t v___y_1821_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(v_prop_1802_, v_a_1811_);
v___y_1818_ = _res.v0;
v___y_1819_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_1806_);
v___y_1820_ = _res.v0;
v___y_1821_ = _res.v1;
}
if (v___y_1821_ == 0)
{
uint8_t v___y_1823_; lean_object* v_ematch_1829_; lean_object* v_genLocal_1830_; lean_object* v___x_1831_; uint8_t v___x_1832_; 
v_ematch_1829_ = lean_ctor_get(v___y_1820_, 2);
lean_inc(v_ematch_1829_);
v_genLocal_1830_ = lean_ctor_get(v___y_1820_, 4);
lean_inc(v_genLocal_1830_);
lean_dec(v___y_1820_);
v___x_1831_ = lean_unsigned_to_nat(0u);
v___x_1832_ = lean_nat_dec_lt(v___x_1831_, v_ematch_1829_);
lean_dec(v_ematch_1829_);
if (v___x_1832_ == 0)
{
lean_dec(v_genLocal_1830_);
v___y_1823_ = v___x_1832_;
goto v___jp_1822_;
}
else
{
uint8_t v___x_1833_; 
v___x_1833_ = lean_nat_dec_lt(v___x_1831_, v_genLocal_1830_);
lean_dec(v_genLocal_1830_);
v___y_1823_ = v___x_1833_;
goto v___jp_1822_;
}
v___jp_1822_:
{
lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1826_; lean_object* v___y_1827_; uint8_t v___y_1828_; 
v___x_1824_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
v___x_1825_ = l_Lean_Meta_Grind_Relevance_collectAtoms(v___y_1818_, v___y_1823_, v___x_1824_);
v___x_1826_ = l_Lean_Meta_Grind_Relevance_getRelevantKeys(v___x_1825_);
lean_dec_ref(v___x_1825_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Relevance_registerKeys(v___x_1826_, v_generation_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_, v_a_1808_, v_a_1809_, v_a_1810_, v_a_1811_, v_a_1812_, v_a_1813_);
v___y_1827_ = _res.v0;
v___y_1828_ = _res.v1;
}
lean_dec_ref(v___x_1826_);
struct lean_results_1 _res = {v___y_1827_, v___y_1828_};
return _res;
}
}
else
{
uint8_t v_tag_1834_; 
lean_dec(v___y_1818_);
lean_dec(v_generation_1803_);
v_tag_1834_ = 1;
struct lean_results_1 _res = {v___y_1820_, v_tag_1834_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_registerRelevantFact___boxed(lean_object* v_prop_1835_, lean_object* v_generation_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_, lean_object* v_a_1844_, lean_object* v_a_1845_, lean_object* v_a_1846_, lean_object* v_a_1847_){
_start:
{
lean_object* v_res_1848_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_registerRelevantFact(v_prop_1835_, v_generation_1836_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_, v_a_1841_, v_a_1842_, v_a_1843_, v_a_1844_, v_a_1845_, v_a_1846_);
v_res_1848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1848_, 0, _res.v0);
}
lean_dec(v_a_1846_);
lean_dec_ref(v_a_1845_);
lean_dec(v_a_1844_);
lean_dec_ref(v_a_1843_);
lean_dec(v_a_1842_);
lean_dec_ref(v_a_1841_);
lean_dec(v_a_1840_);
lean_dec_ref(v_a_1839_);
lean_dec(v_a_1838_);
lean_dec(v_a_1837_);
return v_res_1848_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; 
v___x_1906_ = lean_unsigned_to_nat(2530342220u);
v___x_1907_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__22_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_));
v___x_1908_ = l_Lean_Name_num___override(v___x_1907_, v___x_1906_);
return v___x_1908_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; 
v___x_1910_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__24_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_));
v___x_1911_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_);
v___x_1912_ = l_Lean_Name_str___override(v___x_1911_, v___x_1910_);
return v___x_1912_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1914_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__26_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_));
v___x_1915_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_);
v___x_1916_ = l_Lean_Name_str___override(v___x_1915_, v___x_1914_);
return v___x_1916_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_1917_; lean_object* v___x_1918_; lean_object* v___x_1919_; 
v___x_1917_ = lean_unsigned_to_nat(2u);
v___x_1918_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_);
v___x_1919_ = l_Lean_Name_num___override(v___x_1918_, v___x_1917_);
return v___x_1919_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_1921_; uint8_t v___x_1922_; lean_object* v___x_1923_; 
v___x_1921_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2));
v___x_1922_ = 0;
v___x_1923_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_);
return l_Lean_registerTraceClass(v___x_1921_, v___x_1922_, v___x_1923_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2____boxed(lean_object* v_a_1926_){
_start:
{
lean_object* v_res_1927_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_();
v_res_1927_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1927_, 0, _res.v0);
}
return v_res_1927_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Relevance(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Relevance(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Init_Grind_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Relevance(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Relevance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Relevance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Relevance(builtin);
}
#ifdef __cplusplus
}
#endif
