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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Meta_Grind_addNewRawFact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
double lean_float_of_nat(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Meta_Grind_Solvers_isRelevantAtom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateMVarsCore(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isProp(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isRelationOver(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_isRelevantAtom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_checkFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_checkFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__0;
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__1_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_registerKeys(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_registerKeys___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkIrrelevant_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkIrrelevant_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_skipFact___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "skipping"};
static const lean_object* l_Lean_Meta_Grind_skipFact___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_skipFact___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_skipFact___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_skipFact___redArg___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_filterFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_filterFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_registerRelevantFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isRelationOver(lean_object* v_e_98_, lean_object* v_p_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_){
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
return v___x_113_;
}
else
{
uint8_t v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; 
lean_dec(v___x_111_);
lean_dec_ref(v_p_99_);
v___x_114_ = 0;
v___x_115_ = lean_box(v___x_114_);
v___x_116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_116_, 0, v___x_115_);
return v___x_116_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_isRelationOver___boxed(lean_object* v_e_117_, lean_object* v_p_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_){
_start:
{
lean_object* v_res_130_; 
v_res_130_ = l_Lean_Meta_Grind_isRelationOver(v_e_117_, v_p_118_, v_a_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_, v_a_124_, v_a_125_, v_a_126_, v_a_127_, v_a_128_);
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
switch(lean_obj_tag(v_e_163_))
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
if (lean_obj_tag(v_arg_188_) == 6)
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
if (lean_obj_tag(v_x_270_) == 4)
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
uint8_t v___x_1913__boxed_276_; uint8_t v_res_277_; lean_object* v_r_278_; 
v___x_1913__boxed_276_ = lean_unbox(v___x_274_);
v_res_277_ = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg___lam__0(v_relevantSymbols_273_, v___x_1913__boxed_276_, v_x_275_);
lean_dec_ref(v_x_275_);
lean_dec(v_relevantSymbols_273_);
v_r_278_ = lean_box(v_res_277_);
return v_r_278_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg(lean_object* v_e_279_, lean_object* v_a_280_){
_start:
{
lean_object* v_relevantSymbols_282_; 
v_relevantSymbols_282_ = lean_ctor_get(v_a_280_, 7);
if (lean_obj_tag(v_relevantSymbols_282_) == 0)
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
if (lean_obj_tag(v___x_286_) == 0)
{
lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_287_ = lean_box(v___x_283_);
v___x_288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_288_, 0, v___x_287_);
return v___x_288_;
}
else
{
lean_object* v___x_290_; uint8_t v_isShared_291_; uint8_t v_isSharedCheck_297_; 
v_isSharedCheck_297_ = !lean_is_exclusive(v___x_286_);
if (v_isSharedCheck_297_ == 0)
{
lean_object* v_unused_298_; 
v_unused_298_ = lean_ctor_get(v___x_286_, 0);
lean_dec(v_unused_298_);
v___x_290_ = v___x_286_;
v_isShared_291_ = v_isSharedCheck_297_;
goto v_resetjp_289_;
}
else
{
lean_dec(v___x_286_);
v___x_290_ = lean_box(0);
v_isShared_291_ = v_isSharedCheck_297_;
goto v_resetjp_289_;
}
v_resetjp_289_:
{
uint8_t v___x_292_; lean_object* v___x_293_; lean_object* v___x_295_; 
v___x_292_ = 1;
v___x_293_ = lean_box(v___x_292_);
if (v_isShared_291_ == 0)
{
lean_ctor_set_tag(v___x_290_, 0);
lean_ctor_set(v___x_290_, 0, v___x_293_);
v___x_295_ = v___x_290_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v___x_293_);
v___x_295_ = v_reuseFailAlloc_296_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
return v___x_295_;
}
}
}
}
else
{
uint8_t v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; 
v___x_299_ = 0;
v___x_300_ = lean_box(v___x_299_);
v___x_301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_301_, 0, v___x_300_);
return v___x_301_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg___boxed(lean_object* v_e_302_, lean_object* v_a_303_, lean_object* v_a_304_){
_start:
{
lean_object* v_res_305_; 
v_res_305_ = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg(v_e_302_, v_a_303_);
lean_dec_ref(v_a_303_);
lean_dec_ref(v_e_302_);
return v_res_305_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol(lean_object* v_e_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_){
_start:
{
lean_object* v___x_318_; 
v___x_318_ = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg(v_e_306_, v_a_309_);
return v___x_318_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___boxed(lean_object* v_e_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_){
_start:
{
lean_object* v_res_331_; 
v_res_331_ = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol(v_e_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_, v_a_325_, v_a_326_, v_a_327_, v_a_328_, v_a_329_);
lean_dec(v_a_329_);
lean_dec_ref(v_a_328_);
lean_dec(v_a_327_);
lean_dec_ref(v_a_326_);
lean_dec(v_a_325_);
lean_dec_ref(v_a_324_);
lean_dec(v_a_323_);
lean_dec_ref(v_a_322_);
lean_dec(v_a_321_);
lean_dec(v_a_320_);
lean_dec_ref(v_e_319_);
return v_res_331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_isRelevantAtom(lean_object* v_e_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_){
_start:
{
uint8_t v___x_344_; uint8_t v___x_345_; 
v___x_344_ = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_isBoolEq(v_e_332_);
v___x_345_ = 1;
if (v___x_344_ == 0)
{
lean_object* v___x_346_; 
lean_inc_ref(v_e_332_);
v___x_346_ = l_Lean_Meta_Grind_Solvers_isRelevantAtom(v_e_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_);
if (lean_obj_tag(v___x_346_) == 0)
{
lean_object* v_a_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_357_; 
v_a_347_ = lean_ctor_get(v___x_346_, 0);
v_isSharedCheck_357_ = !lean_is_exclusive(v___x_346_);
if (v_isSharedCheck_357_ == 0)
{
v___x_349_ = v___x_346_;
v_isShared_350_ = v_isSharedCheck_357_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_a_347_);
lean_dec(v___x_346_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_357_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
uint8_t v___x_351_; 
v___x_351_ = lean_unbox(v_a_347_);
lean_dec(v_a_347_);
if (v___x_351_ == 0)
{
lean_object* v___x_352_; 
lean_del_object(v___x_349_);
v___x_352_ = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg(v_e_332_, v_a_335_);
lean_dec_ref(v_e_332_);
return v___x_352_;
}
else
{
lean_object* v___x_353_; lean_object* v___x_355_; 
lean_dec_ref(v_e_332_);
v___x_353_ = lean_box(v___x_345_);
if (v_isShared_350_ == 0)
{
lean_ctor_set(v___x_349_, 0, v___x_353_);
v___x_355_ = v___x_349_;
goto v_reusejp_354_;
}
else
{
lean_object* v_reuseFailAlloc_356_; 
v_reuseFailAlloc_356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_356_, 0, v___x_353_);
v___x_355_ = v_reuseFailAlloc_356_;
goto v_reusejp_354_;
}
v_reusejp_354_:
{
return v___x_355_;
}
}
}
}
else
{
lean_dec_ref(v_e_332_);
return v___x_346_;
}
}
else
{
lean_object* v___x_358_; lean_object* v___x_359_; 
lean_dec_ref(v_e_332_);
v___x_358_ = lean_box(v___x_345_);
v___x_359_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_359_, 0, v___x_358_);
return v___x_359_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_isRelevantAtom___boxed(lean_object* v_e_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_){
_start:
{
lean_object* v_res_372_; 
v_res_372_ = l_Lean_Meta_Grind_Relevance_isRelevantAtom(v_e_360_, v_a_361_, v_a_362_, v_a_363_, v_a_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
lean_dec(v_a_370_);
lean_dec_ref(v_a_369_);
lean_dec(v_a_368_);
lean_dec_ref(v_a_367_);
lean_dec(v_a_366_);
lean_dec_ref(v_a_365_);
lean_dec(v_a_364_);
lean_dec_ref(v_a_363_);
lean_dec(v_a_362_);
lean_dec(v_a_361_);
return v_res_372_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides(lean_object* v_e_375_){
_start:
{
lean_object* v___x_378_; uint8_t v___x_379_; 
v___x_378_ = l_Lean_Expr_cleanupAnnotations(v_e_375_);
v___x_379_ = l_Lean_Expr_isApp(v___x_378_);
if (v___x_379_ == 0)
{
lean_dec_ref(v___x_378_);
goto v___jp_376_;
}
else
{
lean_object* v___x_380_; uint8_t v___x_381_; 
v___x_380_ = l_Lean_Expr_appFnCleanup___redArg(v___x_378_);
v___x_381_ = l_Lean_Expr_isApp(v___x_380_);
if (v___x_381_ == 0)
{
lean_dec_ref(v___x_380_);
lean_dec_ref(v___x_378_);
goto v___jp_376_;
}
else
{
lean_object* v___x_382_; uint8_t v___x_383_; 
v___x_382_ = l_Lean_Expr_appFnCleanup___redArg(v___x_380_);
v___x_383_ = l_Lean_Expr_isApp(v___x_382_);
if (v___x_383_ == 0)
{
lean_dec_ref(v___x_382_);
lean_dec_ref(v___x_380_);
lean_dec_ref(v___x_378_);
goto v___jp_376_;
}
else
{
lean_object* v___x_384_; lean_object* v___x_385_; uint8_t v___x_386_; 
v___x_384_ = l_Lean_Expr_appFnCleanup___redArg(v___x_382_);
lean_dec_ref(v___x_382_);
v___x_385_ = ((lean_object*)(l_Lean_Meta_Grind_getRelationType_x3f___closed__7));
v___x_386_ = l_Lean_Expr_isConstOf(v___x_384_, v___x_385_);
lean_dec_ref(v___x_384_);
if (v___x_386_ == 0)
{
lean_dec_ref(v___x_380_);
lean_dec_ref(v___x_378_);
goto v___jp_376_;
}
else
{
lean_object* v_arg_387_; lean_object* v___y_389_; lean_object* v_arg_397_; uint8_t v___x_398_; 
v_arg_387_ = lean_ctor_get(v___x_378_, 1);
lean_inc_ref(v_arg_387_);
lean_dec_ref(v___x_378_);
v_arg_397_ = lean_ctor_get(v___x_380_, 1);
lean_inc_ref(v_arg_397_);
lean_dec_ref(v___x_380_);
v___x_398_ = l_Lean_Expr_isFVar(v_arg_397_);
if (v___x_398_ == 0)
{
lean_object* v___x_399_; 
lean_dec_ref(v_arg_397_);
v___x_399_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
v___y_389_ = v___x_399_;
goto v___jp_388_;
}
else
{
lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_400_ = lean_unsigned_to_nat(1u);
v___x_401_ = lean_mk_empty_array_with_capacity(v___x_400_);
v___x_402_ = lean_array_push(v___x_401_, v_arg_397_);
v___y_389_ = v___x_402_;
goto v___jp_388_;
}
v___jp_388_:
{
uint8_t v___x_390_; 
v___x_390_ = l_Lean_Expr_isFVar(v_arg_387_);
if (v___x_390_ == 0)
{
lean_object* v___x_391_; lean_object* v___x_392_; 
lean_dec_ref(v_arg_387_);
v___x_391_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
v___x_392_ = l_Array_append___redArg(v___y_389_, v___x_391_);
return v___x_392_;
}
else
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_393_ = lean_unsigned_to_nat(1u);
v___x_394_ = lean_mk_empty_array_with_capacity(v___x_393_);
v___x_395_ = lean_array_push(v___x_394_, v_arg_387_);
v___x_396_ = l_Array_append___redArg(v___y_389_, v___x_395_);
lean_dec_ref(v___x_395_);
return v___x_396_;
}
}
}
}
}
}
v___jp_376_:
{
lean_object* v___x_377_; 
v___x_377_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
return v___x_377_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___boxed(lean_object* v_e_403_){
_start:
{
lean_object* v_res_404_; 
v_res_404_ = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides(v_e_403_);
lean_dec_ref(v_e_403_);
return v_res_404_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getSkippedKeys_spec__0(lean_object* v_as_405_, size_t v_i_406_, size_t v_stop_407_, lean_object* v_b_408_){
_start:
{
lean_object* v___y_410_; uint8_t v___x_414_; 
v___x_414_ = lean_usize_dec_eq(v_i_406_, v_stop_407_);
if (v___x_414_ == 0)
{
lean_object* v___x_415_; uint8_t v___x_416_; 
v___x_415_ = lean_array_uget_borrowed(v_as_405_, v_i_406_);
v___x_416_ = l_Lean_Expr_hasLooseBVars(v___x_415_);
if (v___x_416_ == 0)
{
lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
lean_inc(v___x_415_);
v___x_417_ = lean_array_push(v_b_408_, v___x_415_);
v___x_418_ = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides(v___x_415_);
v___x_419_ = l_Array_append___redArg(v___x_417_, v___x_418_);
lean_dec_ref(v___x_418_);
v___y_410_ = v___x_419_;
goto v___jp_409_;
}
else
{
v___y_410_ = v_b_408_;
goto v___jp_409_;
}
}
else
{
return v_b_408_;
}
v___jp_409_:
{
size_t v___x_411_; size_t v___x_412_; 
v___x_411_ = ((size_t)1ULL);
v___x_412_ = lean_usize_add(v_i_406_, v___x_411_);
v_i_406_ = v___x_412_;
v_b_408_ = v___y_410_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getSkippedKeys_spec__0___boxed(lean_object* v_as_420_, lean_object* v_i_421_, lean_object* v_stop_422_, lean_object* v_b_423_){
_start:
{
size_t v_i_boxed_424_; size_t v_stop_boxed_425_; lean_object* v_res_426_; 
v_i_boxed_424_ = lean_unbox_usize(v_i_421_);
lean_dec(v_i_421_);
v_stop_boxed_425_ = lean_unbox_usize(v_stop_422_);
lean_dec(v_stop_422_);
v_res_426_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getSkippedKeys_spec__0(v_as_420_, v_i_boxed_424_, v_stop_boxed_425_, v_b_423_);
lean_dec_ref(v_as_420_);
return v_res_426_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_getSkippedKeys(lean_object* v_atoms_427_){
_start:
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; uint8_t v___x_431_; 
v___x_428_ = lean_unsigned_to_nat(0u);
v___x_429_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
v___x_430_ = lean_array_get_size(v_atoms_427_);
v___x_431_ = lean_nat_dec_lt(v___x_428_, v___x_430_);
if (v___x_431_ == 0)
{
return v___x_429_;
}
else
{
size_t v___x_432_; size_t v___x_433_; lean_object* v___x_434_; 
v___x_432_ = ((size_t)0ULL);
v___x_433_ = lean_usize_of_nat(v___x_430_);
v___x_434_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getSkippedKeys_spec__0(v_atoms_427_, v___x_432_, v___x_433_, v___x_429_);
return v___x_434_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_getSkippedKeys___boxed(lean_object* v_atoms_435_){
_start:
{
lean_object* v_res_436_; 
v_res_436_ = l_Lean_Meta_Grind_Relevance_getSkippedKeys(v_atoms_435_);
lean_dec_ref(v_atoms_435_);
return v_res_436_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__1(lean_object* v_as_437_, size_t v_i_438_, size_t v_stop_439_, lean_object* v_b_440_){
_start:
{
lean_object* v___y_442_; uint8_t v___x_446_; 
v___x_446_ = lean_usize_dec_eq(v_i_438_, v_stop_439_);
if (v___x_446_ == 0)
{
lean_object* v___x_447_; uint8_t v___x_448_; 
v___x_447_ = lean_array_uget_borrowed(v_as_437_, v_i_438_);
v___x_448_ = l_Lean_Expr_hasLooseBVars(v___x_447_);
if (v___x_448_ == 0)
{
lean_object* v___x_449_; 
lean_inc(v___x_447_);
v___x_449_ = lean_array_push(v_b_440_, v___x_447_);
v___y_442_ = v___x_449_;
goto v___jp_441_;
}
else
{
v___y_442_ = v_b_440_;
goto v___jp_441_;
}
}
else
{
return v_b_440_;
}
v___jp_441_:
{
size_t v___x_443_; size_t v___x_444_; 
v___x_443_ = ((size_t)1ULL);
v___x_444_ = lean_usize_add(v_i_438_, v___x_443_);
v_i_438_ = v___x_444_;
v_b_440_ = v___y_442_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__1___boxed(lean_object* v_as_450_, lean_object* v_i_451_, lean_object* v_stop_452_, lean_object* v_b_453_){
_start:
{
size_t v_i_boxed_454_; size_t v_stop_boxed_455_; lean_object* v_res_456_; 
v_i_boxed_454_ = lean_unbox_usize(v_i_451_);
lean_dec(v_i_451_);
v_stop_boxed_455_ = lean_unbox_usize(v_stop_452_);
lean_dec(v_stop_452_);
v_res_456_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__1(v_as_450_, v_i_boxed_454_, v_stop_boxed_455_, v_b_453_);
lean_dec_ref(v_as_450_);
return v_res_456_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__2(lean_object* v_as_457_, size_t v_i_458_, size_t v_stop_459_, lean_object* v_b_460_){
_start:
{
uint8_t v___x_461_; 
v___x_461_ = lean_usize_dec_eq(v_i_458_, v_stop_459_);
if (v___x_461_ == 0)
{
lean_object* v___x_462_; lean_object* v___x_463_; size_t v___x_464_; size_t v___x_465_; 
v___x_462_ = lean_array_uget_borrowed(v_as_457_, v_i_458_);
lean_inc(v___x_462_);
v___x_463_ = l_Lean_collectFVars(v_b_460_, v___x_462_);
v___x_464_ = ((size_t)1ULL);
v___x_465_ = lean_usize_add(v_i_458_, v___x_464_);
v_i_458_ = v___x_465_;
v_b_460_ = v___x_463_;
goto _start;
}
else
{
return v_b_460_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__2___boxed(lean_object* v_as_467_, lean_object* v_i_468_, lean_object* v_stop_469_, lean_object* v_b_470_){
_start:
{
size_t v_i_boxed_471_; size_t v_stop_boxed_472_; lean_object* v_res_473_; 
v_i_boxed_471_ = lean_unbox_usize(v_i_468_);
lean_dec(v_i_468_);
v_stop_boxed_472_ = lean_unbox_usize(v_stop_469_);
lean_dec(v_stop_469_);
v_res_473_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__2(v_as_467_, v_i_boxed_471_, v_stop_boxed_472_, v_b_470_);
lean_dec_ref(v_as_467_);
return v_res_473_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__0(lean_object* v_as_474_, size_t v_i_475_, size_t v_stop_476_, lean_object* v_b_477_){
_start:
{
uint8_t v___x_478_; 
v___x_478_ = lean_usize_dec_eq(v_i_475_, v_stop_476_);
if (v___x_478_ == 0)
{
lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; size_t v___x_482_; size_t v___x_483_; 
v___x_479_ = lean_array_uget_borrowed(v_as_474_, v_i_475_);
lean_inc(v___x_479_);
v___x_480_ = l_Lean_mkFVar(v___x_479_);
v___x_481_ = lean_array_push(v_b_477_, v___x_480_);
v___x_482_ = ((size_t)1ULL);
v___x_483_ = lean_usize_add(v_i_475_, v___x_482_);
v_i_475_ = v___x_483_;
v_b_477_ = v___x_481_;
goto _start;
}
else
{
return v_b_477_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__0___boxed(lean_object* v_as_485_, lean_object* v_i_486_, lean_object* v_stop_487_, lean_object* v_b_488_){
_start:
{
size_t v_i_boxed_489_; size_t v_stop_boxed_490_; lean_object* v_res_491_; 
v_i_boxed_489_ = lean_unbox_usize(v_i_486_);
lean_dec(v_i_486_);
v_stop_boxed_490_ = lean_unbox_usize(v_stop_487_);
lean_dec(v_stop_487_);
v_res_491_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__0(v_as_485_, v_i_boxed_489_, v_stop_boxed_490_, v_b_488_);
lean_dec_ref(v_as_485_);
return v_res_491_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__1(void){
_start:
{
lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_494_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__0));
v___x_495_ = lean_box(1);
v___x_496_ = l_Lean_CollectFVars_State_ofFVarSet(v___x_495_, v___x_494_);
return v___x_496_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_getRelevantKeys(lean_object* v_atoms_497_){
_start:
{
lean_object* v___x_498_; lean_object* v___y_500_; lean_object* v___y_501_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___y_512_; uint8_t v___x_517_; 
v___x_498_ = lean_unsigned_to_nat(0u);
v___x_508_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__0));
v___x_509_ = lean_obj_once(&l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__1, &l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__1_once, _init_l_Lean_Meta_Grind_Relevance_getRelevantKeys___closed__1);
v___x_510_ = lean_array_get_size(v_atoms_497_);
v___x_517_ = lean_nat_dec_lt(v___x_498_, v___x_510_);
if (v___x_517_ == 0)
{
v___y_512_ = v___x_509_;
goto v___jp_511_;
}
else
{
size_t v___x_518_; size_t v___x_519_; lean_object* v___x_520_; 
v___x_518_ = ((size_t)0ULL);
v___x_519_ = lean_usize_of_nat(v___x_510_);
v___x_520_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__2(v_atoms_497_, v___x_518_, v___x_519_, v___x_509_);
v___y_512_ = v___x_520_;
goto v___jp_511_;
}
v___jp_499_:
{
lean_object* v_fvarIds_502_; lean_object* v___x_503_; uint8_t v___x_504_; 
v_fvarIds_502_ = lean_ctor_get(v___y_500_, 2);
lean_inc_ref(v_fvarIds_502_);
lean_dec_ref(v___y_500_);
v___x_503_ = lean_array_get_size(v_fvarIds_502_);
v___x_504_ = lean_nat_dec_lt(v___x_498_, v___x_503_);
if (v___x_504_ == 0)
{
lean_dec_ref(v_fvarIds_502_);
return v___y_501_;
}
else
{
size_t v___x_505_; size_t v___x_506_; lean_object* v___x_507_; 
v___x_505_ = ((size_t)0ULL);
v___x_506_ = lean_usize_of_nat(v___x_503_);
v___x_507_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__0(v_fvarIds_502_, v___x_505_, v___x_506_, v___y_501_);
lean_dec_ref(v_fvarIds_502_);
return v___x_507_;
}
}
v___jp_511_:
{
uint8_t v___x_513_; 
v___x_513_ = lean_nat_dec_lt(v___x_498_, v___x_510_);
if (v___x_513_ == 0)
{
v___y_500_ = v___y_512_;
v___y_501_ = v___x_508_;
goto v___jp_499_;
}
else
{
size_t v___x_514_; size_t v___x_515_; lean_object* v___x_516_; 
v___x_514_ = ((size_t)0ULL);
v___x_515_ = lean_usize_of_nat(v___x_510_);
v___x_516_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_getRelevantKeys_spec__1(v_atoms_497_, v___x_514_, v___x_515_, v___x_508_);
v___y_500_ = v___y_512_;
v___y_501_ = v___x_516_;
goto v___jp_499_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_getRelevantKeys___boxed(lean_object* v_atoms_521_){
_start:
{
lean_object* v_res_522_; 
v_res_522_ = l_Lean_Meta_Grind_Relevance_getRelevantKeys(v_atoms_521_);
lean_dec_ref(v_atoms_521_);
return v_res_522_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg(lean_object* v_keys_523_, lean_object* v_i_524_, lean_object* v_k_525_){
_start:
{
lean_object* v___x_526_; uint8_t v___x_527_; 
v___x_526_ = lean_array_get_size(v_keys_523_);
v___x_527_ = lean_nat_dec_lt(v_i_524_, v___x_526_);
if (v___x_527_ == 0)
{
lean_dec(v_i_524_);
return v___x_527_;
}
else
{
lean_object* v_k_x27_528_; uint8_t v___x_529_; 
v_k_x27_528_ = lean_array_fget_borrowed(v_keys_523_, v_i_524_);
v___x_529_ = lean_expr_eqv(v_k_525_, v_k_x27_528_);
if (v___x_529_ == 0)
{
lean_object* v___x_530_; lean_object* v___x_531_; 
v___x_530_ = lean_unsigned_to_nat(1u);
v___x_531_ = lean_nat_add(v_i_524_, v___x_530_);
lean_dec(v_i_524_);
v_i_524_ = v___x_531_;
goto _start;
}
else
{
lean_dec(v_i_524_);
return v___x_527_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_keys_533_, lean_object* v_i_534_, lean_object* v_k_535_){
_start:
{
uint8_t v_res_536_; lean_object* v_r_537_; 
v_res_536_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg(v_keys_533_, v_i_534_, v_k_535_);
lean_dec_ref(v_k_535_);
lean_dec_ref(v_keys_533_);
v_r_537_ = lean_box(v_res_536_);
return v_r_537_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg(lean_object* v_x_538_, size_t v_x_539_, lean_object* v_x_540_){
_start:
{
if (lean_obj_tag(v_x_538_) == 0)
{
lean_object* v_es_541_; lean_object* v___x_542_; size_t v___x_543_; size_t v___x_544_; lean_object* v_j_545_; lean_object* v___x_546_; 
v_es_541_ = lean_ctor_get(v_x_538_, 0);
v___x_542_ = lean_box(2);
v___x_543_ = ((size_t)31ULL);
v___x_544_ = lean_usize_land(v_x_539_, v___x_543_);
v_j_545_ = lean_usize_to_nat(v___x_544_);
v___x_546_ = lean_array_get_borrowed(v___x_542_, v_es_541_, v_j_545_);
lean_dec(v_j_545_);
switch(lean_obj_tag(v___x_546_))
{
case 0:
{
lean_object* v_key_547_; uint8_t v___x_548_; 
v_key_547_ = lean_ctor_get(v___x_546_, 0);
v___x_548_ = lean_expr_eqv(v_x_540_, v_key_547_);
return v___x_548_;
}
case 1:
{
lean_object* v_node_549_; size_t v___x_550_; size_t v___x_551_; 
v_node_549_ = lean_ctor_get(v___x_546_, 0);
v___x_550_ = ((size_t)5ULL);
v___x_551_ = lean_usize_shift_right(v_x_539_, v___x_550_);
v_x_538_ = v_node_549_;
v_x_539_ = v___x_551_;
goto _start;
}
default: 
{
uint8_t v___x_553_; 
v___x_553_ = 0;
return v___x_553_;
}
}
}
else
{
lean_object* v_ks_554_; lean_object* v___x_555_; uint8_t v___x_556_; 
v_ks_554_ = lean_ctor_get(v_x_538_, 0);
v___x_555_ = lean_unsigned_to_nat(0u);
v___x_556_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg(v_ks_554_, v___x_555_, v_x_540_);
return v___x_556_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg___boxed(lean_object* v_x_557_, lean_object* v_x_558_, lean_object* v_x_559_){
_start:
{
size_t v_x_11885__boxed_560_; uint8_t v_res_561_; lean_object* v_r_562_; 
v_x_11885__boxed_560_ = lean_unbox_usize(v_x_558_);
lean_dec(v_x_558_);
v_res_561_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg(v_x_557_, v_x_11885__boxed_560_, v_x_559_);
lean_dec_ref(v_x_559_);
lean_dec_ref(v_x_557_);
v_r_562_ = lean_box(v_res_561_);
return v_r_562_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(lean_object* v_x_563_, lean_object* v_x_564_){
_start:
{
uint64_t v___x_565_; size_t v___x_566_; uint8_t v___x_567_; 
v___x_565_ = l_Lean_Expr_hash(v_x_564_);
v___x_566_ = lean_uint64_to_usize(v___x_565_);
v___x_567_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg(v_x_563_, v___x_566_, v_x_564_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg___boxed(lean_object* v_x_568_, lean_object* v_x_569_){
_start:
{
uint8_t v_res_570_; lean_object* v_r_571_; 
v_res_570_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(v_x_568_, v_x_569_);
lean_dec_ref(v_x_569_);
lean_dec_ref(v_x_568_);
v_r_571_ = lean_box(v_res_570_);
return v_r_571_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2(lean_object* v___x_572_, lean_object* v_as_573_, size_t v_i_574_, size_t v_stop_575_){
_start:
{
uint8_t v___x_576_; 
v___x_576_ = lean_usize_dec_eq(v_i_574_, v_stop_575_);
if (v___x_576_ == 0)
{
lean_object* v___x_577_; uint8_t v___x_578_; 
v___x_577_ = lean_array_uget_borrowed(v_as_573_, v_i_574_);
v___x_578_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(v___x_572_, v___x_577_);
if (v___x_578_ == 0)
{
size_t v___x_579_; size_t v___x_580_; 
v___x_579_ = ((size_t)1ULL);
v___x_580_ = lean_usize_add(v_i_574_, v___x_579_);
v_i_574_ = v___x_580_;
goto _start;
}
else
{
return v___x_578_;
}
}
else
{
uint8_t v___x_582_; 
v___x_582_ = 0;
return v___x_582_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2___boxed(lean_object* v___x_583_, lean_object* v_as_584_, lean_object* v_i_585_, lean_object* v_stop_586_){
_start:
{
size_t v_i_boxed_587_; size_t v_stop_boxed_588_; uint8_t v_res_589_; lean_object* v_r_590_; 
v_i_boxed_587_ = lean_unbox_usize(v_i_585_);
lean_dec(v_i_585_);
v_stop_boxed_588_ = lean_unbox_usize(v_stop_586_);
lean_dec(v_stop_586_);
v_res_589_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2(v___x_583_, v_as_584_, v_i_boxed_587_, v_stop_boxed_588_);
lean_dec_ref(v_as_584_);
lean_dec_ref(v___x_583_);
v_r_590_ = lean_box(v_res_589_);
return v_r_590_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0(lean_object* v___x_594_, lean_object* v_as_595_, size_t v_sz_596_, size_t v_i_597_, lean_object* v_b_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_){
_start:
{
uint8_t v___x_610_; 
v___x_610_ = lean_usize_dec_lt(v_i_597_, v_sz_596_);
if (v___x_610_ == 0)
{
lean_object* v___x_611_; 
lean_dec_ref(v___x_594_);
v___x_611_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_611_, 0, v_b_598_);
return v___x_611_;
}
else
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v_a_614_; lean_object* v___x_615_; 
lean_dec_ref(v_b_598_);
v___x_612_ = lean_box(0);
v___x_613_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___closed__0));
v_a_614_ = lean_array_uget_borrowed(v_as_595_, v_i_597_);
lean_inc(v_a_614_);
v___x_615_ = l_Lean_Meta_Grind_Relevance_isRelevantAtom(v_a_614_, v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_);
if (lean_obj_tag(v___x_615_) == 0)
{
lean_object* v_a_616_; lean_object* v___x_618_; uint8_t v_isShared_619_; uint8_t v_isSharedCheck_631_; 
v_a_616_ = lean_ctor_get(v___x_615_, 0);
v_isSharedCheck_631_ = !lean_is_exclusive(v___x_615_);
if (v_isSharedCheck_631_ == 0)
{
v___x_618_ = v___x_615_;
v_isShared_619_ = v_isSharedCheck_631_;
goto v_resetjp_617_;
}
else
{
lean_inc(v_a_616_);
lean_dec(v___x_615_);
v___x_618_ = lean_box(0);
v_isShared_619_ = v_isSharedCheck_631_;
goto v_resetjp_617_;
}
v_resetjp_617_:
{
uint8_t v___x_620_; 
v___x_620_ = lean_unbox(v_a_616_);
lean_dec(v_a_616_);
if (v___x_620_ == 0)
{
size_t v___x_621_; size_t v___x_622_; 
lean_del_object(v___x_618_);
v___x_621_ = ((size_t)1ULL);
v___x_622_ = lean_usize_add(v_i_597_, v___x_621_);
v_i_597_ = v___x_622_;
v_b_598_ = v___x_613_;
goto _start;
}
else
{
lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_629_; 
v___x_624_ = lean_box(v___x_610_);
v___x_625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_625_, 0, v___x_624_);
lean_ctor_set(v___x_625_, 1, v___x_594_);
v___x_626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_626_, 0, v___x_625_);
v___x_627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_627_, 0, v___x_626_);
lean_ctor_set(v___x_627_, 1, v___x_612_);
if (v_isShared_619_ == 0)
{
lean_ctor_set(v___x_618_, 0, v___x_627_);
v___x_629_ = v___x_618_;
goto v_reusejp_628_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v___x_627_);
v___x_629_ = v_reuseFailAlloc_630_;
goto v_reusejp_628_;
}
v_reusejp_628_:
{
return v___x_629_;
}
}
}
}
else
{
lean_object* v_a_632_; lean_object* v___x_634_; uint8_t v_isShared_635_; uint8_t v_isSharedCheck_639_; 
lean_dec_ref(v___x_594_);
v_a_632_ = lean_ctor_get(v___x_615_, 0);
v_isSharedCheck_639_ = !lean_is_exclusive(v___x_615_);
if (v_isSharedCheck_639_ == 0)
{
v___x_634_ = v___x_615_;
v_isShared_635_ = v_isSharedCheck_639_;
goto v_resetjp_633_;
}
else
{
lean_inc(v_a_632_);
lean_dec(v___x_615_);
v___x_634_ = lean_box(0);
v_isShared_635_ = v_isSharedCheck_639_;
goto v_resetjp_633_;
}
v_resetjp_633_:
{
lean_object* v___x_637_; 
if (v_isShared_635_ == 0)
{
v___x_637_ = v___x_634_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v_a_632_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___boxed(lean_object* v___x_640_, lean_object* v_as_641_, lean_object* v_sz_642_, lean_object* v_i_643_, lean_object* v_b_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_){
_start:
{
size_t v_sz_boxed_656_; size_t v_i_boxed_657_; lean_object* v_res_658_; 
v_sz_boxed_656_ = lean_unbox_usize(v_sz_642_);
lean_dec(v_sz_642_);
v_i_boxed_657_ = lean_unbox_usize(v_i_643_);
lean_dec(v_i_643_);
v_res_658_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0(v___x_640_, v_as_641_, v_sz_boxed_656_, v_i_boxed_657_, v_b_644_, v___y_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_, v___y_654_);
lean_dec(v___y_654_);
lean_dec_ref(v___y_653_);
lean_dec(v___y_652_);
lean_dec_ref(v___y_651_);
lean_dec(v___y_650_);
lean_dec_ref(v___y_649_);
lean_dec(v___y_648_);
lean_dec_ref(v___y_647_);
lean_dec(v___y_646_);
lean_dec(v___y_645_);
lean_dec_ref(v_as_641_);
return v_res_658_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_checkFact(lean_object* v_prop_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_){
_start:
{
lean_object* v___y_672_; uint8_t v___y_673_; lean_object* v___x_708_; 
v___x_708_ = l_Lean_Meta_Grind_getConfig___redArg(v_a_662_);
if (lean_obj_tag(v___x_708_) == 0)
{
lean_object* v_a_709_; lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_752_; 
v_a_709_ = lean_ctor_get(v___x_708_, 0);
v_isSharedCheck_752_ = !lean_is_exclusive(v___x_708_);
if (v_isSharedCheck_752_ == 0)
{
v___x_711_ = v___x_708_;
v_isShared_712_ = v_isSharedCheck_752_;
goto v_resetjp_710_;
}
else
{
lean_inc(v_a_709_);
lean_dec(v___x_708_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_752_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
lean_object* v_ematch_713_; lean_object* v_genLocal_714_; lean_object* v___x_715_; uint8_t v___y_717_; uint8_t v___x_750_; 
v_ematch_713_ = lean_ctor_get(v_a_709_, 2);
lean_inc(v_ematch_713_);
v_genLocal_714_ = lean_ctor_get(v_a_709_, 4);
lean_inc(v_genLocal_714_);
lean_dec(v_a_709_);
v___x_715_ = lean_unsigned_to_nat(0u);
v___x_750_ = lean_nat_dec_lt(v___x_715_, v_ematch_713_);
lean_dec(v_ematch_713_);
if (v___x_750_ == 0)
{
lean_dec(v_genLocal_714_);
v___y_717_ = v___x_750_;
goto v___jp_716_;
}
else
{
uint8_t v___x_751_; 
v___x_751_ = lean_nat_dec_lt(v___x_715_, v_genLocal_714_);
lean_dec(v_genLocal_714_);
v___y_717_ = v___x_751_;
goto v___jp_716_;
}
v___jp_716_:
{
lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; uint8_t v___x_721_; uint8_t v___x_722_; 
v___x_718_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
v___x_719_ = l_Lean_Meta_Grind_Relevance_collectAtoms(v_prop_659_, v___y_717_, v___x_718_);
v___x_720_ = lean_array_get_size(v___x_719_);
v___x_721_ = lean_nat_dec_eq(v___x_720_, v___x_715_);
v___x_722_ = 1;
if (v___x_721_ == 0)
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; uint8_t v___x_726_; 
v___x_723_ = lean_st_ref_get(v_a_660_);
v___x_724_ = l_Lean_Meta_Grind_Relevance_getSkippedKeys(v___x_719_);
v___x_725_ = lean_array_get_size(v___x_724_);
v___x_726_ = lean_nat_dec_lt(v___x_715_, v___x_725_);
if (v___x_726_ == 0)
{
lean_dec_ref(v___x_724_);
lean_dec(v___x_723_);
lean_del_object(v___x_711_);
v___y_672_ = v___x_719_;
v___y_673_ = v___x_726_;
goto v___jp_671_;
}
else
{
lean_object* v_toGoalState_727_; lean_object* v_relevance_728_; 
v_toGoalState_727_ = lean_ctor_get(v___x_723_, 0);
lean_inc_ref(v_toGoalState_727_);
lean_dec(v___x_723_);
v_relevance_728_ = lean_ctor_get(v_toGoalState_727_, 21);
lean_inc_ref(v_relevance_728_);
lean_dec_ref(v_toGoalState_727_);
if (v___x_726_ == 0)
{
lean_dec_ref(v_relevance_728_);
lean_dec_ref(v___x_724_);
lean_del_object(v___x_711_);
v___y_672_ = v___x_719_;
v___y_673_ = v___x_726_;
goto v___jp_671_;
}
else
{
lean_object* v_keys_729_; lean_object* v___x_731_; uint8_t v_isShared_732_; uint8_t v_isSharedCheck_743_; 
v_keys_729_ = lean_ctor_get(v_relevance_728_, 0);
v_isSharedCheck_743_ = !lean_is_exclusive(v_relevance_728_);
if (v_isSharedCheck_743_ == 0)
{
lean_object* v_unused_744_; 
v_unused_744_ = lean_ctor_get(v_relevance_728_, 1);
lean_dec(v_unused_744_);
v___x_731_ = v_relevance_728_;
v_isShared_732_ = v_isSharedCheck_743_;
goto v_resetjp_730_;
}
else
{
lean_inc(v_keys_729_);
lean_dec(v_relevance_728_);
v___x_731_ = lean_box(0);
v_isShared_732_ = v_isSharedCheck_743_;
goto v_resetjp_730_;
}
v_resetjp_730_:
{
size_t v___x_733_; size_t v___x_734_; uint8_t v___x_735_; 
v___x_733_ = ((size_t)0ULL);
v___x_734_ = lean_usize_of_nat(v___x_725_);
v___x_735_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2(v_keys_729_, v___x_724_, v___x_733_, v___x_734_);
lean_dec_ref(v___x_724_);
lean_dec_ref(v_keys_729_);
if (v___x_735_ == 0)
{
lean_del_object(v___x_731_);
lean_del_object(v___x_711_);
v___y_672_ = v___x_719_;
v___y_673_ = v___x_735_;
goto v___jp_671_;
}
else
{
lean_object* v___x_736_; lean_object* v___x_738_; 
v___x_736_ = lean_box(v___x_722_);
if (v_isShared_732_ == 0)
{
lean_ctor_set(v___x_731_, 1, v___x_719_);
lean_ctor_set(v___x_731_, 0, v___x_736_);
v___x_738_ = v___x_731_;
goto v_reusejp_737_;
}
else
{
lean_object* v_reuseFailAlloc_742_; 
v_reuseFailAlloc_742_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_742_, 0, v___x_736_);
lean_ctor_set(v_reuseFailAlloc_742_, 1, v___x_719_);
v___x_738_ = v_reuseFailAlloc_742_;
goto v_reusejp_737_;
}
v_reusejp_737_:
{
lean_object* v___x_740_; 
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 0, v___x_738_);
v___x_740_ = v___x_711_;
goto v_reusejp_739_;
}
else
{
lean_object* v_reuseFailAlloc_741_; 
v_reuseFailAlloc_741_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_741_, 0, v___x_738_);
v___x_740_ = v_reuseFailAlloc_741_;
goto v_reusejp_739_;
}
v_reusejp_739_:
{
return v___x_740_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_748_; 
v___x_745_ = lean_box(v___x_722_);
v___x_746_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_746_, 0, v___x_745_);
lean_ctor_set(v___x_746_, 1, v___x_719_);
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 0, v___x_746_);
v___x_748_ = v___x_711_;
goto v_reusejp_747_;
}
else
{
lean_object* v_reuseFailAlloc_749_; 
v_reuseFailAlloc_749_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_749_, 0, v___x_746_);
v___x_748_ = v_reuseFailAlloc_749_;
goto v_reusejp_747_;
}
v_reusejp_747_:
{
return v___x_748_;
}
}
}
}
}
else
{
lean_object* v_a_753_; lean_object* v___x_755_; uint8_t v_isShared_756_; uint8_t v_isSharedCheck_760_; 
lean_dec_ref(v_prop_659_);
v_a_753_ = lean_ctor_get(v___x_708_, 0);
v_isSharedCheck_760_ = !lean_is_exclusive(v___x_708_);
if (v_isSharedCheck_760_ == 0)
{
v___x_755_ = v___x_708_;
v_isShared_756_ = v_isSharedCheck_760_;
goto v_resetjp_754_;
}
else
{
lean_inc(v_a_753_);
lean_dec(v___x_708_);
v___x_755_ = lean_box(0);
v_isShared_756_ = v_isSharedCheck_760_;
goto v_resetjp_754_;
}
v_resetjp_754_:
{
lean_object* v___x_758_; 
if (v_isShared_756_ == 0)
{
v___x_758_ = v___x_755_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v_a_753_);
v___x_758_ = v_reuseFailAlloc_759_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
return v___x_758_;
}
}
}
v___jp_671_:
{
lean_object* v___x_674_; size_t v_sz_675_; size_t v___x_676_; lean_object* v___x_677_; 
v___x_674_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___closed__0));
v_sz_675_ = lean_array_size(v___y_672_);
v___x_676_ = ((size_t)0ULL);
lean_inc_ref(v___y_672_);
v___x_677_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0(v___y_672_, v___y_672_, v_sz_675_, v___x_676_, v___x_674_, v_a_660_, v_a_661_, v_a_662_, v_a_663_, v_a_664_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_);
if (lean_obj_tag(v___x_677_) == 0)
{
lean_object* v_a_678_; lean_object* v___x_680_; uint8_t v_isShared_681_; uint8_t v_isSharedCheck_699_; 
v_a_678_ = lean_ctor_get(v___x_677_, 0);
v_isSharedCheck_699_ = !lean_is_exclusive(v___x_677_);
if (v_isSharedCheck_699_ == 0)
{
v___x_680_ = v___x_677_;
v_isShared_681_ = v_isSharedCheck_699_;
goto v_resetjp_679_;
}
else
{
lean_inc(v_a_678_);
lean_dec(v___x_677_);
v___x_680_ = lean_box(0);
v_isShared_681_ = v_isSharedCheck_699_;
goto v_resetjp_679_;
}
v_resetjp_679_:
{
lean_object* v_fst_682_; lean_object* v___x_684_; uint8_t v_isShared_685_; uint8_t v_isSharedCheck_697_; 
v_fst_682_ = lean_ctor_get(v_a_678_, 0);
v_isSharedCheck_697_ = !lean_is_exclusive(v_a_678_);
if (v_isSharedCheck_697_ == 0)
{
lean_object* v_unused_698_; 
v_unused_698_ = lean_ctor_get(v_a_678_, 1);
lean_dec(v_unused_698_);
v___x_684_ = v_a_678_;
v_isShared_685_ = v_isSharedCheck_697_;
goto v_resetjp_683_;
}
else
{
lean_inc(v_fst_682_);
lean_dec(v_a_678_);
v___x_684_ = lean_box(0);
v_isShared_685_ = v_isSharedCheck_697_;
goto v_resetjp_683_;
}
v_resetjp_683_:
{
if (lean_obj_tag(v_fst_682_) == 0)
{
lean_object* v___x_686_; lean_object* v___x_688_; 
v___x_686_ = lean_box(v___y_673_);
if (v_isShared_685_ == 0)
{
lean_ctor_set(v___x_684_, 1, v___y_672_);
lean_ctor_set(v___x_684_, 0, v___x_686_);
v___x_688_ = v___x_684_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v___x_686_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v___y_672_);
v___x_688_ = v_reuseFailAlloc_692_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
lean_object* v___x_690_; 
if (v_isShared_681_ == 0)
{
lean_ctor_set(v___x_680_, 0, v___x_688_);
v___x_690_ = v___x_680_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v___x_688_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
}
else
{
lean_object* v_val_693_; lean_object* v___x_695_; 
lean_del_object(v___x_684_);
lean_dec_ref(v___y_672_);
v_val_693_ = lean_ctor_get(v_fst_682_, 0);
lean_inc(v_val_693_);
lean_dec_ref_known(v_fst_682_, 1);
if (v_isShared_681_ == 0)
{
lean_ctor_set(v___x_680_, 0, v_val_693_);
v___x_695_ = v___x_680_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v_val_693_);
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
else
{
lean_object* v_a_700_; lean_object* v___x_702_; uint8_t v_isShared_703_; uint8_t v_isSharedCheck_707_; 
lean_dec_ref(v___y_672_);
v_a_700_ = lean_ctor_get(v___x_677_, 0);
v_isSharedCheck_707_ = !lean_is_exclusive(v___x_677_);
if (v_isSharedCheck_707_ == 0)
{
v___x_702_ = v___x_677_;
v_isShared_703_ = v_isSharedCheck_707_;
goto v_resetjp_701_;
}
else
{
lean_inc(v_a_700_);
lean_dec(v___x_677_);
v___x_702_ = lean_box(0);
v_isShared_703_ = v_isSharedCheck_707_;
goto v_resetjp_701_;
}
v_resetjp_701_:
{
lean_object* v___x_705_; 
if (v_isShared_703_ == 0)
{
v___x_705_ = v___x_702_;
goto v_reusejp_704_;
}
else
{
lean_object* v_reuseFailAlloc_706_; 
v_reuseFailAlloc_706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_706_, 0, v_a_700_);
v___x_705_ = v_reuseFailAlloc_706_;
goto v_reusejp_704_;
}
v_reusejp_704_:
{
return v___x_705_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_checkFact___boxed(lean_object* v_prop_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_){
_start:
{
lean_object* v_res_773_; 
v_res_773_ = l_Lean_Meta_Grind_Relevance_checkFact(v_prop_761_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_);
lean_dec(v_a_771_);
lean_dec_ref(v_a_770_);
lean_dec(v_a_769_);
lean_dec_ref(v_a_768_);
lean_dec(v_a_767_);
lean_dec_ref(v_a_766_);
lean_dec(v_a_765_);
lean_dec_ref(v_a_764_);
lean_dec(v_a_763_);
lean_dec(v_a_762_);
return v_res_773_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1(lean_object* v_00_u03b2_774_, lean_object* v_x_775_, lean_object* v_x_776_){
_start:
{
uint8_t v___x_777_; 
v___x_777_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(v_x_775_, v_x_776_);
return v___x_777_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___boxed(lean_object* v_00_u03b2_778_, lean_object* v_x_779_, lean_object* v_x_780_){
_start:
{
uint8_t v_res_781_; lean_object* v_r_782_; 
v_res_781_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1(v_00_u03b2_778_, v_x_779_, v_x_780_);
lean_dec_ref(v_x_780_);
lean_dec_ref(v_x_779_);
v_r_782_ = lean_box(v_res_781_);
return v_r_782_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1(lean_object* v_00_u03b2_783_, lean_object* v_x_784_, size_t v_x_785_, lean_object* v_x_786_){
_start:
{
uint8_t v___x_787_; 
v___x_787_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg(v_x_784_, v_x_785_, v_x_786_);
return v___x_787_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___boxed(lean_object* v_00_u03b2_788_, lean_object* v_x_789_, lean_object* v_x_790_, lean_object* v_x_791_){
_start:
{
size_t v_x_12242__boxed_792_; uint8_t v_res_793_; lean_object* v_r_794_; 
v_x_12242__boxed_792_ = lean_unbox_usize(v_x_790_);
lean_dec(v_x_790_);
v_res_793_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1(v_00_u03b2_788_, v_x_789_, v_x_12242__boxed_792_, v_x_791_);
lean_dec_ref(v_x_791_);
lean_dec_ref(v_x_789_);
v_r_794_ = lean_box(v_res_793_);
return v_r_794_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_795_, lean_object* v_keys_796_, lean_object* v_vals_797_, lean_object* v_heq_798_, lean_object* v_i_799_, lean_object* v_k_800_){
_start:
{
uint8_t v___x_801_; 
v___x_801_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg(v_keys_796_, v_i_799_, v_k_800_);
return v___x_801_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_802_, lean_object* v_keys_803_, lean_object* v_vals_804_, lean_object* v_heq_805_, lean_object* v_i_806_, lean_object* v_k_807_){
_start:
{
uint8_t v_res_808_; lean_object* v_r_809_; 
v_res_808_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2(v_00_u03b2_802_, v_keys_803_, v_vals_804_, v_heq_805_, v_i_806_, v_k_807_);
lean_dec_ref(v_k_807_);
lean_dec_ref(v_vals_804_);
lean_dec_ref(v_keys_803_);
v_r_809_ = lean_box(v_res_808_);
return v_r_809_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1_spec__10___redArg(lean_object* v_x_810_, lean_object* v_x_811_, lean_object* v_x_812_, lean_object* v_x_813_){
_start:
{
lean_object* v_ks_814_; lean_object* v_vs_815_; lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_839_; 
v_ks_814_ = lean_ctor_get(v_x_810_, 0);
v_vs_815_ = lean_ctor_get(v_x_810_, 1);
v_isSharedCheck_839_ = !lean_is_exclusive(v_x_810_);
if (v_isSharedCheck_839_ == 0)
{
v___x_817_ = v_x_810_;
v_isShared_818_ = v_isSharedCheck_839_;
goto v_resetjp_816_;
}
else
{
lean_inc(v_vs_815_);
lean_inc(v_ks_814_);
lean_dec(v_x_810_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_839_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v___x_819_; uint8_t v___x_820_; 
v___x_819_ = lean_array_get_size(v_ks_814_);
v___x_820_ = lean_nat_dec_lt(v_x_811_, v___x_819_);
if (v___x_820_ == 0)
{
lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_824_; 
lean_dec(v_x_811_);
v___x_821_ = lean_array_push(v_ks_814_, v_x_812_);
v___x_822_ = lean_array_push(v_vs_815_, v_x_813_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_822_);
lean_ctor_set(v___x_817_, 0, v___x_821_);
v___x_824_ = v___x_817_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v___x_821_);
lean_ctor_set(v_reuseFailAlloc_825_, 1, v___x_822_);
v___x_824_ = v_reuseFailAlloc_825_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
return v___x_824_;
}
}
else
{
lean_object* v_k_x27_826_; uint8_t v___x_827_; 
v_k_x27_826_ = lean_array_fget_borrowed(v_ks_814_, v_x_811_);
v___x_827_ = lean_expr_eqv(v_x_812_, v_k_x27_826_);
if (v___x_827_ == 0)
{
lean_object* v___x_829_; 
if (v_isShared_818_ == 0)
{
v___x_829_ = v___x_817_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_833_; 
v_reuseFailAlloc_833_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_833_, 0, v_ks_814_);
lean_ctor_set(v_reuseFailAlloc_833_, 1, v_vs_815_);
v___x_829_ = v_reuseFailAlloc_833_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
lean_object* v___x_830_; lean_object* v___x_831_; 
v___x_830_ = lean_unsigned_to_nat(1u);
v___x_831_ = lean_nat_add(v_x_811_, v___x_830_);
lean_dec(v_x_811_);
v_x_810_ = v___x_829_;
v_x_811_ = v___x_831_;
goto _start;
}
}
else
{
lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_837_; 
v___x_834_ = lean_array_fset(v_ks_814_, v_x_811_, v_x_812_);
v___x_835_ = lean_array_fset(v_vs_815_, v_x_811_, v_x_813_);
lean_dec(v_x_811_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 1, v___x_835_);
lean_ctor_set(v___x_817_, 0, v___x_834_);
v___x_837_ = v___x_817_;
goto v_reusejp_836_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v___x_834_);
lean_ctor_set(v_reuseFailAlloc_838_, 1, v___x_835_);
v___x_837_ = v_reuseFailAlloc_838_;
goto v_reusejp_836_;
}
v_reusejp_836_:
{
return v___x_837_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1___redArg(lean_object* v_n_840_, lean_object* v_k_841_, lean_object* v_v_842_){
_start:
{
lean_object* v___x_843_; lean_object* v___x_844_; 
v___x_843_ = lean_unsigned_to_nat(0u);
v___x_844_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1_spec__10___redArg(v_n_840_, v___x_843_, v_k_841_, v_v_842_);
return v___x_844_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_845_; 
v___x_845_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_845_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(lean_object* v_x_846_, size_t v_x_847_, size_t v_x_848_, lean_object* v_x_849_, lean_object* v_x_850_){
_start:
{
if (lean_obj_tag(v_x_846_) == 0)
{
lean_object* v_es_851_; size_t v___x_852_; size_t v___x_853_; lean_object* v_j_854_; lean_object* v___x_855_; uint8_t v___x_856_; 
v_es_851_ = lean_ctor_get(v_x_846_, 0);
v___x_852_ = ((size_t)31ULL);
v___x_853_ = lean_usize_land(v_x_847_, v___x_852_);
v_j_854_ = lean_usize_to_nat(v___x_853_);
v___x_855_ = lean_array_get_size(v_es_851_);
v___x_856_ = lean_nat_dec_lt(v_j_854_, v___x_855_);
if (v___x_856_ == 0)
{
lean_dec(v_j_854_);
lean_dec(v_x_850_);
lean_dec_ref(v_x_849_);
return v_x_846_;
}
else
{
lean_object* v___x_858_; uint8_t v_isShared_859_; uint8_t v_isSharedCheck_895_; 
lean_inc_ref(v_es_851_);
v_isSharedCheck_895_ = !lean_is_exclusive(v_x_846_);
if (v_isSharedCheck_895_ == 0)
{
lean_object* v_unused_896_; 
v_unused_896_ = lean_ctor_get(v_x_846_, 0);
lean_dec(v_unused_896_);
v___x_858_ = v_x_846_;
v_isShared_859_ = v_isSharedCheck_895_;
goto v_resetjp_857_;
}
else
{
lean_dec(v_x_846_);
v___x_858_ = lean_box(0);
v_isShared_859_ = v_isSharedCheck_895_;
goto v_resetjp_857_;
}
v_resetjp_857_:
{
lean_object* v_v_860_; lean_object* v___x_861_; lean_object* v_xs_x27_862_; lean_object* v___y_864_; 
v_v_860_ = lean_array_fget(v_es_851_, v_j_854_);
v___x_861_ = lean_box(0);
v_xs_x27_862_ = lean_array_fset(v_es_851_, v_j_854_, v___x_861_);
switch(lean_obj_tag(v_v_860_))
{
case 0:
{
lean_object* v_key_869_; lean_object* v_val_870_; lean_object* v___x_872_; uint8_t v_isShared_873_; uint8_t v_isSharedCheck_880_; 
v_key_869_ = lean_ctor_get(v_v_860_, 0);
v_val_870_ = lean_ctor_get(v_v_860_, 1);
v_isSharedCheck_880_ = !lean_is_exclusive(v_v_860_);
if (v_isSharedCheck_880_ == 0)
{
v___x_872_ = v_v_860_;
v_isShared_873_ = v_isSharedCheck_880_;
goto v_resetjp_871_;
}
else
{
lean_inc(v_val_870_);
lean_inc(v_key_869_);
lean_dec(v_v_860_);
v___x_872_ = lean_box(0);
v_isShared_873_ = v_isSharedCheck_880_;
goto v_resetjp_871_;
}
v_resetjp_871_:
{
uint8_t v___x_874_; 
v___x_874_ = lean_expr_eqv(v_x_849_, v_key_869_);
if (v___x_874_ == 0)
{
lean_object* v___x_875_; lean_object* v___x_876_; 
lean_del_object(v___x_872_);
v___x_875_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_869_, v_val_870_, v_x_849_, v_x_850_);
v___x_876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_876_, 0, v___x_875_);
v___y_864_ = v___x_876_;
goto v___jp_863_;
}
else
{
lean_object* v___x_878_; 
lean_dec(v_val_870_);
lean_dec(v_key_869_);
if (v_isShared_873_ == 0)
{
lean_ctor_set(v___x_872_, 1, v_x_850_);
lean_ctor_set(v___x_872_, 0, v_x_849_);
v___x_878_ = v___x_872_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_x_849_);
lean_ctor_set(v_reuseFailAlloc_879_, 1, v_x_850_);
v___x_878_ = v_reuseFailAlloc_879_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
v___y_864_ = v___x_878_;
goto v___jp_863_;
}
}
}
}
case 1:
{
lean_object* v_node_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_893_; 
v_node_881_ = lean_ctor_get(v_v_860_, 0);
v_isSharedCheck_893_ = !lean_is_exclusive(v_v_860_);
if (v_isSharedCheck_893_ == 0)
{
v___x_883_ = v_v_860_;
v_isShared_884_ = v_isSharedCheck_893_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_node_881_);
lean_dec(v_v_860_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_893_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
size_t v___x_885_; size_t v___x_886_; size_t v___x_887_; size_t v___x_888_; lean_object* v___x_889_; lean_object* v___x_891_; 
v___x_885_ = ((size_t)5ULL);
v___x_886_ = lean_usize_shift_right(v_x_847_, v___x_885_);
v___x_887_ = ((size_t)1ULL);
v___x_888_ = lean_usize_add(v_x_848_, v___x_887_);
v___x_889_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(v_node_881_, v___x_886_, v___x_888_, v_x_849_, v_x_850_);
if (v_isShared_884_ == 0)
{
lean_ctor_set(v___x_883_, 0, v___x_889_);
v___x_891_ = v___x_883_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v___x_889_);
v___x_891_ = v_reuseFailAlloc_892_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
v___y_864_ = v___x_891_;
goto v___jp_863_;
}
}
}
default: 
{
lean_object* v___x_894_; 
v___x_894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_894_, 0, v_x_849_);
lean_ctor_set(v___x_894_, 1, v_x_850_);
v___y_864_ = v___x_894_;
goto v___jp_863_;
}
}
v___jp_863_:
{
lean_object* v___x_865_; lean_object* v___x_867_; 
v___x_865_ = lean_array_fset(v_xs_x27_862_, v_j_854_, v___y_864_);
lean_dec(v_j_854_);
if (v_isShared_859_ == 0)
{
lean_ctor_set(v___x_858_, 0, v___x_865_);
v___x_867_ = v___x_858_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v___x_865_);
v___x_867_ = v_reuseFailAlloc_868_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
return v___x_867_;
}
}
}
}
}
else
{
lean_object* v_ks_897_; lean_object* v_vs_898_; lean_object* v___x_900_; uint8_t v_isShared_901_; uint8_t v_isSharedCheck_916_; 
v_ks_897_ = lean_ctor_get(v_x_846_, 0);
v_vs_898_ = lean_ctor_get(v_x_846_, 1);
v_isSharedCheck_916_ = !lean_is_exclusive(v_x_846_);
if (v_isSharedCheck_916_ == 0)
{
v___x_900_ = v_x_846_;
v_isShared_901_ = v_isSharedCheck_916_;
goto v_resetjp_899_;
}
else
{
lean_inc(v_vs_898_);
lean_inc(v_ks_897_);
lean_dec(v_x_846_);
v___x_900_ = lean_box(0);
v_isShared_901_ = v_isSharedCheck_916_;
goto v_resetjp_899_;
}
v_resetjp_899_:
{
lean_object* v___x_903_; 
if (v_isShared_901_ == 0)
{
v___x_903_ = v___x_900_;
goto v_reusejp_902_;
}
else
{
lean_object* v_reuseFailAlloc_915_; 
v_reuseFailAlloc_915_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_915_, 0, v_ks_897_);
lean_ctor_set(v_reuseFailAlloc_915_, 1, v_vs_898_);
v___x_903_ = v_reuseFailAlloc_915_;
goto v_reusejp_902_;
}
v_reusejp_902_:
{
lean_object* v_newNode_904_; size_t v___x_905_; uint8_t v___x_906_; 
v_newNode_904_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1___redArg(v___x_903_, v_x_849_, v_x_850_);
v___x_905_ = ((size_t)7ULL);
v___x_906_ = lean_usize_dec_le(v___x_905_, v_x_848_);
if (v___x_906_ == 0)
{
lean_object* v___x_907_; lean_object* v___x_908_; uint8_t v___x_909_; 
v___x_907_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_904_);
v___x_908_ = lean_unsigned_to_nat(4u);
v___x_909_ = lean_nat_dec_lt(v___x_907_, v___x_908_);
lean_dec(v___x_907_);
if (v___x_909_ == 0)
{
lean_object* v_ks_910_; lean_object* v_vs_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; 
v_ks_910_ = lean_ctor_get(v_newNode_904_, 0);
lean_inc_ref(v_ks_910_);
v_vs_911_ = lean_ctor_get(v_newNode_904_, 1);
lean_inc_ref(v_vs_911_);
lean_dec_ref(v_newNode_904_);
v___x_912_ = lean_unsigned_to_nat(0u);
v___x_913_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___closed__0);
v___x_914_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg(v_x_848_, v_ks_910_, v_vs_911_, v___x_912_, v___x_913_);
lean_dec_ref(v_vs_911_);
lean_dec_ref(v_ks_910_);
return v___x_914_;
}
else
{
return v_newNode_904_;
}
}
else
{
return v_newNode_904_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg(size_t v_depth_917_, lean_object* v_keys_918_, lean_object* v_vals_919_, lean_object* v_i_920_, lean_object* v_entries_921_){
_start:
{
lean_object* v___x_922_; uint8_t v___x_923_; 
v___x_922_ = lean_array_get_size(v_keys_918_);
v___x_923_ = lean_nat_dec_lt(v_i_920_, v___x_922_);
if (v___x_923_ == 0)
{
lean_dec(v_i_920_);
return v_entries_921_;
}
else
{
lean_object* v_k_924_; lean_object* v_v_925_; uint64_t v___x_926_; size_t v_h_927_; size_t v___x_928_; lean_object* v___x_929_; size_t v___x_930_; size_t v___x_931_; size_t v___x_932_; size_t v_h_933_; lean_object* v___x_934_; lean_object* v___x_935_; 
v_k_924_ = lean_array_fget_borrowed(v_keys_918_, v_i_920_);
v_v_925_ = lean_array_fget_borrowed(v_vals_919_, v_i_920_);
v___x_926_ = l_Lean_Expr_hash(v_k_924_);
v_h_927_ = lean_uint64_to_usize(v___x_926_);
v___x_928_ = ((size_t)5ULL);
v___x_929_ = lean_unsigned_to_nat(1u);
v___x_930_ = ((size_t)1ULL);
v___x_931_ = lean_usize_sub(v_depth_917_, v___x_930_);
v___x_932_ = lean_usize_mul(v___x_928_, v___x_931_);
v_h_933_ = lean_usize_shift_right(v_h_927_, v___x_932_);
v___x_934_ = lean_nat_add(v_i_920_, v___x_929_);
lean_dec(v_i_920_);
lean_inc(v_v_925_);
lean_inc(v_k_924_);
v___x_935_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(v_entries_921_, v_h_933_, v_depth_917_, v_k_924_, v_v_925_);
v_i_920_ = v___x_934_;
v_entries_921_ = v___x_935_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_937_, lean_object* v_keys_938_, lean_object* v_vals_939_, lean_object* v_i_940_, lean_object* v_entries_941_){
_start:
{
size_t v_depth_boxed_942_; lean_object* v_res_943_; 
v_depth_boxed_942_ = lean_unbox_usize(v_depth_937_);
lean_dec(v_depth_937_);
v_res_943_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg(v_depth_boxed_942_, v_keys_938_, v_vals_939_, v_i_940_, v_entries_941_);
lean_dec_ref(v_vals_939_);
lean_dec_ref(v_keys_938_);
return v_res_943_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___boxed(lean_object* v_x_944_, lean_object* v_x_945_, lean_object* v_x_946_, lean_object* v_x_947_, lean_object* v_x_948_){
_start:
{
size_t v_x_32627__boxed_949_; size_t v_x_32628__boxed_950_; lean_object* v_res_951_; 
v_x_32627__boxed_949_ = lean_unbox_usize(v_x_945_);
lean_dec(v_x_945_);
v_x_32628__boxed_950_ = lean_unbox_usize(v_x_946_);
lean_dec(v_x_946_);
v_res_951_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(v_x_944_, v_x_32627__boxed_949_, v_x_32628__boxed_950_, v_x_947_, v_x_948_);
return v_res_951_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0___redArg(lean_object* v_x_952_, lean_object* v_x_953_, lean_object* v_x_954_){
_start:
{
uint64_t v___x_955_; size_t v___x_956_; size_t v___x_957_; lean_object* v___x_958_; 
v___x_955_ = l_Lean_Expr_hash(v_x_953_);
v___x_956_ = lean_uint64_to_usize(v___x_955_);
v___x_957_ = ((size_t)1ULL);
v___x_958_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(v_x_952_, v___x_956_, v___x_957_, v_x_953_, v_x_954_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__6(lean_object* v_as_959_, size_t v_i_960_, size_t v_stop_961_, lean_object* v_b_962_){
_start:
{
uint8_t v___x_963_; 
v___x_963_ = lean_usize_dec_eq(v_i_960_, v_stop_961_);
if (v___x_963_ == 0)
{
lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; size_t v___x_967_; size_t v___x_968_; 
v___x_964_ = lean_array_uget_borrowed(v_as_959_, v_i_960_);
v___x_965_ = lean_box(0);
lean_inc(v___x_964_);
v___x_966_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0___redArg(v_b_962_, v___x_964_, v___x_965_);
v___x_967_ = ((size_t)1ULL);
v___x_968_ = lean_usize_add(v_i_960_, v___x_967_);
v_i_960_ = v___x_968_;
v_b_962_ = v___x_966_;
goto _start;
}
else
{
return v_b_962_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__6___boxed(lean_object* v_as_970_, lean_object* v_i_971_, lean_object* v_stop_972_, lean_object* v_b_973_){
_start:
{
size_t v_i_boxed_974_; size_t v_stop_boxed_975_; lean_object* v_res_976_; 
v_i_boxed_974_ = lean_unbox_usize(v_i_971_);
lean_dec(v_i_971_);
v_stop_boxed_975_ = lean_unbox_usize(v_stop_972_);
lean_dec(v_stop_972_);
v_res_976_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__6(v_as_970_, v_i_boxed_974_, v_stop_boxed_975_, v_b_973_);
lean_dec_ref(v_as_970_);
return v_res_976_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1_spec__2(lean_object* v_a_977_, lean_object* v_as_978_, size_t v_i_979_, size_t v_stop_980_){
_start:
{
uint8_t v___x_981_; 
v___x_981_ = lean_usize_dec_eq(v_i_979_, v_stop_980_);
if (v___x_981_ == 0)
{
lean_object* v___x_982_; uint8_t v___x_983_; 
v___x_982_ = lean_array_uget_borrowed(v_as_978_, v_i_979_);
v___x_983_ = lean_expr_eqv(v_a_977_, v___x_982_);
if (v___x_983_ == 0)
{
size_t v___x_984_; size_t v___x_985_; 
v___x_984_ = ((size_t)1ULL);
v___x_985_ = lean_usize_add(v_i_979_, v___x_984_);
v_i_979_ = v___x_985_;
goto _start;
}
else
{
return v___x_983_;
}
}
else
{
uint8_t v___x_987_; 
v___x_987_ = 0;
return v___x_987_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1_spec__2___boxed(lean_object* v_a_988_, lean_object* v_as_989_, lean_object* v_i_990_, lean_object* v_stop_991_){
_start:
{
size_t v_i_boxed_992_; size_t v_stop_boxed_993_; uint8_t v_res_994_; lean_object* v_r_995_; 
v_i_boxed_992_ = lean_unbox_usize(v_i_990_);
lean_dec(v_i_990_);
v_stop_boxed_993_ = lean_unbox_usize(v_stop_991_);
lean_dec(v_stop_991_);
v_res_994_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1_spec__2(v_a_988_, v_as_989_, v_i_boxed_992_, v_stop_boxed_993_);
lean_dec_ref(v_as_989_);
lean_dec_ref(v_a_988_);
v_r_995_ = lean_box(v_res_994_);
return v_r_995_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1(lean_object* v_as_996_, lean_object* v_a_997_){
_start:
{
lean_object* v___x_998_; lean_object* v___x_999_; uint8_t v___x_1000_; 
v___x_998_ = lean_unsigned_to_nat(0u);
v___x_999_ = lean_array_get_size(v_as_996_);
v___x_1000_ = lean_nat_dec_lt(v___x_998_, v___x_999_);
if (v___x_1000_ == 0)
{
return v___x_1000_;
}
else
{
size_t v___x_1001_; size_t v___x_1002_; uint8_t v___x_1003_; 
v___x_1001_ = ((size_t)0ULL);
v___x_1002_ = lean_usize_of_nat(v___x_999_);
v___x_1003_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1_spec__2(v_a_997_, v_as_996_, v___x_1001_, v___x_1002_);
return v___x_1003_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1___boxed(lean_object* v_as_1004_, lean_object* v_a_1005_){
_start:
{
uint8_t v_res_1006_; lean_object* v_r_1007_; 
v_res_1006_ = l_Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1(v_as_1004_, v_a_1005_);
lean_dec_ref(v_a_1005_);
lean_dec_ref(v_as_1004_);
v_r_1007_ = lean_box(v_res_1006_);
return v_r_1007_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__2(lean_object* v___y_1008_, lean_object* v_as_1009_, size_t v_i_1010_, size_t v_stop_1011_){
_start:
{
uint8_t v___x_1012_; 
v___x_1012_ = lean_usize_dec_eq(v_i_1010_, v_stop_1011_);
if (v___x_1012_ == 0)
{
lean_object* v___x_1013_; uint8_t v___x_1014_; 
v___x_1013_ = lean_array_uget_borrowed(v_as_1009_, v_i_1010_);
v___x_1014_ = l_Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1(v___y_1008_, v___x_1013_);
if (v___x_1014_ == 0)
{
size_t v___x_1015_; size_t v___x_1016_; 
v___x_1015_ = ((size_t)1ULL);
v___x_1016_ = lean_usize_add(v_i_1010_, v___x_1015_);
v_i_1010_ = v___x_1016_;
goto _start;
}
else
{
return v___x_1014_;
}
}
else
{
uint8_t v___x_1018_; 
v___x_1018_ = 0;
return v___x_1018_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__2___boxed(lean_object* v___y_1019_, lean_object* v_as_1020_, lean_object* v_i_1021_, lean_object* v_stop_1022_){
_start:
{
size_t v_i_boxed_1023_; size_t v_stop_boxed_1024_; uint8_t v_res_1025_; lean_object* v_r_1026_; 
v_i_boxed_1023_ = lean_unbox_usize(v_i_1021_);
lean_dec(v_i_1021_);
v_stop_boxed_1024_ = lean_unbox_usize(v_stop_1022_);
lean_dec(v_stop_1022_);
v_res_1025_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__2(v___y_1019_, v_as_1020_, v_i_boxed_1023_, v_stop_boxed_1024_);
lean_dec_ref(v_as_1020_);
lean_dec_ref(v___y_1019_);
v_r_1026_ = lean_box(v_res_1025_);
return v_r_1026_;
}
}
LEAN_EXPORT lean_object* l_List_partition_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__3(lean_object* v___y_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_){
_start:
{
if (lean_obj_tag(v_a_1028_) == 0)
{
lean_object* v_fst_1030_; lean_object* v_snd_1031_; lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1040_; 
v_fst_1030_ = lean_ctor_get(v_a_1029_, 0);
v_snd_1031_ = lean_ctor_get(v_a_1029_, 1);
v_isSharedCheck_1040_ = !lean_is_exclusive(v_a_1029_);
if (v_isSharedCheck_1040_ == 0)
{
v___x_1033_ = v_a_1029_;
v_isShared_1034_ = v_isSharedCheck_1040_;
goto v_resetjp_1032_;
}
else
{
lean_inc(v_snd_1031_);
lean_inc(v_fst_1030_);
lean_dec(v_a_1029_);
v___x_1033_ = lean_box(0);
v_isShared_1034_ = v_isSharedCheck_1040_;
goto v_resetjp_1032_;
}
v_resetjp_1032_:
{
lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1038_; 
v___x_1035_ = l_List_reverse___redArg(v_fst_1030_);
v___x_1036_ = l_List_reverse___redArg(v_snd_1031_);
if (v_isShared_1034_ == 0)
{
lean_ctor_set(v___x_1033_, 1, v___x_1036_);
lean_ctor_set(v___x_1033_, 0, v___x_1035_);
v___x_1038_ = v___x_1033_;
goto v_reusejp_1037_;
}
else
{
lean_object* v_reuseFailAlloc_1039_; 
v_reuseFailAlloc_1039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1039_, 0, v___x_1035_);
lean_ctor_set(v_reuseFailAlloc_1039_, 1, v___x_1036_);
v___x_1038_ = v_reuseFailAlloc_1039_;
goto v_reusejp_1037_;
}
v_reusejp_1037_:
{
return v___x_1038_;
}
}
}
else
{
lean_object* v_head_1041_; lean_object* v_tail_1042_; lean_object* v___x_1044_; uint8_t v_isShared_1045_; uint8_t v_isSharedCheck_1070_; 
v_head_1041_ = lean_ctor_get(v_a_1028_, 0);
v_tail_1042_ = lean_ctor_get(v_a_1028_, 1);
v_isSharedCheck_1070_ = !lean_is_exclusive(v_a_1028_);
if (v_isSharedCheck_1070_ == 0)
{
v___x_1044_ = v_a_1028_;
v_isShared_1045_ = v_isSharedCheck_1070_;
goto v_resetjp_1043_;
}
else
{
lean_inc(v_tail_1042_);
lean_inc(v_head_1041_);
lean_dec(v_a_1028_);
v___x_1044_ = lean_box(0);
v_isShared_1045_ = v_isSharedCheck_1070_;
goto v_resetjp_1043_;
}
v_resetjp_1043_:
{
lean_object* v_fst_1046_; lean_object* v_snd_1047_; lean_object* v___x_1049_; uint8_t v_isShared_1050_; uint8_t v_isSharedCheck_1069_; 
v_fst_1046_ = lean_ctor_get(v_a_1029_, 0);
v_snd_1047_ = lean_ctor_get(v_a_1029_, 1);
v_isSharedCheck_1069_ = !lean_is_exclusive(v_a_1029_);
if (v_isSharedCheck_1069_ == 0)
{
v___x_1049_ = v_a_1029_;
v_isShared_1050_ = v_isSharedCheck_1069_;
goto v_resetjp_1048_;
}
else
{
lean_inc(v_snd_1047_);
lean_inc(v_fst_1046_);
lean_dec(v_a_1029_);
v___x_1049_ = lean_box(0);
v_isShared_1050_ = v_isSharedCheck_1069_;
goto v_resetjp_1048_;
}
v_resetjp_1048_:
{
lean_object* v_keys_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; uint8_t v___x_1062_; 
v_keys_1059_ = lean_ctor_get(v_head_1041_, 4);
v___x_1060_ = lean_unsigned_to_nat(0u);
v___x_1061_ = lean_array_get_size(v_keys_1059_);
v___x_1062_ = lean_nat_dec_lt(v___x_1060_, v___x_1061_);
if (v___x_1062_ == 0)
{
goto v___jp_1051_;
}
else
{
if (v___x_1062_ == 0)
{
goto v___jp_1051_;
}
else
{
size_t v___x_1063_; size_t v___x_1064_; uint8_t v___x_1065_; 
v___x_1063_ = ((size_t)0ULL);
v___x_1064_ = lean_usize_of_nat(v___x_1061_);
v___x_1065_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__2(v___y_1027_, v_keys_1059_, v___x_1063_, v___x_1064_);
if (v___x_1065_ == 0)
{
goto v___jp_1051_;
}
else
{
lean_object* v___x_1066_; lean_object* v___x_1067_; 
lean_del_object(v___x_1049_);
lean_del_object(v___x_1044_);
v___x_1066_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1066_, 0, v_head_1041_);
lean_ctor_set(v___x_1066_, 1, v_fst_1046_);
v___x_1067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1067_, 0, v___x_1066_);
lean_ctor_set(v___x_1067_, 1, v_snd_1047_);
v_a_1028_ = v_tail_1042_;
v_a_1029_ = v___x_1067_;
goto _start;
}
}
}
v___jp_1051_:
{
lean_object* v___x_1053_; 
if (v_isShared_1045_ == 0)
{
lean_ctor_set(v___x_1044_, 1, v_snd_1047_);
v___x_1053_ = v___x_1044_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1058_; 
v_reuseFailAlloc_1058_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1058_, 0, v_head_1041_);
lean_ctor_set(v_reuseFailAlloc_1058_, 1, v_snd_1047_);
v___x_1053_ = v_reuseFailAlloc_1058_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
lean_object* v___x_1055_; 
if (v_isShared_1050_ == 0)
{
lean_ctor_set(v___x_1049_, 1, v___x_1053_);
v___x_1055_ = v___x_1049_;
goto v_reusejp_1054_;
}
else
{
lean_object* v_reuseFailAlloc_1057_; 
v_reuseFailAlloc_1057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1057_, 0, v_fst_1046_);
lean_ctor_set(v_reuseFailAlloc_1057_, 1, v___x_1053_);
v___x_1055_ = v_reuseFailAlloc_1057_;
goto v_reusejp_1054_;
}
v_reusejp_1054_:
{
v_a_1028_ = v_tail_1042_;
v_a_1029_ = v___x_1055_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_partition_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__3___boxed(lean_object* v___y_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_){
_start:
{
lean_object* v_res_1074_; 
v_res_1074_ = l_List_partition_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__3(v___y_1071_, v_a_1072_, v_a_1073_);
lean_dec_ref(v___y_1071_);
return v_res_1074_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6(lean_object* v_msgData_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_){
_start:
{
lean_object* v___x_1081_; lean_object* v_env_1082_; uint8_t v___x_1083_; lean_object* v_env_1084_; lean_object* v___x_1085_; lean_object* v_toCold_1086_; lean_object* v_mctx_1087_; lean_object* v_lctx_1088_; lean_object* v_options_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; 
v___x_1081_ = lean_st_ref_get(v___y_1079_);
v_env_1082_ = lean_ctor_get(v___x_1081_, 0);
lean_inc_ref(v_env_1082_);
lean_dec(v___x_1081_);
v___x_1083_ = 0;
v_env_1084_ = l_Lean_Environment_setRecordingDeps(v_env_1082_, v___x_1083_);
v___x_1085_ = lean_st_ref_get(v___y_1077_);
v_toCold_1086_ = lean_ctor_get(v___y_1078_, 0);
v_mctx_1087_ = lean_ctor_get(v___x_1085_, 0);
lean_inc_ref(v_mctx_1087_);
lean_dec(v___x_1085_);
v_lctx_1088_ = lean_ctor_get(v___y_1076_, 2);
v_options_1089_ = lean_ctor_get(v_toCold_1086_, 2);
lean_inc_ref(v_options_1089_);
lean_inc_ref(v_lctx_1088_);
v___x_1090_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1090_, 0, v_env_1084_);
lean_ctor_set(v___x_1090_, 1, v_mctx_1087_);
lean_ctor_set(v___x_1090_, 2, v_lctx_1088_);
lean_ctor_set(v___x_1090_, 3, v_options_1089_);
v___x_1091_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1091_, 0, v___x_1090_);
lean_ctor_set(v___x_1091_, 1, v_msgData_1075_);
v___x_1092_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1092_, 0, v___x_1091_);
return v___x_1092_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6___boxed(lean_object* v_msgData_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
lean_object* v_res_1099_; 
v_res_1099_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6(v_msgData_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_);
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
return v_res_1099_;
}
}
static double _init_l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_1100_; double v___x_1101_; 
v___x_1100_ = lean_unsigned_to_nat(0u);
v___x_1101_ = lean_float_of_nat(v___x_1100_);
return v___x_1101_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(lean_object* v_cls_1105_, lean_object* v_msg_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_){
_start:
{
lean_object* v_ref_1112_; lean_object* v___x_1113_; lean_object* v_a_1114_; lean_object* v___x_1116_; uint8_t v_isShared_1117_; uint8_t v_isSharedCheck_1159_; 
v_ref_1112_ = lean_ctor_get(v___y_1109_, 2);
v___x_1113_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6(v_msg_1106_, v___y_1107_, v___y_1108_, v___y_1109_, v___y_1110_);
v_a_1114_ = lean_ctor_get(v___x_1113_, 0);
v_isSharedCheck_1159_ = !lean_is_exclusive(v___x_1113_);
if (v_isSharedCheck_1159_ == 0)
{
v___x_1116_ = v___x_1113_;
v_isShared_1117_ = v_isSharedCheck_1159_;
goto v_resetjp_1115_;
}
else
{
lean_inc(v_a_1114_);
lean_dec(v___x_1113_);
v___x_1116_ = lean_box(0);
v_isShared_1117_ = v_isSharedCheck_1159_;
goto v_resetjp_1115_;
}
v_resetjp_1115_:
{
lean_object* v___x_1118_; lean_object* v_traceState_1119_; lean_object* v_env_1120_; lean_object* v_nextMacroScope_1121_; lean_object* v_ngen_1122_; lean_object* v_auxDeclNGen_1123_; lean_object* v_cache_1124_; lean_object* v_recordedDeps_1125_; lean_object* v_messages_1126_; lean_object* v_infoState_1127_; lean_object* v_snapshotTasks_1128_; lean_object* v___x_1130_; uint8_t v_isShared_1131_; uint8_t v_isSharedCheck_1158_; 
v___x_1118_ = lean_st_ref_take(v___y_1110_);
v_traceState_1119_ = lean_ctor_get(v___x_1118_, 4);
v_env_1120_ = lean_ctor_get(v___x_1118_, 0);
v_nextMacroScope_1121_ = lean_ctor_get(v___x_1118_, 1);
v_ngen_1122_ = lean_ctor_get(v___x_1118_, 2);
v_auxDeclNGen_1123_ = lean_ctor_get(v___x_1118_, 3);
v_cache_1124_ = lean_ctor_get(v___x_1118_, 5);
v_recordedDeps_1125_ = lean_ctor_get(v___x_1118_, 6);
v_messages_1126_ = lean_ctor_get(v___x_1118_, 7);
v_infoState_1127_ = lean_ctor_get(v___x_1118_, 8);
v_snapshotTasks_1128_ = lean_ctor_get(v___x_1118_, 9);
v_isSharedCheck_1158_ = !lean_is_exclusive(v___x_1118_);
if (v_isSharedCheck_1158_ == 0)
{
v___x_1130_ = v___x_1118_;
v_isShared_1131_ = v_isSharedCheck_1158_;
goto v_resetjp_1129_;
}
else
{
lean_inc(v_snapshotTasks_1128_);
lean_inc(v_infoState_1127_);
lean_inc(v_messages_1126_);
lean_inc(v_recordedDeps_1125_);
lean_inc(v_cache_1124_);
lean_inc(v_traceState_1119_);
lean_inc(v_auxDeclNGen_1123_);
lean_inc(v_ngen_1122_);
lean_inc(v_nextMacroScope_1121_);
lean_inc(v_env_1120_);
lean_dec(v___x_1118_);
v___x_1130_ = lean_box(0);
v_isShared_1131_ = v_isSharedCheck_1158_;
goto v_resetjp_1129_;
}
v_resetjp_1129_:
{
uint64_t v_tid_1132_; lean_object* v_traces_1133_; lean_object* v___x_1135_; uint8_t v_isShared_1136_; uint8_t v_isSharedCheck_1157_; 
v_tid_1132_ = lean_ctor_get_uint64(v_traceState_1119_, sizeof(void*)*1);
v_traces_1133_ = lean_ctor_get(v_traceState_1119_, 0);
v_isSharedCheck_1157_ = !lean_is_exclusive(v_traceState_1119_);
if (v_isSharedCheck_1157_ == 0)
{
v___x_1135_ = v_traceState_1119_;
v_isShared_1136_ = v_isSharedCheck_1157_;
goto v_resetjp_1134_;
}
else
{
lean_inc(v_traces_1133_);
lean_dec(v_traceState_1119_);
v___x_1135_ = lean_box(0);
v_isShared_1136_ = v_isSharedCheck_1157_;
goto v_resetjp_1134_;
}
v_resetjp_1134_:
{
lean_object* v___x_1137_; lean_object* v___x_1138_; double v___x_1139_; uint8_t v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1148_; 
v___x_1137_ = lean_box(0);
v___x_1138_ = lean_box(0);
v___x_1139_ = lean_float_once(&l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__0, &l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__0_once, _init_l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__0);
v___x_1140_ = 0;
v___x_1141_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__1));
v___x_1142_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1142_, 0, v_cls_1105_);
lean_ctor_set(v___x_1142_, 1, v___x_1138_);
lean_ctor_set(v___x_1142_, 2, v___x_1141_);
lean_ctor_set_float(v___x_1142_, sizeof(void*)*3, v___x_1139_);
lean_ctor_set_float(v___x_1142_, sizeof(void*)*3 + 8, v___x_1139_);
lean_ctor_set_uint8(v___x_1142_, sizeof(void*)*3 + 16, v___x_1140_);
v___x_1143_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__2));
v___x_1144_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_1144_, 0, v___x_1142_);
lean_ctor_set(v___x_1144_, 1, v_a_1114_);
lean_ctor_set(v___x_1144_, 2, v___x_1143_);
lean_inc(v_ref_1112_);
v___x_1145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1145_, 0, v_ref_1112_);
lean_ctor_set(v___x_1145_, 1, v___x_1144_);
v___x_1146_ = l_Lean_PersistentArray_push___redArg(v_traces_1133_, v___x_1145_);
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 0, v___x_1146_);
v___x_1148_ = v___x_1135_;
goto v_reusejp_1147_;
}
else
{
lean_object* v_reuseFailAlloc_1156_; 
v_reuseFailAlloc_1156_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1156_, 0, v___x_1146_);
lean_ctor_set_uint64(v_reuseFailAlloc_1156_, sizeof(void*)*1, v_tid_1132_);
v___x_1148_ = v_reuseFailAlloc_1156_;
goto v_reusejp_1147_;
}
v_reusejp_1147_:
{
lean_object* v___x_1150_; 
if (v_isShared_1131_ == 0)
{
lean_ctor_set(v___x_1130_, 4, v___x_1148_);
v___x_1150_ = v___x_1130_;
goto v_reusejp_1149_;
}
else
{
lean_object* v_reuseFailAlloc_1155_; 
v_reuseFailAlloc_1155_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1155_, 0, v_env_1120_);
lean_ctor_set(v_reuseFailAlloc_1155_, 1, v_nextMacroScope_1121_);
lean_ctor_set(v_reuseFailAlloc_1155_, 2, v_ngen_1122_);
lean_ctor_set(v_reuseFailAlloc_1155_, 3, v_auxDeclNGen_1123_);
lean_ctor_set(v_reuseFailAlloc_1155_, 4, v___x_1148_);
lean_ctor_set(v_reuseFailAlloc_1155_, 5, v_cache_1124_);
lean_ctor_set(v_reuseFailAlloc_1155_, 6, v_recordedDeps_1125_);
lean_ctor_set(v_reuseFailAlloc_1155_, 7, v_messages_1126_);
lean_ctor_set(v_reuseFailAlloc_1155_, 8, v_infoState_1127_);
lean_ctor_set(v_reuseFailAlloc_1155_, 9, v_snapshotTasks_1128_);
v___x_1150_ = v_reuseFailAlloc_1155_;
goto v_reusejp_1149_;
}
v_reusejp_1149_:
{
lean_object* v___x_1151_; lean_object* v___x_1153_; 
v___x_1151_ = lean_st_ref_put(v___y_1110_, v___x_1150_);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 0, v___x_1137_);
v___x_1153_ = v___x_1116_;
goto v_reusejp_1152_;
}
else
{
lean_object* v_reuseFailAlloc_1154_; 
v_reuseFailAlloc_1154_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1154_, 0, v___x_1137_);
v___x_1153_ = v_reuseFailAlloc_1154_;
goto v_reusejp_1152_;
}
v_reusejp_1152_:
{
return v___x_1153_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___boxed(lean_object* v_cls_1160_, lean_object* v_msg_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_){
_start:
{
lean_object* v_res_1167_; 
v_res_1167_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(v_cls_1160_, v_msg_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_);
lean_dec(v___y_1165_);
lean_dec_ref(v___y_1164_);
lean_dec(v___y_1163_);
lean_dec_ref(v___y_1162_);
return v_res_1167_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__7(lean_object* v___x_1168_, lean_object* v_as_1169_, size_t v_i_1170_, size_t v_stop_1171_, lean_object* v_b_1172_){
_start:
{
lean_object* v___y_1174_; uint8_t v___x_1178_; 
v___x_1178_ = lean_usize_dec_eq(v_i_1170_, v_stop_1171_);
if (v___x_1178_ == 0)
{
lean_object* v_keys_1179_; lean_object* v___x_1180_; uint8_t v___x_1181_; 
v_keys_1179_ = lean_ctor_get(v___x_1168_, 0);
v___x_1180_ = lean_array_uget_borrowed(v_as_1169_, v_i_1170_);
v___x_1181_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(v_keys_1179_, v___x_1180_);
if (v___x_1181_ == 0)
{
lean_object* v___x_1182_; 
lean_inc(v___x_1180_);
v___x_1182_ = lean_array_push(v_b_1172_, v___x_1180_);
v___y_1174_ = v___x_1182_;
goto v___jp_1173_;
}
else
{
v___y_1174_ = v_b_1172_;
goto v___jp_1173_;
}
}
else
{
return v_b_1172_;
}
v___jp_1173_:
{
size_t v___x_1175_; size_t v___x_1176_; 
v___x_1175_ = ((size_t)1ULL);
v___x_1176_ = lean_usize_add(v_i_1170_, v___x_1175_);
v_i_1170_ = v___x_1176_;
v_b_1172_ = v___y_1174_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__7___boxed(lean_object* v___x_1183_, lean_object* v_as_1184_, lean_object* v_i_1185_, lean_object* v_stop_1186_, lean_object* v_b_1187_){
_start:
{
size_t v_i_boxed_1188_; size_t v_stop_boxed_1189_; lean_object* v_res_1190_; 
v_i_boxed_1188_ = lean_unbox_usize(v_i_1185_);
lean_dec(v_i_1185_);
v_stop_boxed_1189_ = lean_unbox_usize(v_stop_1186_);
lean_dec(v_stop_1186_);
v_res_1190_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__7(v___x_1183_, v_as_1184_, v_i_boxed_1188_, v_stop_boxed_1189_, v_b_1187_);
lean_dec_ref(v_as_1184_);
lean_dec_ref(v___x_1183_);
return v_res_1190_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; 
v___x_1199_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2));
v___x_1200_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__4));
v___x_1201_ = l_Lean_Name_append(v___x_1200_, v___x_1199_);
return v___x_1201_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__7(void){
_start:
{
lean_object* v___x_1203_; lean_object* v___x_1204_; 
v___x_1203_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__6));
v___x_1204_ = l_Lean_stringToMessageData(v___x_1203_);
return v___x_1204_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_registerKeys(lean_object* v_keys_1207_, lean_object* v_generation_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_){
_start:
{
lean_object* v___x_1220_; lean_object* v_toGoalState_1221_; lean_object* v_relevance_1222_; lean_object* v___y_1224_; lean_object* v___y_1225_; lean_object* v___x_1354_; lean_object* v___y_1356_; lean_object* v___x_1366_; lean_object* v___x_1367_; uint8_t v___x_1368_; 
v___x_1220_ = lean_st_ref_get(v_a_1209_);
v_toGoalState_1221_ = lean_ctor_get(v___x_1220_, 0);
lean_inc_ref(v_toGoalState_1221_);
lean_dec(v___x_1220_);
v_relevance_1222_ = lean_ctor_get(v_toGoalState_1221_, 21);
lean_inc_ref(v_relevance_1222_);
lean_dec_ref(v_toGoalState_1221_);
v___x_1354_ = lean_unsigned_to_nat(0u);
v___x_1366_ = lean_array_get_size(v_keys_1207_);
v___x_1367_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
v___x_1368_ = lean_nat_dec_lt(v___x_1354_, v___x_1366_);
if (v___x_1368_ == 0)
{
v___y_1356_ = v___x_1367_;
goto v___jp_1355_;
}
else
{
size_t v___x_1369_; size_t v___x_1370_; lean_object* v___x_1371_; 
v___x_1369_ = ((size_t)0ULL);
v___x_1370_ = lean_usize_of_nat(v___x_1366_);
v___x_1371_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__7(v_relevance_1222_, v_keys_1207_, v___x_1369_, v___x_1370_, v___x_1367_);
v___y_1356_ = v___x_1371_;
goto v___jp_1355_;
}
v___jp_1223_:
{
lean_object* v___x_1226_; lean_object* v_toGoalState_1227_; lean_object* v_relevance_1228_; lean_object* v_mvarId_1229_; lean_object* v___x_1231_; uint8_t v_isShared_1232_; uint8_t v_isSharedCheck_1352_; 
v___x_1226_ = lean_st_ref_take(v_a_1209_);
v_toGoalState_1227_ = lean_ctor_get(v___x_1226_, 0);
lean_inc_ref(v_toGoalState_1227_);
v_relevance_1228_ = lean_ctor_get(v_toGoalState_1227_, 21);
lean_inc_ref(v_relevance_1228_);
v_mvarId_1229_ = lean_ctor_get(v___x_1226_, 1);
v_isSharedCheck_1352_ = !lean_is_exclusive(v___x_1226_);
if (v_isSharedCheck_1352_ == 0)
{
lean_object* v_unused_1353_; 
v_unused_1353_ = lean_ctor_get(v___x_1226_, 0);
lean_dec(v_unused_1353_);
v___x_1231_ = v___x_1226_;
v_isShared_1232_ = v_isSharedCheck_1352_;
goto v_resetjp_1230_;
}
else
{
lean_inc(v_mvarId_1229_);
lean_dec(v___x_1226_);
v___x_1231_ = lean_box(0);
v_isShared_1232_ = v_isSharedCheck_1352_;
goto v_resetjp_1230_;
}
v_resetjp_1230_:
{
lean_object* v_nextDeclIdx_1233_; lean_object* v_enodeMap_1234_; lean_object* v_exprs_1235_; lean_object* v_parents_1236_; lean_object* v_congrTable_1237_; lean_object* v_appMap_1238_; lean_object* v_indicesFound_1239_; lean_object* v_toProcess_1240_; lean_object* v_internalizing_1241_; uint8_t v_inconsistent_1242_; lean_object* v_nextIdx_1243_; lean_object* v_newRawFacts_1244_; lean_object* v_facts_1245_; lean_object* v_extThms_1246_; lean_object* v_numExtInstances_1247_; lean_object* v_ematch_1248_; lean_object* v_inj_1249_; lean_object* v_split_1250_; lean_object* v_clean_1251_; lean_object* v_sstates_1252_; lean_object* v_goalStack_1253_; uint64_t v_introBase_1254_; lean_object* v_numIntros_1255_; lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1350_; 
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
v_isSharedCheck_1350_ = !lean_is_exclusive(v_toGoalState_1227_);
if (v_isSharedCheck_1350_ == 0)
{
lean_object* v_unused_1351_; 
v_unused_1351_ = lean_ctor_get(v_toGoalState_1227_, 21);
lean_dec(v_unused_1351_);
v___x_1257_ = v_toGoalState_1227_;
v_isShared_1258_ = v_isSharedCheck_1350_;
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
v_isShared_1258_ = v_isSharedCheck_1350_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
lean_object* v_skipped_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1348_; 
v_skipped_1259_ = lean_ctor_get(v_relevance_1228_, 1);
v_isSharedCheck_1348_ = !lean_is_exclusive(v_relevance_1228_);
if (v_isSharedCheck_1348_ == 0)
{
lean_object* v_unused_1349_; 
v_unused_1349_ = lean_ctor_get(v_relevance_1228_, 0);
lean_dec(v_unused_1349_);
v___x_1261_ = v_relevance_1228_;
v_isShared_1262_ = v_isSharedCheck_1348_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_skipped_1259_);
lean_dec(v_relevance_1228_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1348_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
lean_object* v___x_1264_; 
if (v_isShared_1262_ == 0)
{
lean_ctor_set(v___x_1261_, 0, v___y_1225_);
v___x_1264_ = v___x_1261_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1347_; 
v_reuseFailAlloc_1347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1347_, 0, v___y_1225_);
lean_ctor_set(v_reuseFailAlloc_1347_, 1, v_skipped_1259_);
v___x_1264_ = v_reuseFailAlloc_1347_;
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
lean_object* v_reuseFailAlloc_1346_; 
v_reuseFailAlloc_1346_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_1346_, 0, v_nextDeclIdx_1233_);
lean_ctor_set(v_reuseFailAlloc_1346_, 1, v_enodeMap_1234_);
lean_ctor_set(v_reuseFailAlloc_1346_, 2, v_exprs_1235_);
lean_ctor_set(v_reuseFailAlloc_1346_, 3, v_parents_1236_);
lean_ctor_set(v_reuseFailAlloc_1346_, 4, v_congrTable_1237_);
lean_ctor_set(v_reuseFailAlloc_1346_, 5, v_appMap_1238_);
lean_ctor_set(v_reuseFailAlloc_1346_, 6, v_indicesFound_1239_);
lean_ctor_set(v_reuseFailAlloc_1346_, 7, v_toProcess_1240_);
lean_ctor_set(v_reuseFailAlloc_1346_, 8, v_internalizing_1241_);
lean_ctor_set(v_reuseFailAlloc_1346_, 9, v_nextIdx_1243_);
lean_ctor_set(v_reuseFailAlloc_1346_, 10, v_newRawFacts_1244_);
lean_ctor_set(v_reuseFailAlloc_1346_, 11, v_facts_1245_);
lean_ctor_set(v_reuseFailAlloc_1346_, 12, v_extThms_1246_);
lean_ctor_set(v_reuseFailAlloc_1346_, 13, v_numExtInstances_1247_);
lean_ctor_set(v_reuseFailAlloc_1346_, 14, v_ematch_1248_);
lean_ctor_set(v_reuseFailAlloc_1346_, 15, v_inj_1249_);
lean_ctor_set(v_reuseFailAlloc_1346_, 16, v_split_1250_);
lean_ctor_set(v_reuseFailAlloc_1346_, 17, v_clean_1251_);
lean_ctor_set(v_reuseFailAlloc_1346_, 18, v_sstates_1252_);
lean_ctor_set(v_reuseFailAlloc_1346_, 19, v_goalStack_1253_);
lean_ctor_set(v_reuseFailAlloc_1346_, 20, v_numIntros_1255_);
lean_ctor_set(v_reuseFailAlloc_1346_, 21, v___x_1264_);
lean_ctor_set_uint8(v_reuseFailAlloc_1346_, sizeof(void*)*22 + 8, v_inconsistent_1242_);
lean_ctor_set_uint64(v_reuseFailAlloc_1346_, sizeof(void*)*22, v_introBase_1254_);
v___x_1266_ = v_reuseFailAlloc_1346_;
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
lean_object* v_reuseFailAlloc_1345_; 
v_reuseFailAlloc_1345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1345_, 0, v___x_1266_);
lean_ctor_set(v_reuseFailAlloc_1345_, 1, v_mvarId_1229_);
v___x_1268_ = v_reuseFailAlloc_1345_;
goto v_reusejp_1267_;
}
v_reusejp_1267_:
{
lean_object* v___x_1269_; lean_object* v_skipped_1270_; uint8_t v___x_1271_; 
v___x_1269_ = lean_st_ref_put(v_a_1209_, v___x_1268_);
v_skipped_1270_ = lean_ctor_get(v_relevance_1222_, 1);
lean_inc(v_skipped_1270_);
lean_dec_ref(v_relevance_1222_);
v___x_1271_ = l_List_isEmpty___redArg(v_skipped_1270_);
if (v___x_1271_ == 0)
{
lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v_fst_1274_; lean_object* v_snd_1275_; uint8_t v___x_1276_; 
v___x_1272_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_registerKeys___closed__0));
v___x_1273_ = l_List_partition_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__3(v___y_1224_, v_skipped_1270_, v___x_1272_);
lean_dec_ref(v___y_1224_);
v_fst_1274_ = lean_ctor_get(v___x_1273_, 0);
lean_inc(v_fst_1274_);
v_snd_1275_ = lean_ctor_get(v___x_1273_, 1);
lean_inc(v_snd_1275_);
lean_dec_ref(v___x_1273_);
v___x_1276_ = l_List_isEmpty___redArg(v_fst_1274_);
if (v___x_1276_ == 0)
{
lean_object* v___x_1277_; lean_object* v_toGoalState_1278_; lean_object* v_relevance_1279_; lean_object* v_mvarId_1280_; lean_object* v___x_1282_; uint8_t v_isShared_1283_; uint8_t v_isSharedCheck_1339_; 
v___x_1277_ = lean_st_ref_take(v_a_1209_);
v_toGoalState_1278_ = lean_ctor_get(v___x_1277_, 0);
lean_inc_ref(v_toGoalState_1278_);
v_relevance_1279_ = lean_ctor_get(v_toGoalState_1278_, 21);
lean_inc_ref(v_relevance_1279_);
v_mvarId_1280_ = lean_ctor_get(v___x_1277_, 1);
v_isSharedCheck_1339_ = !lean_is_exclusive(v___x_1277_);
if (v_isSharedCheck_1339_ == 0)
{
lean_object* v_unused_1340_; 
v_unused_1340_ = lean_ctor_get(v___x_1277_, 0);
lean_dec(v_unused_1340_);
v___x_1282_ = v___x_1277_;
v_isShared_1283_ = v_isSharedCheck_1339_;
goto v_resetjp_1281_;
}
else
{
lean_inc(v_mvarId_1280_);
lean_dec(v___x_1277_);
v___x_1282_ = lean_box(0);
v_isShared_1283_ = v_isSharedCheck_1339_;
goto v_resetjp_1281_;
}
v_resetjp_1281_:
{
lean_object* v_nextDeclIdx_1284_; lean_object* v_enodeMap_1285_; lean_object* v_exprs_1286_; lean_object* v_parents_1287_; lean_object* v_congrTable_1288_; lean_object* v_appMap_1289_; lean_object* v_indicesFound_1290_; lean_object* v_toProcess_1291_; lean_object* v_internalizing_1292_; uint8_t v_inconsistent_1293_; lean_object* v_nextIdx_1294_; lean_object* v_newRawFacts_1295_; lean_object* v_facts_1296_; lean_object* v_extThms_1297_; lean_object* v_numExtInstances_1298_; lean_object* v_ematch_1299_; lean_object* v_inj_1300_; lean_object* v_split_1301_; lean_object* v_clean_1302_; lean_object* v_sstates_1303_; lean_object* v_goalStack_1304_; uint64_t v_introBase_1305_; lean_object* v_numIntros_1306_; lean_object* v___x_1308_; uint8_t v_isShared_1309_; uint8_t v_isSharedCheck_1337_; 
v_nextDeclIdx_1284_ = lean_ctor_get(v_toGoalState_1278_, 0);
v_enodeMap_1285_ = lean_ctor_get(v_toGoalState_1278_, 1);
v_exprs_1286_ = lean_ctor_get(v_toGoalState_1278_, 2);
v_parents_1287_ = lean_ctor_get(v_toGoalState_1278_, 3);
v_congrTable_1288_ = lean_ctor_get(v_toGoalState_1278_, 4);
v_appMap_1289_ = lean_ctor_get(v_toGoalState_1278_, 5);
v_indicesFound_1290_ = lean_ctor_get(v_toGoalState_1278_, 6);
v_toProcess_1291_ = lean_ctor_get(v_toGoalState_1278_, 7);
v_internalizing_1292_ = lean_ctor_get(v_toGoalState_1278_, 8);
v_inconsistent_1293_ = lean_ctor_get_uint8(v_toGoalState_1278_, sizeof(void*)*22 + 8);
v_nextIdx_1294_ = lean_ctor_get(v_toGoalState_1278_, 9);
v_newRawFacts_1295_ = lean_ctor_get(v_toGoalState_1278_, 10);
v_facts_1296_ = lean_ctor_get(v_toGoalState_1278_, 11);
v_extThms_1297_ = lean_ctor_get(v_toGoalState_1278_, 12);
v_numExtInstances_1298_ = lean_ctor_get(v_toGoalState_1278_, 13);
v_ematch_1299_ = lean_ctor_get(v_toGoalState_1278_, 14);
v_inj_1300_ = lean_ctor_get(v_toGoalState_1278_, 15);
v_split_1301_ = lean_ctor_get(v_toGoalState_1278_, 16);
v_clean_1302_ = lean_ctor_get(v_toGoalState_1278_, 17);
v_sstates_1303_ = lean_ctor_get(v_toGoalState_1278_, 18);
v_goalStack_1304_ = lean_ctor_get(v_toGoalState_1278_, 19);
v_introBase_1305_ = lean_ctor_get_uint64(v_toGoalState_1278_, sizeof(void*)*22);
v_numIntros_1306_ = lean_ctor_get(v_toGoalState_1278_, 20);
v_isSharedCheck_1337_ = !lean_is_exclusive(v_toGoalState_1278_);
if (v_isSharedCheck_1337_ == 0)
{
lean_object* v_unused_1338_; 
v_unused_1338_ = lean_ctor_get(v_toGoalState_1278_, 21);
lean_dec(v_unused_1338_);
v___x_1308_ = v_toGoalState_1278_;
v_isShared_1309_ = v_isSharedCheck_1337_;
goto v_resetjp_1307_;
}
else
{
lean_inc(v_numIntros_1306_);
lean_inc(v_goalStack_1304_);
lean_inc(v_sstates_1303_);
lean_inc(v_clean_1302_);
lean_inc(v_split_1301_);
lean_inc(v_inj_1300_);
lean_inc(v_ematch_1299_);
lean_inc(v_numExtInstances_1298_);
lean_inc(v_extThms_1297_);
lean_inc(v_facts_1296_);
lean_inc(v_newRawFacts_1295_);
lean_inc(v_nextIdx_1294_);
lean_inc(v_internalizing_1292_);
lean_inc(v_toProcess_1291_);
lean_inc(v_indicesFound_1290_);
lean_inc(v_appMap_1289_);
lean_inc(v_congrTable_1288_);
lean_inc(v_parents_1287_);
lean_inc(v_exprs_1286_);
lean_inc(v_enodeMap_1285_);
lean_inc(v_nextDeclIdx_1284_);
lean_dec(v_toGoalState_1278_);
v___x_1308_ = lean_box(0);
v_isShared_1309_ = v_isSharedCheck_1337_;
goto v_resetjp_1307_;
}
v_resetjp_1307_:
{
lean_object* v_keys_1310_; lean_object* v___x_1312_; uint8_t v_isShared_1313_; uint8_t v_isSharedCheck_1335_; 
v_keys_1310_ = lean_ctor_get(v_relevance_1279_, 0);
v_isSharedCheck_1335_ = !lean_is_exclusive(v_relevance_1279_);
if (v_isSharedCheck_1335_ == 0)
{
lean_object* v_unused_1336_; 
v_unused_1336_ = lean_ctor_get(v_relevance_1279_, 1);
lean_dec(v_unused_1336_);
v___x_1312_ = v_relevance_1279_;
v_isShared_1313_ = v_isSharedCheck_1335_;
goto v_resetjp_1311_;
}
else
{
lean_inc(v_keys_1310_);
lean_dec(v_relevance_1279_);
v___x_1312_ = lean_box(0);
v_isShared_1313_ = v_isSharedCheck_1335_;
goto v_resetjp_1311_;
}
v_resetjp_1311_:
{
lean_object* v___x_1315_; 
if (v_isShared_1313_ == 0)
{
lean_ctor_set(v___x_1312_, 1, v_snd_1275_);
v___x_1315_ = v___x_1312_;
goto v_reusejp_1314_;
}
else
{
lean_object* v_reuseFailAlloc_1334_; 
v_reuseFailAlloc_1334_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1334_, 0, v_keys_1310_);
lean_ctor_set(v_reuseFailAlloc_1334_, 1, v_snd_1275_);
v___x_1315_ = v_reuseFailAlloc_1334_;
goto v_reusejp_1314_;
}
v_reusejp_1314_:
{
lean_object* v___x_1317_; 
if (v_isShared_1309_ == 0)
{
lean_ctor_set(v___x_1308_, 21, v___x_1315_);
v___x_1317_ = v___x_1308_;
goto v_reusejp_1316_;
}
else
{
lean_object* v_reuseFailAlloc_1333_; 
v_reuseFailAlloc_1333_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_1333_, 0, v_nextDeclIdx_1284_);
lean_ctor_set(v_reuseFailAlloc_1333_, 1, v_enodeMap_1285_);
lean_ctor_set(v_reuseFailAlloc_1333_, 2, v_exprs_1286_);
lean_ctor_set(v_reuseFailAlloc_1333_, 3, v_parents_1287_);
lean_ctor_set(v_reuseFailAlloc_1333_, 4, v_congrTable_1288_);
lean_ctor_set(v_reuseFailAlloc_1333_, 5, v_appMap_1289_);
lean_ctor_set(v_reuseFailAlloc_1333_, 6, v_indicesFound_1290_);
lean_ctor_set(v_reuseFailAlloc_1333_, 7, v_toProcess_1291_);
lean_ctor_set(v_reuseFailAlloc_1333_, 8, v_internalizing_1292_);
lean_ctor_set(v_reuseFailAlloc_1333_, 9, v_nextIdx_1294_);
lean_ctor_set(v_reuseFailAlloc_1333_, 10, v_newRawFacts_1295_);
lean_ctor_set(v_reuseFailAlloc_1333_, 11, v_facts_1296_);
lean_ctor_set(v_reuseFailAlloc_1333_, 12, v_extThms_1297_);
lean_ctor_set(v_reuseFailAlloc_1333_, 13, v_numExtInstances_1298_);
lean_ctor_set(v_reuseFailAlloc_1333_, 14, v_ematch_1299_);
lean_ctor_set(v_reuseFailAlloc_1333_, 15, v_inj_1300_);
lean_ctor_set(v_reuseFailAlloc_1333_, 16, v_split_1301_);
lean_ctor_set(v_reuseFailAlloc_1333_, 17, v_clean_1302_);
lean_ctor_set(v_reuseFailAlloc_1333_, 18, v_sstates_1303_);
lean_ctor_set(v_reuseFailAlloc_1333_, 19, v_goalStack_1304_);
lean_ctor_set(v_reuseFailAlloc_1333_, 20, v_numIntros_1306_);
lean_ctor_set(v_reuseFailAlloc_1333_, 21, v___x_1315_);
lean_ctor_set_uint8(v_reuseFailAlloc_1333_, sizeof(void*)*22 + 8, v_inconsistent_1293_);
lean_ctor_set_uint64(v_reuseFailAlloc_1333_, sizeof(void*)*22, v_introBase_1305_);
v___x_1317_ = v_reuseFailAlloc_1333_;
goto v_reusejp_1316_;
}
v_reusejp_1316_:
{
lean_object* v___x_1319_; 
if (v_isShared_1283_ == 0)
{
lean_ctor_set(v___x_1282_, 0, v___x_1317_);
v___x_1319_ = v___x_1282_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1332_; 
v_reuseFailAlloc_1332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1332_, 0, v___x_1317_);
lean_ctor_set(v_reuseFailAlloc_1332_, 1, v_mvarId_1280_);
v___x_1319_ = v_reuseFailAlloc_1332_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; 
v___x_1320_ = lean_st_ref_put(v_a_1209_, v___x_1319_);
v___x_1321_ = l_List_reverse___redArg(v_fst_1274_);
v___x_1322_ = lean_box(0);
v___x_1323_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg(v_generation_1208_, v___x_1321_, v___x_1322_, v_a_1209_, v_a_1210_, v_a_1211_, v_a_1212_, v_a_1213_, v_a_1214_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_);
lean_dec(v___x_1321_);
if (lean_obj_tag(v___x_1323_) == 0)
{
lean_object* v___x_1325_; uint8_t v_isShared_1326_; uint8_t v_isSharedCheck_1330_; 
v_isSharedCheck_1330_ = !lean_is_exclusive(v___x_1323_);
if (v_isSharedCheck_1330_ == 0)
{
lean_object* v_unused_1331_; 
v_unused_1331_ = lean_ctor_get(v___x_1323_, 0);
lean_dec(v_unused_1331_);
v___x_1325_ = v___x_1323_;
v_isShared_1326_ = v_isSharedCheck_1330_;
goto v_resetjp_1324_;
}
else
{
lean_dec(v___x_1323_);
v___x_1325_ = lean_box(0);
v_isShared_1326_ = v_isSharedCheck_1330_;
goto v_resetjp_1324_;
}
v_resetjp_1324_:
{
lean_object* v___x_1328_; 
if (v_isShared_1326_ == 0)
{
lean_ctor_set(v___x_1325_, 0, v___x_1322_);
v___x_1328_ = v___x_1325_;
goto v_reusejp_1327_;
}
else
{
lean_object* v_reuseFailAlloc_1329_; 
v_reuseFailAlloc_1329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1329_, 0, v___x_1322_);
v___x_1328_ = v_reuseFailAlloc_1329_;
goto v_reusejp_1327_;
}
v_reusejp_1327_:
{
return v___x_1328_;
}
}
}
else
{
return v___x_1323_;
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
lean_object* v___x_1341_; lean_object* v___x_1342_; 
lean_dec(v_snd_1275_);
lean_dec(v_fst_1274_);
lean_dec(v_generation_1208_);
v___x_1341_ = lean_box(0);
v___x_1342_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1342_, 0, v___x_1341_);
return v___x_1342_;
}
}
else
{
lean_object* v___x_1343_; lean_object* v___x_1344_; 
lean_dec(v_skipped_1270_);
lean_dec_ref(v___y_1224_);
lean_dec(v_generation_1208_);
v___x_1343_ = lean_box(0);
v___x_1344_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1344_, 0, v___x_1343_);
return v___x_1344_;
}
}
}
}
}
}
}
}
v___jp_1355_:
{
lean_object* v___x_1357_; uint8_t v___x_1358_; 
v___x_1357_ = lean_array_get_size(v___y_1356_);
v___x_1358_ = lean_nat_dec_eq(v___x_1357_, v___x_1354_);
if (v___x_1358_ == 0)
{
lean_object* v_keys_1359_; uint8_t v___x_1360_; 
v_keys_1359_ = lean_ctor_get(v_relevance_1222_, 0);
v___x_1360_ = lean_nat_dec_lt(v___x_1354_, v___x_1357_);
if (v___x_1360_ == 0)
{
lean_inc_ref(v_keys_1359_);
v___y_1224_ = v___y_1356_;
v___y_1225_ = v_keys_1359_;
goto v___jp_1223_;
}
else
{
size_t v___x_1361_; size_t v___x_1362_; lean_object* v___x_1363_; 
v___x_1361_ = ((size_t)0ULL);
v___x_1362_ = lean_usize_of_nat(v___x_1357_);
lean_inc_ref(v_keys_1359_);
v___x_1363_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__6(v___y_1356_, v___x_1361_, v___x_1362_, v_keys_1359_);
v___y_1224_ = v___y_1356_;
v___y_1225_ = v___x_1363_;
goto v___jp_1223_;
}
}
else
{
lean_object* v___x_1364_; lean_object* v___x_1365_; 
lean_dec_ref(v___y_1356_);
lean_dec_ref(v_relevance_1222_);
lean_dec(v_generation_1208_);
v___x_1364_ = lean_box(0);
v___x_1365_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1365_, 0, v___x_1364_);
return v___x_1365_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg(lean_object* v_generation_1372_, lean_object* v_as_x27_1373_, lean_object* v_b_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_){
_start:
{
if (lean_obj_tag(v_as_x27_1373_) == 0)
{
lean_object* v___x_1386_; 
lean_dec(v_generation_1372_);
v___x_1386_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1386_, 0, v_b_1374_);
return v___x_1386_;
}
else
{
lean_object* v_toCold_1387_; lean_object* v_options_1388_; lean_object* v_head_1389_; lean_object* v_tail_1390_; lean_object* v_inheritedTraceOptions_1391_; uint8_t v_hasTrace_1392_; lean_object* v___x_1393_; lean_object* v___y_1395_; lean_object* v___y_1396_; lean_object* v___y_1397_; lean_object* v___y_1398_; lean_object* v___y_1399_; lean_object* v___y_1400_; lean_object* v___y_1401_; lean_object* v___y_1402_; lean_object* v___y_1403_; lean_object* v___y_1404_; lean_object* v___y_1405_; lean_object* v___y_1406_; lean_object* v___y_1407_; lean_object* v___y_1408_; lean_object* v___y_1416_; lean_object* v___y_1417_; lean_object* v___y_1418_; lean_object* v___y_1419_; lean_object* v___y_1420_; lean_object* v___y_1421_; lean_object* v___y_1422_; lean_object* v___y_1423_; lean_object* v___y_1424_; lean_object* v___y_1425_; 
v_toCold_1387_ = lean_ctor_get(v___y_1383_, 0);
v_options_1388_ = lean_ctor_get(v_toCold_1387_, 2);
v_head_1389_ = lean_ctor_get(v_as_x27_1373_, 0);
v_tail_1390_ = lean_ctor_get(v_as_x27_1373_, 1);
v_inheritedTraceOptions_1391_ = lean_ctor_get(v_toCold_1387_, 11);
v_hasTrace_1392_ = lean_ctor_get_uint8(v_options_1388_, sizeof(void*)*1);
v___x_1393_ = lean_box(0);
if (v_hasTrace_1392_ == 0)
{
v___y_1416_ = v___y_1375_;
v___y_1417_ = v___y_1376_;
v___y_1418_ = v___y_1377_;
v___y_1419_ = v___y_1378_;
v___y_1420_ = v___y_1379_;
v___y_1421_ = v___y_1380_;
v___y_1422_ = v___y_1381_;
v___y_1423_ = v___y_1382_;
v___y_1424_ = v___y_1383_;
v___y_1425_ = v___y_1384_;
goto v___jp_1415_;
}
else
{
lean_object* v___x_1431_; lean_object* v___x_1432_; uint8_t v___x_1433_; 
v___x_1431_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2));
v___x_1432_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5, &l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5);
v___x_1433_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1391_, v_options_1388_, v___x_1432_);
if (v___x_1433_ == 0)
{
v___y_1416_ = v___y_1375_;
v___y_1417_ = v___y_1376_;
v___y_1418_ = v___y_1377_;
v___y_1419_ = v___y_1378_;
v___y_1420_ = v___y_1379_;
v___y_1421_ = v___y_1380_;
v___y_1422_ = v___y_1381_;
v___y_1423_ = v___y_1382_;
v___y_1424_ = v___y_1383_;
v___y_1425_ = v___y_1384_;
goto v___jp_1415_;
}
else
{
lean_object* v_prop_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; 
v_prop_1434_ = lean_ctor_get(v_head_1389_, 1);
v___x_1435_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__7, &l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__7_once, _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__7);
lean_inc_ref(v_prop_1434_);
v___x_1436_ = l_Lean_indentExpr(v_prop_1434_);
v___x_1437_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1437_, 0, v___x_1435_);
lean_ctor_set(v___x_1437_, 1, v___x_1436_);
v___x_1438_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(v___x_1431_, v___x_1437_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_);
if (lean_obj_tag(v___x_1438_) == 0)
{
lean_dec_ref_known(v___x_1438_, 1);
v___y_1416_ = v___y_1375_;
v___y_1417_ = v___y_1376_;
v___y_1418_ = v___y_1377_;
v___y_1419_ = v___y_1378_;
v___y_1420_ = v___y_1379_;
v___y_1421_ = v___y_1380_;
v___y_1422_ = v___y_1381_;
v___y_1423_ = v___y_1382_;
v___y_1424_ = v___y_1383_;
v___y_1425_ = v___y_1384_;
goto v___jp_1415_;
}
else
{
lean_dec(v_generation_1372_);
return v___x_1438_;
}
}
}
v___jp_1394_:
{
lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; 
v___x_1409_ = lean_box(6);
v___x_1410_ = lean_box(1);
v___x_1411_ = l_Lean_Meta_Grind_addNewRawFact___redArg(v___y_1396_, v___y_1402_, v___y_1408_, v___x_1409_, v___x_1410_, v___y_1400_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1403_, v___y_1399_);
if (lean_obj_tag(v___x_1411_) == 0)
{
lean_object* v___x_1412_; lean_object* v___x_1413_; 
lean_dec_ref_known(v___x_1411_, 1);
v___x_1412_ = l_Lean_Meta_Grind_Relevance_getRelevantKeys(v___y_1397_);
lean_dec_ref(v___y_1397_);
lean_inc(v_generation_1372_);
v___x_1413_ = l_Lean_Meta_Grind_Relevance_registerKeys(v___x_1412_, v_generation_1372_, v___y_1400_, v___y_1404_, v___y_1405_, v___y_1398_, v___y_1401_, v___y_1395_, v___y_1406_, v___y_1407_, v___y_1403_, v___y_1399_);
lean_dec_ref(v___x_1412_);
if (lean_obj_tag(v___x_1413_) == 0)
{
lean_dec_ref_known(v___x_1413_, 1);
v_as_x27_1373_ = v_tail_1390_;
v_b_1374_ = v___x_1393_;
goto _start;
}
else
{
lean_dec(v_generation_1372_);
return v___x_1413_;
}
}
else
{
lean_dec_ref(v___y_1397_);
lean_dec(v_generation_1372_);
return v___x_1411_;
}
}
v___jp_1415_:
{
lean_object* v_proof_1426_; lean_object* v_prop_1427_; lean_object* v_generation_1428_; lean_object* v_atoms_1429_; uint8_t v___x_1430_; 
v_proof_1426_ = lean_ctor_get(v_head_1389_, 0);
v_prop_1427_ = lean_ctor_get(v_head_1389_, 1);
v_generation_1428_ = lean_ctor_get(v_head_1389_, 2);
v_atoms_1429_ = lean_ctor_get(v_head_1389_, 3);
v___x_1430_ = lean_nat_dec_le(v_generation_1372_, v_generation_1428_);
if (v___x_1430_ == 0)
{
lean_inc(v_generation_1372_);
lean_inc_ref(v_prop_1427_);
lean_inc_ref(v_atoms_1429_);
lean_inc_ref(v_proof_1426_);
v___y_1395_ = v___y_1421_;
v___y_1396_ = v_proof_1426_;
v___y_1397_ = v_atoms_1429_;
v___y_1398_ = v___y_1419_;
v___y_1399_ = v___y_1425_;
v___y_1400_ = v___y_1416_;
v___y_1401_ = v___y_1420_;
v___y_1402_ = v_prop_1427_;
v___y_1403_ = v___y_1424_;
v___y_1404_ = v___y_1417_;
v___y_1405_ = v___y_1418_;
v___y_1406_ = v___y_1422_;
v___y_1407_ = v___y_1423_;
v___y_1408_ = v_generation_1372_;
goto v___jp_1394_;
}
else
{
lean_inc(v_generation_1428_);
lean_inc_ref(v_prop_1427_);
lean_inc_ref(v_atoms_1429_);
lean_inc_ref(v_proof_1426_);
v___y_1395_ = v___y_1421_;
v___y_1396_ = v_proof_1426_;
v___y_1397_ = v_atoms_1429_;
v___y_1398_ = v___y_1419_;
v___y_1399_ = v___y_1425_;
v___y_1400_ = v___y_1416_;
v___y_1401_ = v___y_1420_;
v___y_1402_ = v_prop_1427_;
v___y_1403_ = v___y_1424_;
v___y_1404_ = v___y_1417_;
v___y_1405_ = v___y_1418_;
v___y_1406_ = v___y_1422_;
v___y_1407_ = v___y_1423_;
v___y_1408_ = v_generation_1428_;
goto v___jp_1394_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___boxed(lean_object* v_generation_1439_, lean_object* v_as_x27_1440_, lean_object* v_b_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_){
_start:
{
lean_object* v_res_1453_; 
v_res_1453_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg(v_generation_1439_, v_as_x27_1440_, v_b_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
lean_dec(v___y_1451_);
lean_dec_ref(v___y_1450_);
lean_dec(v___y_1449_);
lean_dec_ref(v___y_1448_);
lean_dec(v___y_1447_);
lean_dec_ref(v___y_1446_);
lean_dec(v___y_1445_);
lean_dec_ref(v___y_1444_);
lean_dec(v___y_1443_);
lean_dec(v___y_1442_);
lean_dec(v_as_x27_1440_);
return v_res_1453_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_registerKeys___boxed(lean_object* v_keys_1454_, lean_object* v_generation_1455_, lean_object* v_a_1456_, lean_object* v_a_1457_, lean_object* v_a_1458_, lean_object* v_a_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_){
_start:
{
lean_object* v_res_1467_; 
v_res_1467_ = l_Lean_Meta_Grind_Relevance_registerKeys(v_keys_1454_, v_generation_1455_, v_a_1456_, v_a_1457_, v_a_1458_, v_a_1459_, v_a_1460_, v_a_1461_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_);
lean_dec(v_a_1465_);
lean_dec_ref(v_a_1464_);
lean_dec(v_a_1463_);
lean_dec_ref(v_a_1462_);
lean_dec(v_a_1461_);
lean_dec_ref(v_a_1460_);
lean_dec(v_a_1459_);
lean_dec_ref(v_a_1458_);
lean_dec(v_a_1457_);
lean_dec(v_a_1456_);
lean_dec_ref(v_keys_1454_);
return v_res_1467_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0(lean_object* v_00_u03b2_1468_, lean_object* v_x_1469_, lean_object* v_x_1470_, lean_object* v_x_1471_){
_start:
{
lean_object* v___x_1472_; 
v___x_1472_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0___redArg(v_x_1469_, v_x_1470_, v_x_1471_);
return v___x_1472_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4(lean_object* v_cls_1473_, lean_object* v_msg_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_){
_start:
{
lean_object* v___x_1486_; 
v___x_1486_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(v_cls_1473_, v_msg_1474_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_);
return v___x_1486_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___boxed(lean_object* v_cls_1487_, lean_object* v_msg_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_){
_start:
{
lean_object* v_res_1500_; 
v_res_1500_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4(v_cls_1487_, v_msg_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_);
lean_dec(v___y_1498_);
lean_dec_ref(v___y_1497_);
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1495_);
lean_dec(v___y_1494_);
lean_dec_ref(v___y_1493_);
lean_dec(v___y_1492_);
lean_dec_ref(v___y_1491_);
lean_dec(v___y_1490_);
lean_dec(v___y_1489_);
return v_res_1500_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5(lean_object* v_generation_1501_, lean_object* v_as_1502_, lean_object* v_as_x27_1503_, lean_object* v_b_1504_, lean_object* v_a_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_){
_start:
{
lean_object* v___x_1517_; 
v___x_1517_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg(v_generation_1501_, v_as_x27_1503_, v_b_1504_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_);
return v___x_1517_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___boxed(lean_object* v_generation_1518_, lean_object* v_as_1519_, lean_object* v_as_x27_1520_, lean_object* v_b_1521_, lean_object* v_a_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_){
_start:
{
lean_object* v_res_1534_; 
v_res_1534_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5(v_generation_1518_, v_as_1519_, v_as_x27_1520_, v_b_1521_, v_a_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_, v___y_1532_);
lean_dec(v___y_1532_);
lean_dec_ref(v___y_1531_);
lean_dec(v___y_1530_);
lean_dec_ref(v___y_1529_);
lean_dec(v___y_1528_);
lean_dec_ref(v___y_1527_);
lean_dec(v___y_1526_);
lean_dec_ref(v___y_1525_);
lean_dec(v___y_1524_);
lean_dec(v___y_1523_);
lean_dec(v_as_x27_1520_);
lean_dec(v_as_1519_);
return v_res_1534_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0(lean_object* v_00_u03b2_1535_, lean_object* v_x_1536_, size_t v_x_1537_, size_t v_x_1538_, lean_object* v_x_1539_, lean_object* v_x_1540_){
_start:
{
lean_object* v___x_1541_; 
v___x_1541_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(v_x_1536_, v_x_1537_, v_x_1538_, v_x_1539_, v_x_1540_);
return v___x_1541_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1542_, lean_object* v_x_1543_, lean_object* v_x_1544_, lean_object* v_x_1545_, lean_object* v_x_1546_, lean_object* v_x_1547_){
_start:
{
size_t v_x_33541__boxed_1548_; size_t v_x_33542__boxed_1549_; lean_object* v_res_1550_; 
v_x_33541__boxed_1548_ = lean_unbox_usize(v_x_1544_);
lean_dec(v_x_1544_);
v_x_33542__boxed_1549_ = lean_unbox_usize(v_x_1545_);
lean_dec(v_x_1545_);
v_res_1550_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0(v_00_u03b2_1542_, v_x_1543_, v_x_33541__boxed_1548_, v_x_33542__boxed_1549_, v_x_1546_, v_x_1547_);
return v_res_1550_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1551_, lean_object* v_n_1552_, lean_object* v_k_1553_, lean_object* v_v_1554_){
_start:
{
lean_object* v___x_1555_; 
v___x_1555_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1___redArg(v_n_1552_, v_k_1553_, v_v_1554_);
return v___x_1555_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1556_, size_t v_depth_1557_, lean_object* v_keys_1558_, lean_object* v_vals_1559_, lean_object* v_heq_1560_, lean_object* v_i_1561_, lean_object* v_entries_1562_){
_start:
{
lean_object* v___x_1563_; 
v___x_1563_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg(v_depth_1557_, v_keys_1558_, v_vals_1559_, v_i_1561_, v_entries_1562_);
return v___x_1563_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1564_, lean_object* v_depth_1565_, lean_object* v_keys_1566_, lean_object* v_vals_1567_, lean_object* v_heq_1568_, lean_object* v_i_1569_, lean_object* v_entries_1570_){
_start:
{
size_t v_depth_boxed_1571_; lean_object* v_res_1572_; 
v_depth_boxed_1571_ = lean_unbox_usize(v_depth_1565_);
lean_dec(v_depth_1565_);
v_res_1572_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2(v_00_u03b2_1564_, v_depth_boxed_1571_, v_keys_1566_, v_vals_1567_, v_heq_1568_, v_i_1569_, v_entries_1570_);
lean_dec_ref(v_vals_1567_);
lean_dec_ref(v_keys_1566_);
return v_res_1572_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1_spec__10(lean_object* v_00_u03b2_1573_, lean_object* v_x_1574_, lean_object* v_x_1575_, lean_object* v_x_1576_, lean_object* v_x_1577_){
_start:
{
lean_object* v___x_1578_; 
v___x_1578_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1_spec__10___redArg(v_x_1574_, v_x_1575_, v_x_1576_, v_x_1577_);
return v___x_1578_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(lean_object* v_e_1579_, lean_object* v___y_1580_){
_start:
{
uint8_t v___x_1582_; 
v___x_1582_ = l_Lean_Expr_hasMVar(v_e_1579_);
if (v___x_1582_ == 0)
{
lean_object* v___x_1583_; 
v___x_1583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1583_, 0, v_e_1579_);
return v___x_1583_;
}
else
{
lean_object* v___x_1584_; lean_object* v_mctx_1585_; lean_object* v___x_1586_; lean_object* v_fst_1587_; lean_object* v_snd_1588_; lean_object* v___x_1589_; lean_object* v_cache_1590_; lean_object* v_zetaDeltaFVarIds_1591_; lean_object* v_postponed_1592_; lean_object* v_diag_1593_; lean_object* v___x_1595_; uint8_t v_isShared_1596_; uint8_t v_isSharedCheck_1602_; 
v___x_1584_ = lean_st_ref_get(v___y_1580_);
v_mctx_1585_ = lean_ctor_get(v___x_1584_, 0);
lean_inc_ref(v_mctx_1585_);
lean_dec(v___x_1584_);
v___x_1586_ = l_Lean_instantiateMVarsCore(v_mctx_1585_, v_e_1579_);
v_fst_1587_ = lean_ctor_get(v___x_1586_, 0);
lean_inc(v_fst_1587_);
v_snd_1588_ = lean_ctor_get(v___x_1586_, 1);
lean_inc(v_snd_1588_);
lean_dec_ref(v___x_1586_);
v___x_1589_ = lean_st_ref_take(v___y_1580_);
v_cache_1590_ = lean_ctor_get(v___x_1589_, 1);
v_zetaDeltaFVarIds_1591_ = lean_ctor_get(v___x_1589_, 2);
v_postponed_1592_ = lean_ctor_get(v___x_1589_, 3);
v_diag_1593_ = lean_ctor_get(v___x_1589_, 4);
v_isSharedCheck_1602_ = !lean_is_exclusive(v___x_1589_);
if (v_isSharedCheck_1602_ == 0)
{
lean_object* v_unused_1603_; 
v_unused_1603_ = lean_ctor_get(v___x_1589_, 0);
lean_dec(v_unused_1603_);
v___x_1595_ = v___x_1589_;
v_isShared_1596_ = v_isSharedCheck_1602_;
goto v_resetjp_1594_;
}
else
{
lean_inc(v_diag_1593_);
lean_inc(v_postponed_1592_);
lean_inc(v_zetaDeltaFVarIds_1591_);
lean_inc(v_cache_1590_);
lean_dec(v___x_1589_);
v___x_1595_ = lean_box(0);
v_isShared_1596_ = v_isSharedCheck_1602_;
goto v_resetjp_1594_;
}
v_resetjp_1594_:
{
lean_object* v___x_1598_; 
if (v_isShared_1596_ == 0)
{
lean_ctor_set(v___x_1595_, 0, v_snd_1588_);
v___x_1598_ = v___x_1595_;
goto v_reusejp_1597_;
}
else
{
lean_object* v_reuseFailAlloc_1601_; 
v_reuseFailAlloc_1601_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1601_, 0, v_snd_1588_);
lean_ctor_set(v_reuseFailAlloc_1601_, 1, v_cache_1590_);
lean_ctor_set(v_reuseFailAlloc_1601_, 2, v_zetaDeltaFVarIds_1591_);
lean_ctor_set(v_reuseFailAlloc_1601_, 3, v_postponed_1592_);
lean_ctor_set(v_reuseFailAlloc_1601_, 4, v_diag_1593_);
v___x_1598_ = v_reuseFailAlloc_1601_;
goto v_reusejp_1597_;
}
v_reusejp_1597_:
{
lean_object* v___x_1599_; lean_object* v___x_1600_; 
v___x_1599_ = lean_st_ref_put(v___y_1580_, v___x_1598_);
v___x_1600_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1600_, 0, v_fst_1587_);
return v___x_1600_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg___boxed(lean_object* v_e_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_){
_start:
{
lean_object* v_res_1607_; 
v_res_1607_ = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(v_e_1604_, v___y_1605_);
lean_dec(v___y_1605_);
return v_res_1607_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0(lean_object* v_e_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_){
_start:
{
lean_object* v___x_1620_; 
v___x_1620_ = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(v_e_1608_, v___y_1616_);
return v___x_1620_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___boxed(lean_object* v_e_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_){
_start:
{
lean_object* v_res_1633_; 
v_res_1633_ = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0(v_e_1621_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_, v___y_1628_, v___y_1629_, v___y_1630_, v___y_1631_);
lean_dec(v___y_1631_);
lean_dec_ref(v___y_1630_);
lean_dec(v___y_1629_);
lean_dec_ref(v___y_1628_);
lean_dec(v___y_1627_);
lean_dec_ref(v___y_1626_);
lean_dec(v___y_1625_);
lean_dec_ref(v___y_1624_);
lean_dec(v___y_1623_);
lean_dec(v___y_1622_);
return v_res_1633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkIrrelevant_x3f(lean_object* v_prop_1634_, lean_object* v_generation_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_, lean_object* v_a_1638_, lean_object* v_a_1639_, lean_object* v_a_1640_, lean_object* v_a_1641_, lean_object* v_a_1642_, lean_object* v_a_1643_, lean_object* v_a_1644_, lean_object* v_a_1645_){
_start:
{
uint8_t v_filterFacts_1647_; 
v_filterFacts_1647_ = lean_ctor_get_uint8(v_a_1638_, sizeof(void*)*13);
if (v_filterFacts_1647_ == 0)
{
lean_object* v___x_1648_; lean_object* v___x_1649_; 
lean_dec(v_generation_1635_);
lean_dec_ref(v_prop_1634_);
v___x_1648_ = lean_box(0);
v___x_1649_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1649_, 0, v___x_1648_);
return v___x_1649_;
}
else
{
lean_object* v___x_1650_; lean_object* v_a_1651_; lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1698_; 
v___x_1650_ = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(v_prop_1634_, v_a_1643_);
v_a_1651_ = lean_ctor_get(v___x_1650_, 0);
v_isSharedCheck_1698_ = !lean_is_exclusive(v___x_1650_);
if (v_isSharedCheck_1698_ == 0)
{
v___x_1653_ = v___x_1650_;
v_isShared_1654_ = v_isSharedCheck_1698_;
goto v_resetjp_1652_;
}
else
{
lean_inc(v_a_1651_);
lean_dec(v___x_1650_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1698_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
lean_object* v___x_1655_; 
v___x_1655_ = l_Lean_Meta_Grind_Relevance_checkFact(v_a_1651_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_, v_a_1644_, v_a_1645_);
if (lean_obj_tag(v___x_1655_) == 0)
{
lean_object* v_a_1656_; lean_object* v___x_1658_; uint8_t v_isShared_1659_; uint8_t v_isSharedCheck_1689_; 
v_a_1656_ = lean_ctor_get(v___x_1655_, 0);
v_isSharedCheck_1689_ = !lean_is_exclusive(v___x_1655_);
if (v_isSharedCheck_1689_ == 0)
{
v___x_1658_ = v___x_1655_;
v_isShared_1659_ = v_isSharedCheck_1689_;
goto v_resetjp_1657_;
}
else
{
lean_inc(v_a_1656_);
lean_dec(v___x_1655_);
v___x_1658_ = lean_box(0);
v_isShared_1659_ = v_isSharedCheck_1689_;
goto v_resetjp_1657_;
}
v_resetjp_1657_:
{
lean_object* v_fst_1660_; uint8_t v___x_1661_; 
v_fst_1660_ = lean_ctor_get(v_a_1656_, 0);
v___x_1661_ = lean_unbox(v_fst_1660_);
if (v___x_1661_ == 0)
{
lean_object* v_snd_1662_; lean_object* v___x_1664_; 
lean_dec(v_generation_1635_);
v_snd_1662_ = lean_ctor_get(v_a_1656_, 1);
lean_inc(v_snd_1662_);
lean_dec(v_a_1656_);
if (v_isShared_1654_ == 0)
{
lean_ctor_set_tag(v___x_1653_, 1);
lean_ctor_set(v___x_1653_, 0, v_snd_1662_);
v___x_1664_ = v___x_1653_;
goto v_reusejp_1663_;
}
else
{
lean_object* v_reuseFailAlloc_1668_; 
v_reuseFailAlloc_1668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1668_, 0, v_snd_1662_);
v___x_1664_ = v_reuseFailAlloc_1668_;
goto v_reusejp_1663_;
}
v_reusejp_1663_:
{
lean_object* v___x_1666_; 
if (v_isShared_1659_ == 0)
{
lean_ctor_set(v___x_1658_, 0, v___x_1664_);
v___x_1666_ = v___x_1658_;
goto v_reusejp_1665_;
}
else
{
lean_object* v_reuseFailAlloc_1667_; 
v_reuseFailAlloc_1667_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1667_, 0, v___x_1664_);
v___x_1666_ = v_reuseFailAlloc_1667_;
goto v_reusejp_1665_;
}
v_reusejp_1665_:
{
return v___x_1666_;
}
}
}
else
{
lean_object* v_snd_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; 
lean_del_object(v___x_1658_);
lean_del_object(v___x_1653_);
v_snd_1669_ = lean_ctor_get(v_a_1656_, 1);
lean_inc(v_snd_1669_);
lean_dec(v_a_1656_);
v___x_1670_ = l_Lean_Meta_Grind_Relevance_getRelevantKeys(v_snd_1669_);
lean_dec(v_snd_1669_);
v___x_1671_ = l_Lean_Meta_Grind_Relevance_registerKeys(v___x_1670_, v_generation_1635_, v_a_1636_, v_a_1637_, v_a_1638_, v_a_1639_, v_a_1640_, v_a_1641_, v_a_1642_, v_a_1643_, v_a_1644_, v_a_1645_);
lean_dec_ref(v___x_1670_);
if (lean_obj_tag(v___x_1671_) == 0)
{
lean_object* v___x_1673_; uint8_t v_isShared_1674_; uint8_t v_isSharedCheck_1679_; 
v_isSharedCheck_1679_ = !lean_is_exclusive(v___x_1671_);
if (v_isSharedCheck_1679_ == 0)
{
lean_object* v_unused_1680_; 
v_unused_1680_ = lean_ctor_get(v___x_1671_, 0);
lean_dec(v_unused_1680_);
v___x_1673_ = v___x_1671_;
v_isShared_1674_ = v_isSharedCheck_1679_;
goto v_resetjp_1672_;
}
else
{
lean_dec(v___x_1671_);
v___x_1673_ = lean_box(0);
v_isShared_1674_ = v_isSharedCheck_1679_;
goto v_resetjp_1672_;
}
v_resetjp_1672_:
{
lean_object* v___x_1675_; lean_object* v___x_1677_; 
v___x_1675_ = lean_box(0);
if (v_isShared_1674_ == 0)
{
lean_ctor_set(v___x_1673_, 0, v___x_1675_);
v___x_1677_ = v___x_1673_;
goto v_reusejp_1676_;
}
else
{
lean_object* v_reuseFailAlloc_1678_; 
v_reuseFailAlloc_1678_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1678_, 0, v___x_1675_);
v___x_1677_ = v_reuseFailAlloc_1678_;
goto v_reusejp_1676_;
}
v_reusejp_1676_:
{
return v___x_1677_;
}
}
}
else
{
lean_object* v_a_1681_; lean_object* v___x_1683_; uint8_t v_isShared_1684_; uint8_t v_isSharedCheck_1688_; 
v_a_1681_ = lean_ctor_get(v___x_1671_, 0);
v_isSharedCheck_1688_ = !lean_is_exclusive(v___x_1671_);
if (v_isSharedCheck_1688_ == 0)
{
v___x_1683_ = v___x_1671_;
v_isShared_1684_ = v_isSharedCheck_1688_;
goto v_resetjp_1682_;
}
else
{
lean_inc(v_a_1681_);
lean_dec(v___x_1671_);
v___x_1683_ = lean_box(0);
v_isShared_1684_ = v_isSharedCheck_1688_;
goto v_resetjp_1682_;
}
v_resetjp_1682_:
{
lean_object* v___x_1686_; 
if (v_isShared_1684_ == 0)
{
v___x_1686_ = v___x_1683_;
goto v_reusejp_1685_;
}
else
{
lean_object* v_reuseFailAlloc_1687_; 
v_reuseFailAlloc_1687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1687_, 0, v_a_1681_);
v___x_1686_ = v_reuseFailAlloc_1687_;
goto v_reusejp_1685_;
}
v_reusejp_1685_:
{
return v___x_1686_;
}
}
}
}
}
}
else
{
lean_object* v_a_1690_; lean_object* v___x_1692_; uint8_t v_isShared_1693_; uint8_t v_isSharedCheck_1697_; 
lean_del_object(v___x_1653_);
lean_dec(v_generation_1635_);
v_a_1690_ = lean_ctor_get(v___x_1655_, 0);
v_isSharedCheck_1697_ = !lean_is_exclusive(v___x_1655_);
if (v_isSharedCheck_1697_ == 0)
{
v___x_1692_ = v___x_1655_;
v_isShared_1693_ = v_isSharedCheck_1697_;
goto v_resetjp_1691_;
}
else
{
lean_inc(v_a_1690_);
lean_dec(v___x_1655_);
v___x_1692_ = lean_box(0);
v_isShared_1693_ = v_isSharedCheck_1697_;
goto v_resetjp_1691_;
}
v_resetjp_1691_:
{
lean_object* v___x_1695_; 
if (v_isShared_1693_ == 0)
{
v___x_1695_ = v___x_1692_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v_a_1690_);
v___x_1695_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
return v___x_1695_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkIrrelevant_x3f___boxed(lean_object* v_prop_1699_, lean_object* v_generation_1700_, lean_object* v_a_1701_, lean_object* v_a_1702_, lean_object* v_a_1703_, lean_object* v_a_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_, lean_object* v_a_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_){
_start:
{
lean_object* v_res_1712_; 
v_res_1712_ = l_Lean_Meta_Grind_checkIrrelevant_x3f(v_prop_1699_, v_generation_1700_, v_a_1701_, v_a_1702_, v_a_1703_, v_a_1704_, v_a_1705_, v_a_1706_, v_a_1707_, v_a_1708_, v_a_1709_, v_a_1710_);
lean_dec(v_a_1710_);
lean_dec_ref(v_a_1709_);
lean_dec(v_a_1708_);
lean_dec_ref(v_a_1707_);
lean_dec(v_a_1706_);
lean_dec_ref(v_a_1705_);
lean_dec(v_a_1704_);
lean_dec_ref(v_a_1703_);
lean_dec(v_a_1702_);
lean_dec(v_a_1701_);
return v_res_1712_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_skipFact___redArg___closed__1(void){
_start:
{
lean_object* v___x_1714_; lean_object* v___x_1715_; 
v___x_1714_ = ((lean_object*)(l_Lean_Meta_Grind_skipFact___redArg___closed__0));
v___x_1715_ = l_Lean_stringToMessageData(v___x_1714_);
return v___x_1715_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact___redArg(lean_object* v_proof_1716_, lean_object* v_prop_1717_, lean_object* v_atoms_1718_, lean_object* v_generation_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_){
_start:
{
lean_object* v___y_1727_; lean_object* v_toCold_1786_; lean_object* v_options_1787_; uint8_t v_hasTrace_1788_; 
v_toCold_1786_ = lean_ctor_get(v_a_1723_, 0);
v_options_1787_ = lean_ctor_get(v_toCold_1786_, 2);
v_hasTrace_1788_ = lean_ctor_get_uint8(v_options_1787_, sizeof(void*)*1);
if (v_hasTrace_1788_ == 0)
{
v___y_1727_ = v_a_1720_;
goto v___jp_1726_;
}
else
{
lean_object* v_inheritedTraceOptions_1789_; lean_object* v_cls_1790_; lean_object* v___x_1791_; uint8_t v___x_1792_; 
v_inheritedTraceOptions_1789_ = lean_ctor_get(v_toCold_1786_, 11);
v_cls_1790_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2));
v___x_1791_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5, &l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5);
v___x_1792_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1789_, v_options_1787_, v___x_1791_);
if (v___x_1792_ == 0)
{
v___y_1727_ = v_a_1720_;
goto v___jp_1726_;
}
else
{
lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1796_; 
v___x_1793_ = lean_obj_once(&l_Lean_Meta_Grind_skipFact___redArg___closed__1, &l_Lean_Meta_Grind_skipFact___redArg___closed__1_once, _init_l_Lean_Meta_Grind_skipFact___redArg___closed__1);
lean_inc_ref(v_prop_1717_);
v___x_1794_ = l_Lean_indentExpr(v_prop_1717_);
v___x_1795_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1795_, 0, v___x_1793_);
lean_ctor_set(v___x_1795_, 1, v___x_1794_);
v___x_1796_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(v_cls_1790_, v___x_1795_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_);
if (lean_obj_tag(v___x_1796_) == 0)
{
lean_dec_ref_known(v___x_1796_, 1);
v___y_1727_ = v_a_1720_;
goto v___jp_1726_;
}
else
{
lean_dec(v_generation_1719_);
lean_dec_ref(v_atoms_1718_);
lean_dec_ref(v_prop_1717_);
lean_dec_ref(v_proof_1716_);
return v___x_1796_;
}
}
}
v___jp_1726_:
{
lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v_toGoalState_1730_; lean_object* v_relevance_1731_; lean_object* v_mvarId_1732_; lean_object* v___x_1734_; uint8_t v_isShared_1735_; uint8_t v_isSharedCheck_1784_; 
v___x_1728_ = l_Lean_Meta_Grind_Relevance_getSkippedKeys(v_atoms_1718_);
v___x_1729_ = lean_st_ref_take(v___y_1727_);
v_toGoalState_1730_ = lean_ctor_get(v___x_1729_, 0);
lean_inc_ref(v_toGoalState_1730_);
v_relevance_1731_ = lean_ctor_get(v_toGoalState_1730_, 21);
lean_inc_ref(v_relevance_1731_);
v_mvarId_1732_ = lean_ctor_get(v___x_1729_, 1);
v_isSharedCheck_1784_ = !lean_is_exclusive(v___x_1729_);
if (v_isSharedCheck_1784_ == 0)
{
lean_object* v_unused_1785_; 
v_unused_1785_ = lean_ctor_get(v___x_1729_, 0);
lean_dec(v_unused_1785_);
v___x_1734_ = v___x_1729_;
v_isShared_1735_ = v_isSharedCheck_1784_;
goto v_resetjp_1733_;
}
else
{
lean_inc(v_mvarId_1732_);
lean_dec(v___x_1729_);
v___x_1734_ = lean_box(0);
v_isShared_1735_ = v_isSharedCheck_1784_;
goto v_resetjp_1733_;
}
v_resetjp_1733_:
{
lean_object* v_nextDeclIdx_1736_; lean_object* v_enodeMap_1737_; lean_object* v_exprs_1738_; lean_object* v_parents_1739_; lean_object* v_congrTable_1740_; lean_object* v_appMap_1741_; lean_object* v_indicesFound_1742_; lean_object* v_toProcess_1743_; lean_object* v_internalizing_1744_; uint8_t v_inconsistent_1745_; lean_object* v_nextIdx_1746_; lean_object* v_newRawFacts_1747_; lean_object* v_facts_1748_; lean_object* v_extThms_1749_; lean_object* v_numExtInstances_1750_; lean_object* v_ematch_1751_; lean_object* v_inj_1752_; lean_object* v_split_1753_; lean_object* v_clean_1754_; lean_object* v_sstates_1755_; lean_object* v_goalStack_1756_; uint64_t v_introBase_1757_; lean_object* v_numIntros_1758_; lean_object* v___x_1760_; uint8_t v_isShared_1761_; uint8_t v_isSharedCheck_1782_; 
v_nextDeclIdx_1736_ = lean_ctor_get(v_toGoalState_1730_, 0);
v_enodeMap_1737_ = lean_ctor_get(v_toGoalState_1730_, 1);
v_exprs_1738_ = lean_ctor_get(v_toGoalState_1730_, 2);
v_parents_1739_ = lean_ctor_get(v_toGoalState_1730_, 3);
v_congrTable_1740_ = lean_ctor_get(v_toGoalState_1730_, 4);
v_appMap_1741_ = lean_ctor_get(v_toGoalState_1730_, 5);
v_indicesFound_1742_ = lean_ctor_get(v_toGoalState_1730_, 6);
v_toProcess_1743_ = lean_ctor_get(v_toGoalState_1730_, 7);
v_internalizing_1744_ = lean_ctor_get(v_toGoalState_1730_, 8);
v_inconsistent_1745_ = lean_ctor_get_uint8(v_toGoalState_1730_, sizeof(void*)*22 + 8);
v_nextIdx_1746_ = lean_ctor_get(v_toGoalState_1730_, 9);
v_newRawFacts_1747_ = lean_ctor_get(v_toGoalState_1730_, 10);
v_facts_1748_ = lean_ctor_get(v_toGoalState_1730_, 11);
v_extThms_1749_ = lean_ctor_get(v_toGoalState_1730_, 12);
v_numExtInstances_1750_ = lean_ctor_get(v_toGoalState_1730_, 13);
v_ematch_1751_ = lean_ctor_get(v_toGoalState_1730_, 14);
v_inj_1752_ = lean_ctor_get(v_toGoalState_1730_, 15);
v_split_1753_ = lean_ctor_get(v_toGoalState_1730_, 16);
v_clean_1754_ = lean_ctor_get(v_toGoalState_1730_, 17);
v_sstates_1755_ = lean_ctor_get(v_toGoalState_1730_, 18);
v_goalStack_1756_ = lean_ctor_get(v_toGoalState_1730_, 19);
v_introBase_1757_ = lean_ctor_get_uint64(v_toGoalState_1730_, sizeof(void*)*22);
v_numIntros_1758_ = lean_ctor_get(v_toGoalState_1730_, 20);
v_isSharedCheck_1782_ = !lean_is_exclusive(v_toGoalState_1730_);
if (v_isSharedCheck_1782_ == 0)
{
lean_object* v_unused_1783_; 
v_unused_1783_ = lean_ctor_get(v_toGoalState_1730_, 21);
lean_dec(v_unused_1783_);
v___x_1760_ = v_toGoalState_1730_;
v_isShared_1761_ = v_isSharedCheck_1782_;
goto v_resetjp_1759_;
}
else
{
lean_inc(v_numIntros_1758_);
lean_inc(v_goalStack_1756_);
lean_inc(v_sstates_1755_);
lean_inc(v_clean_1754_);
lean_inc(v_split_1753_);
lean_inc(v_inj_1752_);
lean_inc(v_ematch_1751_);
lean_inc(v_numExtInstances_1750_);
lean_inc(v_extThms_1749_);
lean_inc(v_facts_1748_);
lean_inc(v_newRawFacts_1747_);
lean_inc(v_nextIdx_1746_);
lean_inc(v_internalizing_1744_);
lean_inc(v_toProcess_1743_);
lean_inc(v_indicesFound_1742_);
lean_inc(v_appMap_1741_);
lean_inc(v_congrTable_1740_);
lean_inc(v_parents_1739_);
lean_inc(v_exprs_1738_);
lean_inc(v_enodeMap_1737_);
lean_inc(v_nextDeclIdx_1736_);
lean_dec(v_toGoalState_1730_);
v___x_1760_ = lean_box(0);
v_isShared_1761_ = v_isSharedCheck_1782_;
goto v_resetjp_1759_;
}
v_resetjp_1759_:
{
lean_object* v_keys_1762_; lean_object* v_skipped_1763_; lean_object* v___x_1765_; uint8_t v_isShared_1766_; uint8_t v_isSharedCheck_1781_; 
v_keys_1762_ = lean_ctor_get(v_relevance_1731_, 0);
v_skipped_1763_ = lean_ctor_get(v_relevance_1731_, 1);
v_isSharedCheck_1781_ = !lean_is_exclusive(v_relevance_1731_);
if (v_isSharedCheck_1781_ == 0)
{
v___x_1765_ = v_relevance_1731_;
v_isShared_1766_ = v_isSharedCheck_1781_;
goto v_resetjp_1764_;
}
else
{
lean_inc(v_skipped_1763_);
lean_inc(v_keys_1762_);
lean_dec(v_relevance_1731_);
v___x_1765_ = lean_box(0);
v_isShared_1766_ = v_isSharedCheck_1781_;
goto v_resetjp_1764_;
}
v_resetjp_1764_:
{
lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1771_; 
v___x_1767_ = lean_box(0);
v___x_1768_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1768_, 0, v_proof_1716_);
lean_ctor_set(v___x_1768_, 1, v_prop_1717_);
lean_ctor_set(v___x_1768_, 2, v_generation_1719_);
lean_ctor_set(v___x_1768_, 3, v_atoms_1718_);
lean_ctor_set(v___x_1768_, 4, v___x_1728_);
v___x_1769_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1769_, 0, v___x_1768_);
lean_ctor_set(v___x_1769_, 1, v_skipped_1763_);
if (v_isShared_1766_ == 0)
{
lean_ctor_set(v___x_1765_, 1, v___x_1769_);
v___x_1771_ = v___x_1765_;
goto v_reusejp_1770_;
}
else
{
lean_object* v_reuseFailAlloc_1780_; 
v_reuseFailAlloc_1780_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1780_, 0, v_keys_1762_);
lean_ctor_set(v_reuseFailAlloc_1780_, 1, v___x_1769_);
v___x_1771_ = v_reuseFailAlloc_1780_;
goto v_reusejp_1770_;
}
v_reusejp_1770_:
{
lean_object* v___x_1773_; 
if (v_isShared_1761_ == 0)
{
lean_ctor_set(v___x_1760_, 21, v___x_1771_);
v___x_1773_ = v___x_1760_;
goto v_reusejp_1772_;
}
else
{
lean_object* v_reuseFailAlloc_1779_; 
v_reuseFailAlloc_1779_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_1779_, 0, v_nextDeclIdx_1736_);
lean_ctor_set(v_reuseFailAlloc_1779_, 1, v_enodeMap_1737_);
lean_ctor_set(v_reuseFailAlloc_1779_, 2, v_exprs_1738_);
lean_ctor_set(v_reuseFailAlloc_1779_, 3, v_parents_1739_);
lean_ctor_set(v_reuseFailAlloc_1779_, 4, v_congrTable_1740_);
lean_ctor_set(v_reuseFailAlloc_1779_, 5, v_appMap_1741_);
lean_ctor_set(v_reuseFailAlloc_1779_, 6, v_indicesFound_1742_);
lean_ctor_set(v_reuseFailAlloc_1779_, 7, v_toProcess_1743_);
lean_ctor_set(v_reuseFailAlloc_1779_, 8, v_internalizing_1744_);
lean_ctor_set(v_reuseFailAlloc_1779_, 9, v_nextIdx_1746_);
lean_ctor_set(v_reuseFailAlloc_1779_, 10, v_newRawFacts_1747_);
lean_ctor_set(v_reuseFailAlloc_1779_, 11, v_facts_1748_);
lean_ctor_set(v_reuseFailAlloc_1779_, 12, v_extThms_1749_);
lean_ctor_set(v_reuseFailAlloc_1779_, 13, v_numExtInstances_1750_);
lean_ctor_set(v_reuseFailAlloc_1779_, 14, v_ematch_1751_);
lean_ctor_set(v_reuseFailAlloc_1779_, 15, v_inj_1752_);
lean_ctor_set(v_reuseFailAlloc_1779_, 16, v_split_1753_);
lean_ctor_set(v_reuseFailAlloc_1779_, 17, v_clean_1754_);
lean_ctor_set(v_reuseFailAlloc_1779_, 18, v_sstates_1755_);
lean_ctor_set(v_reuseFailAlloc_1779_, 19, v_goalStack_1756_);
lean_ctor_set(v_reuseFailAlloc_1779_, 20, v_numIntros_1758_);
lean_ctor_set(v_reuseFailAlloc_1779_, 21, v___x_1771_);
lean_ctor_set_uint8(v_reuseFailAlloc_1779_, sizeof(void*)*22 + 8, v_inconsistent_1745_);
lean_ctor_set_uint64(v_reuseFailAlloc_1779_, sizeof(void*)*22, v_introBase_1757_);
v___x_1773_ = v_reuseFailAlloc_1779_;
goto v_reusejp_1772_;
}
v_reusejp_1772_:
{
lean_object* v___x_1775_; 
if (v_isShared_1735_ == 0)
{
lean_ctor_set(v___x_1734_, 0, v___x_1773_);
v___x_1775_ = v___x_1734_;
goto v_reusejp_1774_;
}
else
{
lean_object* v_reuseFailAlloc_1778_; 
v_reuseFailAlloc_1778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1778_, 0, v___x_1773_);
lean_ctor_set(v_reuseFailAlloc_1778_, 1, v_mvarId_1732_);
v___x_1775_ = v_reuseFailAlloc_1778_;
goto v_reusejp_1774_;
}
v_reusejp_1774_:
{
lean_object* v___x_1776_; lean_object* v___x_1777_; 
v___x_1776_ = lean_st_ref_put(v___y_1727_, v___x_1775_);
v___x_1777_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1777_, 0, v___x_1767_);
return v___x_1777_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact___redArg___boxed(lean_object* v_proof_1797_, lean_object* v_prop_1798_, lean_object* v_atoms_1799_, lean_object* v_generation_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_){
_start:
{
lean_object* v_res_1807_; 
v_res_1807_ = l_Lean_Meta_Grind_skipFact___redArg(v_proof_1797_, v_prop_1798_, v_atoms_1799_, v_generation_1800_, v_a_1801_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_);
lean_dec(v_a_1805_);
lean_dec_ref(v_a_1804_);
lean_dec(v_a_1803_);
lean_dec_ref(v_a_1802_);
lean_dec(v_a_1801_);
return v_res_1807_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact(lean_object* v_proof_1808_, lean_object* v_prop_1809_, lean_object* v_atoms_1810_, lean_object* v_generation_1811_, lean_object* v_a_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_){
_start:
{
lean_object* v___x_1823_; 
v___x_1823_ = l_Lean_Meta_Grind_skipFact___redArg(v_proof_1808_, v_prop_1809_, v_atoms_1810_, v_generation_1811_, v_a_1812_, v_a_1818_, v_a_1819_, v_a_1820_, v_a_1821_);
return v___x_1823_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact___boxed(lean_object* v_proof_1824_, lean_object* v_prop_1825_, lean_object* v_atoms_1826_, lean_object* v_generation_1827_, lean_object* v_a_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_, lean_object* v_a_1831_, lean_object* v_a_1832_, lean_object* v_a_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_){
_start:
{
lean_object* v_res_1839_; 
v_res_1839_ = l_Lean_Meta_Grind_skipFact(v_proof_1824_, v_prop_1825_, v_atoms_1826_, v_generation_1827_, v_a_1828_, v_a_1829_, v_a_1830_, v_a_1831_, v_a_1832_, v_a_1833_, v_a_1834_, v_a_1835_, v_a_1836_, v_a_1837_);
lean_dec(v_a_1837_);
lean_dec_ref(v_a_1836_);
lean_dec(v_a_1835_);
lean_dec_ref(v_a_1834_);
lean_dec(v_a_1833_);
lean_dec_ref(v_a_1832_);
lean_dec(v_a_1831_);
lean_dec_ref(v_a_1830_);
lean_dec(v_a_1829_);
lean_dec(v_a_1828_);
return v_res_1839_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_filterFact(lean_object* v_prop_1840_, lean_object* v_proof_1841_, lean_object* v_generation_1842_, lean_object* v_a_1843_, lean_object* v_a_1844_, lean_object* v_a_1845_, lean_object* v_a_1846_, lean_object* v_a_1847_, lean_object* v_a_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_, lean_object* v_a_1851_, lean_object* v_a_1852_){
_start:
{
lean_object* v___x_1854_; 
lean_inc(v_generation_1842_);
lean_inc_ref(v_prop_1840_);
v___x_1854_ = l_Lean_Meta_Grind_checkIrrelevant_x3f(v_prop_1840_, v_generation_1842_, v_a_1843_, v_a_1844_, v_a_1845_, v_a_1846_, v_a_1847_, v_a_1848_, v_a_1849_, v_a_1850_, v_a_1851_, v_a_1852_);
if (lean_obj_tag(v___x_1854_) == 0)
{
lean_object* v_a_1855_; lean_object* v___x_1857_; uint8_t v_isShared_1858_; uint8_t v_isSharedCheck_1884_; 
v_a_1855_ = lean_ctor_get(v___x_1854_, 0);
v_isSharedCheck_1884_ = !lean_is_exclusive(v___x_1854_);
if (v_isSharedCheck_1884_ == 0)
{
v___x_1857_ = v___x_1854_;
v_isShared_1858_ = v_isSharedCheck_1884_;
goto v_resetjp_1856_;
}
else
{
lean_inc(v_a_1855_);
lean_dec(v___x_1854_);
v___x_1857_ = lean_box(0);
v_isShared_1858_ = v_isSharedCheck_1884_;
goto v_resetjp_1856_;
}
v_resetjp_1856_:
{
if (lean_obj_tag(v_a_1855_) == 1)
{
lean_object* v_val_1859_; lean_object* v___x_1860_; 
lean_del_object(v___x_1857_);
v_val_1859_ = lean_ctor_get(v_a_1855_, 0);
lean_inc(v_val_1859_);
lean_dec_ref_known(v_a_1855_, 1);
v___x_1860_ = l_Lean_Meta_Grind_skipFact___redArg(v_proof_1841_, v_prop_1840_, v_val_1859_, v_generation_1842_, v_a_1843_, v_a_1849_, v_a_1850_, v_a_1851_, v_a_1852_);
if (lean_obj_tag(v___x_1860_) == 0)
{
lean_object* v___x_1862_; uint8_t v_isShared_1863_; uint8_t v_isSharedCheck_1869_; 
v_isSharedCheck_1869_ = !lean_is_exclusive(v___x_1860_);
if (v_isSharedCheck_1869_ == 0)
{
lean_object* v_unused_1870_; 
v_unused_1870_ = lean_ctor_get(v___x_1860_, 0);
lean_dec(v_unused_1870_);
v___x_1862_ = v___x_1860_;
v_isShared_1863_ = v_isSharedCheck_1869_;
goto v_resetjp_1861_;
}
else
{
lean_dec(v___x_1860_);
v___x_1862_ = lean_box(0);
v_isShared_1863_ = v_isSharedCheck_1869_;
goto v_resetjp_1861_;
}
v_resetjp_1861_:
{
uint8_t v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1867_; 
v___x_1864_ = 0;
v___x_1865_ = lean_box(v___x_1864_);
if (v_isShared_1863_ == 0)
{
lean_ctor_set(v___x_1862_, 0, v___x_1865_);
v___x_1867_ = v___x_1862_;
goto v_reusejp_1866_;
}
else
{
lean_object* v_reuseFailAlloc_1868_; 
v_reuseFailAlloc_1868_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1868_, 0, v___x_1865_);
v___x_1867_ = v_reuseFailAlloc_1868_;
goto v_reusejp_1866_;
}
v_reusejp_1866_:
{
return v___x_1867_;
}
}
}
else
{
lean_object* v_a_1871_; lean_object* v___x_1873_; uint8_t v_isShared_1874_; uint8_t v_isSharedCheck_1878_; 
v_a_1871_ = lean_ctor_get(v___x_1860_, 0);
v_isSharedCheck_1878_ = !lean_is_exclusive(v___x_1860_);
if (v_isSharedCheck_1878_ == 0)
{
v___x_1873_ = v___x_1860_;
v_isShared_1874_ = v_isSharedCheck_1878_;
goto v_resetjp_1872_;
}
else
{
lean_inc(v_a_1871_);
lean_dec(v___x_1860_);
v___x_1873_ = lean_box(0);
v_isShared_1874_ = v_isSharedCheck_1878_;
goto v_resetjp_1872_;
}
v_resetjp_1872_:
{
lean_object* v___x_1876_; 
if (v_isShared_1874_ == 0)
{
v___x_1876_ = v___x_1873_;
goto v_reusejp_1875_;
}
else
{
lean_object* v_reuseFailAlloc_1877_; 
v_reuseFailAlloc_1877_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1877_, 0, v_a_1871_);
v___x_1876_ = v_reuseFailAlloc_1877_;
goto v_reusejp_1875_;
}
v_reusejp_1875_:
{
return v___x_1876_;
}
}
}
}
else
{
uint8_t v___x_1879_; lean_object* v___x_1880_; lean_object* v___x_1882_; 
lean_dec(v_a_1855_);
lean_dec(v_generation_1842_);
lean_dec_ref(v_proof_1841_);
lean_dec_ref(v_prop_1840_);
v___x_1879_ = 1;
v___x_1880_ = lean_box(v___x_1879_);
if (v_isShared_1858_ == 0)
{
lean_ctor_set(v___x_1857_, 0, v___x_1880_);
v___x_1882_ = v___x_1857_;
goto v_reusejp_1881_;
}
else
{
lean_object* v_reuseFailAlloc_1883_; 
v_reuseFailAlloc_1883_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1883_, 0, v___x_1880_);
v___x_1882_ = v_reuseFailAlloc_1883_;
goto v_reusejp_1881_;
}
v_reusejp_1881_:
{
return v___x_1882_;
}
}
}
}
else
{
lean_object* v_a_1885_; lean_object* v___x_1887_; uint8_t v_isShared_1888_; uint8_t v_isSharedCheck_1892_; 
lean_dec(v_generation_1842_);
lean_dec_ref(v_proof_1841_);
lean_dec_ref(v_prop_1840_);
v_a_1885_ = lean_ctor_get(v___x_1854_, 0);
v_isSharedCheck_1892_ = !lean_is_exclusive(v___x_1854_);
if (v_isSharedCheck_1892_ == 0)
{
v___x_1887_ = v___x_1854_;
v_isShared_1888_ = v_isSharedCheck_1892_;
goto v_resetjp_1886_;
}
else
{
lean_inc(v_a_1885_);
lean_dec(v___x_1854_);
v___x_1887_ = lean_box(0);
v_isShared_1888_ = v_isSharedCheck_1892_;
goto v_resetjp_1886_;
}
v_resetjp_1886_:
{
lean_object* v___x_1890_; 
if (v_isShared_1888_ == 0)
{
v___x_1890_ = v___x_1887_;
goto v_reusejp_1889_;
}
else
{
lean_object* v_reuseFailAlloc_1891_; 
v_reuseFailAlloc_1891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1891_, 0, v_a_1885_);
v___x_1890_ = v_reuseFailAlloc_1891_;
goto v_reusejp_1889_;
}
v_reusejp_1889_:
{
return v___x_1890_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_filterFact___boxed(lean_object* v_prop_1893_, lean_object* v_proof_1894_, lean_object* v_generation_1895_, lean_object* v_a_1896_, lean_object* v_a_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_, lean_object* v_a_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_){
_start:
{
lean_object* v_res_1907_; 
v_res_1907_ = l_Lean_Meta_Grind_filterFact(v_prop_1893_, v_proof_1894_, v_generation_1895_, v_a_1896_, v_a_1897_, v_a_1898_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_);
lean_dec(v_a_1905_);
lean_dec_ref(v_a_1904_);
lean_dec(v_a_1903_);
lean_dec_ref(v_a_1902_);
lean_dec(v_a_1901_);
lean_dec_ref(v_a_1900_);
lean_dec(v_a_1899_);
lean_dec_ref(v_a_1898_);
lean_dec(v_a_1897_);
lean_dec(v_a_1896_);
return v_res_1907_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_registerRelevantFact(lean_object* v_prop_1908_, lean_object* v_generation_1909_, lean_object* v_a_1910_, lean_object* v_a_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_){
_start:
{
uint8_t v_filterFacts_1921_; 
v_filterFacts_1921_ = lean_ctor_get_uint8(v_a_1912_, sizeof(void*)*13);
if (v_filterFacts_1921_ == 0)
{
lean_object* v___x_1922_; lean_object* v___x_1923_; 
lean_dec(v_generation_1909_);
lean_dec_ref(v_prop_1908_);
v___x_1922_ = lean_box(0);
v___x_1923_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1923_, 0, v___x_1922_);
return v___x_1923_;
}
else
{
lean_object* v___x_1924_; lean_object* v_a_1925_; lean_object* v___x_1926_; 
v___x_1924_ = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(v_prop_1908_, v_a_1917_);
v_a_1925_ = lean_ctor_get(v___x_1924_, 0);
lean_inc(v_a_1925_);
lean_dec_ref(v___x_1924_);
v___x_1926_ = l_Lean_Meta_Grind_getConfig___redArg(v_a_1912_);
if (lean_obj_tag(v___x_1926_) == 0)
{
lean_object* v_a_1927_; uint8_t v___y_1929_; lean_object* v_ematch_1934_; lean_object* v_genLocal_1935_; lean_object* v___x_1936_; uint8_t v___x_1937_; 
v_a_1927_ = lean_ctor_get(v___x_1926_, 0);
lean_inc(v_a_1927_);
lean_dec_ref_known(v___x_1926_, 1);
v_ematch_1934_ = lean_ctor_get(v_a_1927_, 2);
lean_inc(v_ematch_1934_);
v_genLocal_1935_ = lean_ctor_get(v_a_1927_, 4);
lean_inc(v_genLocal_1935_);
lean_dec(v_a_1927_);
v___x_1936_ = lean_unsigned_to_nat(0u);
v___x_1937_ = lean_nat_dec_lt(v___x_1936_, v_ematch_1934_);
lean_dec(v_ematch_1934_);
if (v___x_1937_ == 0)
{
lean_dec(v_genLocal_1935_);
v___y_1929_ = v___x_1937_;
goto v___jp_1928_;
}
else
{
uint8_t v___x_1938_; 
v___x_1938_ = lean_nat_dec_lt(v___x_1936_, v_genLocal_1935_);
lean_dec(v_genLocal_1935_);
v___y_1929_ = v___x_1938_;
goto v___jp_1928_;
}
v___jp_1928_:
{
lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; 
v___x_1930_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
v___x_1931_ = l_Lean_Meta_Grind_Relevance_collectAtoms(v_a_1925_, v___y_1929_, v___x_1930_);
v___x_1932_ = l_Lean_Meta_Grind_Relevance_getRelevantKeys(v___x_1931_);
lean_dec_ref(v___x_1931_);
v___x_1933_ = l_Lean_Meta_Grind_Relevance_registerKeys(v___x_1932_, v_generation_1909_, v_a_1910_, v_a_1911_, v_a_1912_, v_a_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_);
lean_dec_ref(v___x_1932_);
return v___x_1933_;
}
}
else
{
lean_object* v_a_1939_; lean_object* v___x_1941_; uint8_t v_isShared_1942_; uint8_t v_isSharedCheck_1946_; 
lean_dec(v_a_1925_);
lean_dec(v_generation_1909_);
v_a_1939_ = lean_ctor_get(v___x_1926_, 0);
v_isSharedCheck_1946_ = !lean_is_exclusive(v___x_1926_);
if (v_isSharedCheck_1946_ == 0)
{
v___x_1941_ = v___x_1926_;
v_isShared_1942_ = v_isSharedCheck_1946_;
goto v_resetjp_1940_;
}
else
{
lean_inc(v_a_1939_);
lean_dec(v___x_1926_);
v___x_1941_ = lean_box(0);
v_isShared_1942_ = v_isSharedCheck_1946_;
goto v_resetjp_1940_;
}
v_resetjp_1940_:
{
lean_object* v___x_1944_; 
if (v_isShared_1942_ == 0)
{
v___x_1944_ = v___x_1941_;
goto v_reusejp_1943_;
}
else
{
lean_object* v_reuseFailAlloc_1945_; 
v_reuseFailAlloc_1945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1945_, 0, v_a_1939_);
v___x_1944_ = v_reuseFailAlloc_1945_;
goto v_reusejp_1943_;
}
v_reusejp_1943_:
{
return v___x_1944_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_registerRelevantFact___boxed(lean_object* v_prop_1947_, lean_object* v_generation_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_, lean_object* v_a_1952_, lean_object* v_a_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_, lean_object* v_a_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_){
_start:
{
lean_object* v_res_1960_; 
v_res_1960_ = l_Lean_Meta_Grind_registerRelevantFact(v_prop_1947_, v_generation_1948_, v_a_1949_, v_a_1950_, v_a_1951_, v_a_1952_, v_a_1953_, v_a_1954_, v_a_1955_, v_a_1956_, v_a_1957_, v_a_1958_);
lean_dec(v_a_1958_);
lean_dec_ref(v_a_1957_);
lean_dec(v_a_1956_);
lean_dec_ref(v_a_1955_);
lean_dec(v_a_1954_);
lean_dec_ref(v_a_1953_);
lean_dec(v_a_1952_);
lean_dec_ref(v_a_1951_);
lean_dec(v_a_1950_);
lean_dec(v_a_1949_);
return v_res_1960_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; 
v___x_2018_ = lean_unsigned_to_nat(2530342220u);
v___x_2019_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__22_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_));
v___x_2020_ = l_Lean_Name_num___override(v___x_2019_, v___x_2018_);
return v___x_2020_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2022_; lean_object* v___x_2023_; lean_object* v___x_2024_; 
v___x_2022_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__24_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_));
v___x_2023_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_);
v___x_2024_ = l_Lean_Name_str___override(v___x_2023_, v___x_2022_);
return v___x_2024_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; 
v___x_2026_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__26_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_));
v___x_2027_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_);
v___x_2028_ = l_Lean_Name_str___override(v___x_2027_, v___x_2026_);
return v___x_2028_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; 
v___x_2029_ = lean_unsigned_to_nat(2u);
v___x_2030_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_);
v___x_2031_ = l_Lean_Name_num___override(v___x_2030_, v___x_2029_);
return v___x_2031_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2033_; uint8_t v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; 
v___x_2033_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2));
v___x_2034_ = 0;
v___x_2035_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_);
v___x_2036_ = l_Lean_registerTraceClass(v___x_2033_, v___x_2034_, v___x_2035_);
return v___x_2036_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2____boxed(lean_object* v_a_2037_){
_start:
{
lean_object* v_res_2038_; 
v_res_2038_ = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_();
return v_res_2038_;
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
res = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_();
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
