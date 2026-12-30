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
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Meta_Grind_Solvers_isRelevantAtom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isProp(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_checkFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__1_value;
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_containsRelevantSymbol___redArg(lean_object* v_e_279_, lean_object* v_a_280_){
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
else
{
lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_287_ = lean_box(v___x_283_);
v___x_288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_288_, 0, v___x_287_);
return v___x_288_;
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
if (lean_ptr_tag(v___x_346_) == 0)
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
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg(lean_object* v_keys_523_, lean_object* v_k_524_, uint8_t v_miss_525_, size_t v_i_526_){
_start:
{
size_t v___x_527_; uint8_t v___x_528_; 
v___x_527_ = lean_array_size(v_keys_523_);
v___x_528_ = lean_usize_dec_lt(v_i_526_, v___x_527_);
if (v___x_528_ == 0)
{
return v_miss_525_;
}
else
{
lean_object* v_key_529_; uint8_t v___x_530_; 
v_key_529_ = lean_array_uget_borrowed(v_keys_523_, v_i_526_);
v___x_530_ = lean_expr_eqv(v_k_524_, v_key_529_);
if (v___x_530_ == 0)
{
size_t v___x_531_; size_t v___x_532_; 
v___x_531_ = ((size_t)1ULL);
v___x_532_ = lean_usize_add(v_i_526_, v___x_531_);
v_i_526_ = v___x_532_;
goto _start;
}
else
{
return v___x_530_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_keys_534_, lean_object* v_k_535_, lean_object* v_miss_536_, lean_object* v_i_537_){
_start:
{
uint8_t v_miss_boxed_538_; size_t v_i_boxed_539_; uint8_t v_res_540_; lean_object* v_r_541_; 
v_miss_boxed_538_ = lean_unbox(v_miss_536_);
v_i_boxed_539_ = lean_unbox_usize(v_i_537_);
lean_dec(v_i_537_);
v_res_540_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg(v_keys_534_, v_k_535_, v_miss_boxed_538_, v_i_boxed_539_);
lean_dec_ref(v_k_535_);
lean_dec_ref(v_keys_534_);
v_r_541_ = lean_box(v_res_540_);
return v_r_541_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg(lean_object* v_x_542_, size_t v_x_543_, lean_object* v_x_544_){
_start:
{
if (lean_ptr_tag(v_x_542_) == 0)
{
lean_object* v_es_545_; lean_object* v___x_546_; size_t v___x_547_; size_t v___x_548_; lean_object* v_j_549_; lean_object* v___x_550_; 
v_es_545_ = lean_ctor_get(v_x_542_, 0);
v___x_546_ = lean_box(2);
v___x_547_ = ((size_t)31ULL);
v___x_548_ = lean_usize_land(v_x_543_, v___x_547_);
v_j_549_ = lean_usize_to_nat(v___x_548_);
v___x_550_ = lean_array_get_borrowed(v___x_546_, v_es_545_, v_j_549_);
lean_dec(v_j_549_);
switch(lean_obj_tag(v___x_550_))
{
case 0:
{
lean_object* v_key_551_; uint8_t v___x_552_; 
v_key_551_ = lean_ctor_get(v___x_550_, 0);
v___x_552_ = lean_expr_eqv(v_x_544_, v_key_551_);
return v___x_552_;
}
case 1:
{
lean_object* v_node_553_; size_t v___x_554_; size_t v___x_555_; 
v_node_553_ = lean_ctor_get(v___x_550_, 0);
v___x_554_ = ((size_t)5ULL);
v___x_555_ = lean_usize_shift_right(v_x_543_, v___x_554_);
v_x_542_ = v_node_553_;
v_x_543_ = v___x_555_;
goto _start;
}
case 2:
{
uint8_t v___x_557_; 
v___x_557_ = 0;
return v___x_557_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_558_; uint8_t v___x_559_; size_t v_i_560_; uint8_t v___x_561_; 
v_ks_558_ = lean_ctor_get(v_x_542_, 0);
v___x_559_ = 0;
v_i_560_ = ((size_t)0ULL);
v___x_561_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg(v_ks_558_, v_x_544_, v___x_559_, v_i_560_);
return v___x_561_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg___boxed(lean_object* v_x_562_, lean_object* v_x_563_, lean_object* v_x_564_){
_start:
{
size_t v_x_10031__boxed_565_; uint8_t v_res_566_; lean_object* v_r_567_; 
v_x_10031__boxed_565_ = lean_unbox_usize(v_x_563_);
lean_dec(v_x_563_);
v_res_566_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg(v_x_562_, v_x_10031__boxed_565_, v_x_564_);
lean_dec_ref(v_x_564_);
lean_dec_ref(v_x_562_);
v_r_567_ = lean_box(v_res_566_);
return v_r_567_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(lean_object* v_x_568_, lean_object* v_x_569_){
_start:
{
uint64_t v___x_570_; size_t v___x_571_; uint8_t v___x_572_; 
v___x_570_ = l_Lean_Expr_hash(v_x_569_);
v___x_571_ = lean_uint64_to_usize(v___x_570_);
v___x_572_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg(v_x_568_, v___x_571_, v_x_569_);
return v___x_572_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg___boxed(lean_object* v_x_573_, lean_object* v_x_574_){
_start:
{
uint8_t v_res_575_; lean_object* v_r_576_; 
v_res_575_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(v_x_573_, v_x_574_);
lean_dec_ref(v_x_574_);
lean_dec_ref(v_x_573_);
v_r_576_ = lean_box(v_res_575_);
return v_r_576_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2(lean_object* v___x_577_, lean_object* v_as_578_, size_t v_i_579_, size_t v_stop_580_){
_start:
{
uint8_t v___x_581_; 
v___x_581_ = lean_usize_dec_eq(v_i_579_, v_stop_580_);
if (v___x_581_ == 0)
{
lean_object* v___x_582_; uint8_t v___x_583_; 
v___x_582_ = lean_array_uget_borrowed(v_as_578_, v_i_579_);
v___x_583_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(v___x_577_, v___x_582_);
if (v___x_583_ == 0)
{
size_t v___x_584_; size_t v___x_585_; 
v___x_584_ = ((size_t)1ULL);
v___x_585_ = lean_usize_add(v_i_579_, v___x_584_);
v_i_579_ = v___x_585_;
goto _start;
}
else
{
return v___x_583_;
}
}
else
{
uint8_t v___x_587_; 
v___x_587_ = 0;
return v___x_587_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2___boxed(lean_object* v___x_588_, lean_object* v_as_589_, lean_object* v_i_590_, lean_object* v_stop_591_){
_start:
{
size_t v_i_boxed_592_; size_t v_stop_boxed_593_; uint8_t v_res_594_; lean_object* v_r_595_; 
v_i_boxed_592_ = lean_unbox_usize(v_i_590_);
lean_dec(v_i_590_);
v_stop_boxed_593_ = lean_unbox_usize(v_stop_591_);
lean_dec(v_stop_591_);
v_res_594_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2(v___x_588_, v_as_589_, v_i_boxed_592_, v_stop_boxed_593_);
lean_dec_ref(v_as_589_);
lean_dec_ref(v___x_588_);
v_r_595_ = lean_box(v_res_594_);
return v_r_595_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0(lean_object* v___x_599_, lean_object* v_as_600_, size_t v_sz_601_, size_t v_i_602_, lean_object* v_b_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_){
_start:
{
uint8_t v___x_615_; 
v___x_615_ = lean_usize_dec_lt(v_i_602_, v_sz_601_);
if (v___x_615_ == 0)
{
lean_object* v___x_616_; 
lean_dec_ref(v___x_599_);
v___x_616_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_616_, 0, v_b_603_);
return v___x_616_;
}
else
{
lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v_a_619_; lean_object* v___x_620_; 
lean_dec_ref(v_b_603_);
v___x_617_ = lean_box(0);
v___x_618_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___closed__0));
v_a_619_ = lean_array_uget_borrowed(v_as_600_, v_i_602_);
lean_inc(v_a_619_);
v___x_620_ = l_Lean_Meta_Grind_Relevance_isRelevantAtom(v_a_619_, v___y_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_);
if (lean_ptr_tag(v___x_620_) == 0)
{
lean_object* v_a_621_; lean_object* v___x_623_; uint8_t v_isShared_624_; uint8_t v_isSharedCheck_636_; 
v_a_621_ = lean_ctor_get(v___x_620_, 0);
v_isSharedCheck_636_ = !lean_is_exclusive(v___x_620_);
if (v_isSharedCheck_636_ == 0)
{
v___x_623_ = v___x_620_;
v_isShared_624_ = v_isSharedCheck_636_;
goto v_resetjp_622_;
}
else
{
lean_inc(v_a_621_);
lean_dec(v___x_620_);
v___x_623_ = lean_box(0);
v_isShared_624_ = v_isSharedCheck_636_;
goto v_resetjp_622_;
}
v_resetjp_622_:
{
uint8_t v___x_625_; 
v___x_625_ = lean_unbox(v_a_621_);
lean_dec(v_a_621_);
if (v___x_625_ == 0)
{
size_t v___x_626_; size_t v___x_627_; 
lean_del_object(v___x_623_);
v___x_626_ = ((size_t)1ULL);
v___x_627_ = lean_usize_add(v_i_602_, v___x_626_);
v_i_602_ = v___x_627_;
v_b_603_ = v___x_618_;
goto _start;
}
else
{
lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_634_; 
v___x_629_ = lean_box(v___x_615_);
v___x_630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_630_, 0, v___x_629_);
lean_ctor_set(v___x_630_, 1, v___x_599_);
v___x_631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_631_, 0, v___x_630_);
v___x_632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_632_, 0, v___x_631_);
lean_ctor_set(v___x_632_, 1, v___x_617_);
if (v_isShared_624_ == 0)
{
lean_ctor_set(v___x_623_, 0, v___x_632_);
v___x_634_ = v___x_623_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v___x_632_);
v___x_634_ = v_reuseFailAlloc_635_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
return v___x_634_;
}
}
}
}
else
{
lean_object* v_a_637_; lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_644_; 
lean_dec_ref(v___x_599_);
v_a_637_ = lean_ctor_get(v___x_620_, 0);
v_isSharedCheck_644_ = !lean_is_exclusive(v___x_620_);
if (v_isSharedCheck_644_ == 0)
{
v___x_639_ = v___x_620_;
v_isShared_640_ = v_isSharedCheck_644_;
goto v_resetjp_638_;
}
else
{
lean_inc(v_a_637_);
lean_dec(v___x_620_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_644_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v___x_642_; 
if (v_isShared_640_ == 0)
{
v___x_642_ = v___x_639_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v_a_637_);
v___x_642_ = v_reuseFailAlloc_643_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
return v___x_642_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___boxed(lean_object* v___x_645_, lean_object* v_as_646_, lean_object* v_sz_647_, lean_object* v_i_648_, lean_object* v_b_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_){
_start:
{
size_t v_sz_boxed_661_; size_t v_i_boxed_662_; lean_object* v_res_663_; 
v_sz_boxed_661_ = lean_unbox_usize(v_sz_647_);
lean_dec(v_sz_647_);
v_i_boxed_662_ = lean_unbox_usize(v_i_648_);
lean_dec(v_i_648_);
v_res_663_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0(v___x_645_, v_as_646_, v_sz_boxed_661_, v_i_boxed_662_, v_b_649_, v___y_650_, v___y_651_, v___y_652_, v___y_653_, v___y_654_, v___y_655_, v___y_656_, v___y_657_, v___y_658_, v___y_659_);
lean_dec(v___y_659_);
lean_dec_ref(v___y_658_);
lean_dec(v___y_657_);
lean_dec_ref(v___y_656_);
lean_dec(v___y_655_);
lean_dec_ref(v___y_654_);
lean_dec(v___y_653_);
lean_dec_ref(v___y_652_);
lean_dec(v___y_651_);
lean_dec(v___y_650_);
lean_dec_ref(v_as_646_);
return v_res_663_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_checkFact(lean_object* v_prop_664_, lean_object* v_a_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_){
_start:
{
lean_object* v___y_677_; uint8_t v___y_678_; lean_object* v___x_713_; 
v___x_713_ = l_Lean_Meta_Grind_getConfig___redArg(v_a_667_);
if (lean_ptr_tag(v___x_713_) == 0)
{
lean_object* v_a_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_757_; 
v_a_714_ = lean_ctor_get(v___x_713_, 0);
v_isSharedCheck_757_ = !lean_is_exclusive(v___x_713_);
if (v_isSharedCheck_757_ == 0)
{
v___x_716_ = v___x_713_;
v_isShared_717_ = v_isSharedCheck_757_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_a_714_);
lean_dec(v___x_713_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_757_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
lean_object* v_ematch_718_; lean_object* v_genLocal_719_; lean_object* v___x_720_; uint8_t v___y_722_; uint8_t v___x_755_; 
v_ematch_718_ = lean_ctor_get(v_a_714_, 2);
lean_inc(v_ematch_718_);
v_genLocal_719_ = lean_ctor_get(v_a_714_, 4);
lean_inc(v_genLocal_719_);
lean_dec(v_a_714_);
v___x_720_ = lean_unsigned_to_nat(0u);
v___x_755_ = lean_nat_dec_lt(v___x_720_, v_ematch_718_);
lean_dec(v_ematch_718_);
if (v___x_755_ == 0)
{
lean_dec(v_genLocal_719_);
v___y_722_ = v___x_755_;
goto v___jp_721_;
}
else
{
uint8_t v___x_756_; 
v___x_756_ = lean_nat_dec_lt(v___x_720_, v_genLocal_719_);
lean_dec(v_genLocal_719_);
v___y_722_ = v___x_756_;
goto v___jp_721_;
}
v___jp_721_:
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; uint8_t v___x_726_; uint8_t v___x_727_; 
v___x_723_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
v___x_724_ = l_Lean_Meta_Grind_Relevance_collectAtoms(v_prop_664_, v___y_722_, v___x_723_);
v___x_725_ = lean_array_get_size(v___x_724_);
v___x_726_ = lean_nat_dec_eq(v___x_725_, v___x_720_);
v___x_727_ = 1;
if (v___x_726_ == 0)
{
lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; uint8_t v___x_731_; 
v___x_728_ = lean_st_ref_get(v_a_665_);
v___x_729_ = l_Lean_Meta_Grind_Relevance_getSkippedKeys(v___x_724_);
v___x_730_ = lean_array_get_size(v___x_729_);
v___x_731_ = lean_nat_dec_lt(v___x_720_, v___x_730_);
if (v___x_731_ == 0)
{
lean_dec_ref(v___x_729_);
lean_dec(v___x_728_);
lean_del_object(v___x_716_);
v___y_677_ = v___x_724_;
v___y_678_ = v___x_731_;
goto v___jp_676_;
}
else
{
lean_object* v_toGoalState_732_; lean_object* v_relevance_733_; 
v_toGoalState_732_ = lean_ctor_get(v___x_728_, 0);
lean_inc_ref(v_toGoalState_732_);
lean_dec(v___x_728_);
v_relevance_733_ = lean_ctor_get(v_toGoalState_732_, 21);
lean_inc_ref(v_relevance_733_);
lean_dec_ref(v_toGoalState_732_);
if (v___x_731_ == 0)
{
lean_dec_ref(v_relevance_733_);
lean_dec_ref(v___x_729_);
lean_del_object(v___x_716_);
v___y_677_ = v___x_724_;
v___y_678_ = v___x_731_;
goto v___jp_676_;
}
else
{
lean_object* v_keys_734_; lean_object* v___x_736_; uint8_t v_isShared_737_; uint8_t v_isSharedCheck_748_; 
v_keys_734_ = lean_ctor_get(v_relevance_733_, 0);
v_isSharedCheck_748_ = !lean_is_exclusive(v_relevance_733_);
if (v_isSharedCheck_748_ == 0)
{
lean_object* v_unused_749_; 
v_unused_749_ = lean_ctor_get(v_relevance_733_, 1);
lean_dec(v_unused_749_);
v___x_736_ = v_relevance_733_;
v_isShared_737_ = v_isSharedCheck_748_;
goto v_resetjp_735_;
}
else
{
lean_inc(v_keys_734_);
lean_dec(v_relevance_733_);
v___x_736_ = lean_box(0);
v_isShared_737_ = v_isSharedCheck_748_;
goto v_resetjp_735_;
}
v_resetjp_735_:
{
size_t v___x_738_; size_t v___x_739_; uint8_t v___x_740_; 
v___x_738_ = ((size_t)0ULL);
v___x_739_ = lean_usize_of_nat(v___x_730_);
v___x_740_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_checkFact_spec__2(v_keys_734_, v___x_729_, v___x_738_, v___x_739_);
lean_dec_ref(v___x_729_);
lean_dec_ref(v_keys_734_);
if (v___x_740_ == 0)
{
lean_del_object(v___x_736_);
lean_del_object(v___x_716_);
v___y_677_ = v___x_724_;
v___y_678_ = v___x_740_;
goto v___jp_676_;
}
else
{
lean_object* v___x_741_; lean_object* v___x_743_; 
v___x_741_ = lean_box(v___x_727_);
if (v_isShared_737_ == 0)
{
lean_ctor_set(v___x_736_, 1, v___x_724_);
lean_ctor_set(v___x_736_, 0, v___x_741_);
v___x_743_ = v___x_736_;
goto v_reusejp_742_;
}
else
{
lean_object* v_reuseFailAlloc_747_; 
v_reuseFailAlloc_747_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_747_, 0, v___x_741_);
lean_ctor_set(v_reuseFailAlloc_747_, 1, v___x_724_);
v___x_743_ = v_reuseFailAlloc_747_;
goto v_reusejp_742_;
}
v_reusejp_742_:
{
lean_object* v___x_745_; 
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 0, v___x_743_);
v___x_745_ = v___x_716_;
goto v_reusejp_744_;
}
else
{
lean_object* v_reuseFailAlloc_746_; 
v_reuseFailAlloc_746_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_746_, 0, v___x_743_);
v___x_745_ = v_reuseFailAlloc_746_;
goto v_reusejp_744_;
}
v_reusejp_744_:
{
return v___x_745_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_750_; lean_object* v___x_751_; lean_object* v___x_753_; 
v___x_750_ = lean_box(v___x_727_);
v___x_751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_751_, 0, v___x_750_);
lean_ctor_set(v___x_751_, 1, v___x_724_);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 0, v___x_751_);
v___x_753_ = v___x_716_;
goto v_reusejp_752_;
}
else
{
lean_object* v_reuseFailAlloc_754_; 
v_reuseFailAlloc_754_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_754_, 0, v___x_751_);
v___x_753_ = v_reuseFailAlloc_754_;
goto v_reusejp_752_;
}
v_reusejp_752_:
{
return v___x_753_;
}
}
}
}
}
else
{
lean_object* v_a_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_765_; 
lean_dec_ref(v_prop_664_);
v_a_758_ = lean_ctor_get(v___x_713_, 0);
v_isSharedCheck_765_ = !lean_is_exclusive(v___x_713_);
if (v_isSharedCheck_765_ == 0)
{
v___x_760_ = v___x_713_;
v_isShared_761_ = v_isSharedCheck_765_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_a_758_);
lean_dec(v___x_713_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_765_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
lean_object* v___x_763_; 
if (v_isShared_761_ == 0)
{
v___x_763_ = v___x_760_;
goto v_reusejp_762_;
}
else
{
lean_object* v_reuseFailAlloc_764_; 
v_reuseFailAlloc_764_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_764_, 0, v_a_758_);
v___x_763_ = v_reuseFailAlloc_764_;
goto v_reusejp_762_;
}
v_reusejp_762_:
{
return v___x_763_;
}
}
}
v___jp_676_:
{
lean_object* v___x_679_; size_t v_sz_680_; size_t v___x_681_; lean_object* v___x_682_; 
v___x_679_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0___closed__0));
v_sz_680_ = lean_array_size(v___y_677_);
v___x_681_ = ((size_t)0ULL);
lean_inc_ref(v___y_677_);
v___x_682_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Relevance_checkFact_spec__0(v___y_677_, v___y_677_, v_sz_680_, v___x_681_, v___x_679_, v_a_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_, v_a_672_, v_a_673_, v_a_674_);
if (lean_ptr_tag(v___x_682_) == 0)
{
lean_object* v_a_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_704_; 
v_a_683_ = lean_ctor_get(v___x_682_, 0);
v_isSharedCheck_704_ = !lean_is_exclusive(v___x_682_);
if (v_isSharedCheck_704_ == 0)
{
v___x_685_ = v___x_682_;
v_isShared_686_ = v_isSharedCheck_704_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_a_683_);
lean_dec(v___x_682_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_704_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v_fst_687_; lean_object* v___x_689_; uint8_t v_isShared_690_; uint8_t v_isSharedCheck_702_; 
v_fst_687_ = lean_ctor_get(v_a_683_, 0);
v_isSharedCheck_702_ = !lean_is_exclusive(v_a_683_);
if (v_isSharedCheck_702_ == 0)
{
lean_object* v_unused_703_; 
v_unused_703_ = lean_ctor_get(v_a_683_, 1);
lean_dec(v_unused_703_);
v___x_689_ = v_a_683_;
v_isShared_690_ = v_isSharedCheck_702_;
goto v_resetjp_688_;
}
else
{
lean_inc(v_fst_687_);
lean_dec(v_a_683_);
v___x_689_ = lean_box(0);
v_isShared_690_ = v_isSharedCheck_702_;
goto v_resetjp_688_;
}
v_resetjp_688_:
{
if (!lean_is_scalar(v_fst_687_))
{
lean_object* v_val_698_; lean_object* v___x_700_; 
lean_del_object(v___x_689_);
lean_dec_ref(v___y_677_);
v_val_698_ = lean_ctor_get(v_fst_687_, 0);
lean_inc(v_val_698_);
lean_dec_ref_known(v_fst_687_, 1);
if (v_isShared_686_ == 0)
{
lean_ctor_set(v___x_685_, 0, v_val_698_);
v___x_700_ = v___x_685_;
goto v_reusejp_699_;
}
else
{
lean_object* v_reuseFailAlloc_701_; 
v_reuseFailAlloc_701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_701_, 0, v_val_698_);
v___x_700_ = v_reuseFailAlloc_701_;
goto v_reusejp_699_;
}
v_reusejp_699_:
{
return v___x_700_;
}
}
else
{
lean_object* v___x_691_; lean_object* v___x_693_; 
v___x_691_ = lean_box(v___y_678_);
if (v_isShared_690_ == 0)
{
lean_ctor_set(v___x_689_, 1, v___y_677_);
lean_ctor_set(v___x_689_, 0, v___x_691_);
v___x_693_ = v___x_689_;
goto v_reusejp_692_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v___x_691_);
lean_ctor_set(v_reuseFailAlloc_697_, 1, v___y_677_);
v___x_693_ = v_reuseFailAlloc_697_;
goto v_reusejp_692_;
}
v_reusejp_692_:
{
lean_object* v___x_695_; 
if (v_isShared_686_ == 0)
{
lean_ctor_set(v___x_685_, 0, v___x_693_);
v___x_695_ = v___x_685_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v___x_693_);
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
}
else
{
lean_object* v_a_705_; lean_object* v___x_707_; uint8_t v_isShared_708_; uint8_t v_isSharedCheck_712_; 
lean_dec_ref(v___y_677_);
v_a_705_ = lean_ctor_get(v___x_682_, 0);
v_isSharedCheck_712_ = !lean_is_exclusive(v___x_682_);
if (v_isSharedCheck_712_ == 0)
{
v___x_707_ = v___x_682_;
v_isShared_708_ = v_isSharedCheck_712_;
goto v_resetjp_706_;
}
else
{
lean_inc(v_a_705_);
lean_dec(v___x_682_);
v___x_707_ = lean_box(0);
v_isShared_708_ = v_isSharedCheck_712_;
goto v_resetjp_706_;
}
v_resetjp_706_:
{
lean_object* v___x_710_; 
if (v_isShared_708_ == 0)
{
v___x_710_ = v___x_707_;
goto v_reusejp_709_;
}
else
{
lean_object* v_reuseFailAlloc_711_; 
v_reuseFailAlloc_711_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_711_, 0, v_a_705_);
v___x_710_ = v_reuseFailAlloc_711_;
goto v_reusejp_709_;
}
v_reusejp_709_:
{
return v___x_710_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_checkFact___boxed(lean_object* v_prop_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_){
_start:
{
lean_object* v_res_778_; 
v_res_778_ = l_Lean_Meta_Grind_Relevance_checkFact(v_prop_766_, v_a_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_);
lean_dec(v_a_776_);
lean_dec_ref(v_a_775_);
lean_dec(v_a_774_);
lean_dec_ref(v_a_773_);
lean_dec(v_a_772_);
lean_dec_ref(v_a_771_);
lean_dec(v_a_770_);
lean_dec_ref(v_a_769_);
lean_dec(v_a_768_);
lean_dec(v_a_767_);
return v_res_778_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1(lean_object* v_00_u03b2_779_, lean_object* v_x_780_, lean_object* v_x_781_){
_start:
{
uint8_t v___x_782_; 
v___x_782_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(v_x_780_, v_x_781_);
return v___x_782_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___boxed(lean_object* v_00_u03b2_783_, lean_object* v_x_784_, lean_object* v_x_785_){
_start:
{
uint8_t v_res_786_; lean_object* v_r_787_; 
v_res_786_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1(v_00_u03b2_783_, v_x_784_, v_x_785_);
lean_dec_ref(v_x_785_);
lean_dec_ref(v_x_784_);
v_r_787_ = lean_box(v_res_786_);
return v_r_787_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1(lean_object* v_00_u03b2_788_, lean_object* v_x_789_, size_t v_x_790_, lean_object* v_x_791_){
_start:
{
uint8_t v___x_792_; 
v___x_792_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___redArg(v_x_789_, v_x_790_, v_x_791_);
return v___x_792_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1___boxed(lean_object* v_00_u03b2_793_, lean_object* v_x_794_, lean_object* v_x_795_, lean_object* v_x_796_){
_start:
{
size_t v_x_10388__boxed_797_; uint8_t v_res_798_; lean_object* v_r_799_; 
v_x_10388__boxed_797_ = lean_unbox_usize(v_x_795_);
lean_dec(v_x_795_);
v_res_798_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1(v_00_u03b2_793_, v_x_794_, v_x_10388__boxed_797_, v_x_796_);
lean_dec_ref(v_x_796_);
lean_dec_ref(v_x_794_);
v_r_799_ = lean_box(v_res_798_);
return v_r_799_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_800_, lean_object* v_keys_801_, lean_object* v_vals_802_, lean_object* v_heq_803_, lean_object* v_k_804_, uint8_t v_miss_805_, size_t v_i_806_){
_start:
{
uint8_t v___x_807_; 
v___x_807_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___redArg(v_keys_801_, v_k_804_, v_miss_805_, v_i_806_);
return v___x_807_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_808_, lean_object* v_keys_809_, lean_object* v_vals_810_, lean_object* v_heq_811_, lean_object* v_k_812_, lean_object* v_miss_813_, lean_object* v_i_814_){
_start:
{
uint8_t v_miss_boxed_815_; size_t v_i_boxed_816_; uint8_t v_res_817_; lean_object* v_r_818_; 
v_miss_boxed_815_ = lean_unbox(v_miss_813_);
v_i_boxed_816_ = lean_unbox_usize(v_i_814_);
lean_dec(v_i_814_);
v_res_817_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1_spec__1_spec__2(v_00_u03b2_808_, v_keys_809_, v_vals_810_, v_heq_811_, v_k_812_, v_miss_boxed_815_, v_i_boxed_816_);
lean_dec_ref(v_k_812_);
lean_dec_ref(v_vals_810_);
lean_dec_ref(v_keys_809_);
v_r_818_ = lean_box(v_res_817_);
return v_r_818_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1_spec__10___redArg(lean_object* v_x_819_, lean_object* v_x_820_, lean_object* v_x_821_, lean_object* v_x_822_){
_start:
{
lean_object* v_ks_823_; lean_object* v_vs_824_; lean_object* v___x_826_; uint8_t v_isShared_827_; uint8_t v_isSharedCheck_848_; 
v_ks_823_ = lean_ctor_get(v_x_819_, 0);
v_vs_824_ = lean_ctor_get(v_x_819_, 1);
v_isSharedCheck_848_ = !lean_is_exclusive(v_x_819_);
if (v_isSharedCheck_848_ == 0)
{
v___x_826_ = v_x_819_;
v_isShared_827_ = v_isSharedCheck_848_;
goto v_resetjp_825_;
}
else
{
lean_inc(v_vs_824_);
lean_inc(v_ks_823_);
lean_dec(v_x_819_);
v___x_826_ = lean_box(0);
v_isShared_827_ = v_isSharedCheck_848_;
goto v_resetjp_825_;
}
v_resetjp_825_:
{
lean_object* v___x_828_; uint8_t v___x_829_; 
v___x_828_ = lean_array_get_size(v_ks_823_);
v___x_829_ = lean_nat_dec_lt(v_x_820_, v___x_828_);
if (v___x_829_ == 0)
{
lean_object* v___x_830_; lean_object* v___x_831_; lean_object* v___x_833_; 
lean_dec(v_x_820_);
v___x_830_ = lean_array_push(v_ks_823_, v_x_821_);
v___x_831_ = lean_array_push(v_vs_824_, v_x_822_);
if (v_isShared_827_ == 0)
{
lean_ctor_set(v___x_826_, 1, v___x_831_);
lean_ctor_set(v___x_826_, 0, v___x_830_);
v___x_833_ = v___x_826_;
goto v_reusejp_832_;
}
else
{
lean_object* v_reuseFailAlloc_834_; 
v_reuseFailAlloc_834_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_834_, 0, v___x_830_);
lean_ctor_set(v_reuseFailAlloc_834_, 1, v___x_831_);
v___x_833_ = v_reuseFailAlloc_834_;
goto v_reusejp_832_;
}
v_reusejp_832_:
{
return v___x_833_;
}
}
else
{
lean_object* v_k_x27_835_; uint8_t v___x_836_; 
v_k_x27_835_ = lean_array_fget_borrowed(v_ks_823_, v_x_820_);
v___x_836_ = lean_expr_eqv(v_x_821_, v_k_x27_835_);
if (v___x_836_ == 0)
{
lean_object* v___x_838_; 
if (v_isShared_827_ == 0)
{
v___x_838_ = v___x_826_;
goto v_reusejp_837_;
}
else
{
lean_object* v_reuseFailAlloc_842_; 
v_reuseFailAlloc_842_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_842_, 0, v_ks_823_);
lean_ctor_set(v_reuseFailAlloc_842_, 1, v_vs_824_);
v___x_838_ = v_reuseFailAlloc_842_;
goto v_reusejp_837_;
}
v_reusejp_837_:
{
lean_object* v___x_839_; lean_object* v___x_840_; 
v___x_839_ = lean_unsigned_to_nat(1u);
v___x_840_ = lean_nat_add(v_x_820_, v___x_839_);
lean_dec(v_x_820_);
v_x_819_ = v___x_838_;
v_x_820_ = v___x_840_;
goto _start;
}
}
else
{
lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_846_; 
v___x_843_ = lean_array_fset(v_ks_823_, v_x_820_, v_x_821_);
v___x_844_ = lean_array_fset(v_vs_824_, v_x_820_, v_x_822_);
lean_dec(v_x_820_);
if (v_isShared_827_ == 0)
{
lean_ctor_set(v___x_826_, 1, v___x_844_);
lean_ctor_set(v___x_826_, 0, v___x_843_);
v___x_846_ = v___x_826_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v___x_843_);
lean_ctor_set(v_reuseFailAlloc_847_, 1, v___x_844_);
v___x_846_ = v_reuseFailAlloc_847_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
return v___x_846_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1___redArg(lean_object* v_n_849_, lean_object* v_k_850_, lean_object* v_v_851_){
_start:
{
lean_object* v___x_852_; lean_object* v___x_853_; 
v___x_852_ = lean_unsigned_to_nat(0u);
v___x_853_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1_spec__10___redArg(v_n_849_, v___x_852_, v_k_850_, v_v_851_);
return v___x_853_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_854_; 
v___x_854_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_854_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(lean_object* v_x_855_, size_t v_x_856_, size_t v_x_857_, lean_object* v_x_858_, lean_object* v_x_859_){
_start:
{
if (lean_ptr_tag(v_x_855_) == 0)
{
lean_object* v_es_860_; size_t v___x_861_; size_t v___x_862_; lean_object* v_j_863_; lean_object* v___x_864_; uint8_t v___x_865_; 
v_es_860_ = lean_ctor_get(v_x_855_, 0);
v___x_861_ = ((size_t)31ULL);
v___x_862_ = lean_usize_land(v_x_856_, v___x_861_);
v_j_863_ = lean_usize_to_nat(v___x_862_);
v___x_864_ = lean_array_get_size(v_es_860_);
v___x_865_ = lean_nat_dec_lt(v_j_863_, v___x_864_);
if (v___x_865_ == 0)
{
lean_dec(v_j_863_);
lean_dec(v_x_859_);
lean_dec_ref(v_x_858_);
return v_x_855_;
}
else
{
lean_object* v___x_867_; uint8_t v_isShared_868_; uint8_t v_isSharedCheck_905_; 
lean_inc_ref(v_es_860_);
v_isSharedCheck_905_ = !lean_is_exclusive(v_x_855_);
if (v_isSharedCheck_905_ == 0)
{
lean_object* v_unused_906_; 
v_unused_906_ = lean_ctor_get(v_x_855_, 0);
lean_dec(v_unused_906_);
v___x_867_ = v_x_855_;
v_isShared_868_ = v_isSharedCheck_905_;
goto v_resetjp_866_;
}
else
{
lean_dec(v_x_855_);
v___x_867_ = lean_box(0);
v_isShared_868_ = v_isSharedCheck_905_;
goto v_resetjp_866_;
}
v_resetjp_866_:
{
lean_object* v_xs_869_; lean_object* v_v_870_; lean_object* v___x_871_; lean_object* v_xs_x27_872_; lean_object* v___y_874_; 
v_xs_869_ = lean_ensure_exclusive_array(v_es_860_);
v_v_870_ = lean_array_fget_borrowed(v_xs_869_, v_j_863_);
v___x_871_ = lean_box(0);
v_xs_x27_872_ = lean_array_fset_exclusive_no_dec(v_xs_869_, v_j_863_, v___x_871_);
switch(lean_obj_tag(v_v_870_))
{
case 0:
{
lean_object* v_key_879_; lean_object* v_val_880_; lean_object* v___x_882_; uint8_t v_isShared_883_; uint8_t v_isSharedCheck_890_; 
v_key_879_ = lean_ctor_get(v_v_870_, 0);
v_val_880_ = lean_ctor_get(v_v_870_, 1);
v_isSharedCheck_890_ = !lean_is_exclusive(v_v_870_);
if (v_isSharedCheck_890_ == 0)
{
v___x_882_ = v_v_870_;
v_isShared_883_ = v_isSharedCheck_890_;
goto v_resetjp_881_;
}
else
{
lean_inc(v_val_880_);
lean_inc(v_key_879_);
lean_dec(v_v_870_);
v___x_882_ = lean_box(0);
v_isShared_883_ = v_isSharedCheck_890_;
goto v_resetjp_881_;
}
v_resetjp_881_:
{
uint8_t v___x_884_; 
v___x_884_ = lean_expr_eqv(v_x_858_, v_key_879_);
if (v___x_884_ == 0)
{
lean_object* v___x_885_; lean_object* v___x_886_; 
lean_del_object(v___x_882_);
v___x_885_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_879_, v_val_880_, v_x_858_, v_x_859_);
v___x_886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_886_, 0, v___x_885_);
v___y_874_ = v___x_886_;
goto v___jp_873_;
}
else
{
lean_object* v___x_888_; 
lean_dec(v_val_880_);
lean_dec(v_key_879_);
if (v_isShared_883_ == 0)
{
lean_ctor_set(v___x_882_, 1, v_x_859_);
lean_ctor_set(v___x_882_, 0, v_x_858_);
v___x_888_ = v___x_882_;
goto v_reusejp_887_;
}
else
{
lean_object* v_reuseFailAlloc_889_; 
v_reuseFailAlloc_889_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_889_, 0, v_x_858_);
lean_ctor_set(v_reuseFailAlloc_889_, 1, v_x_859_);
v___x_888_ = v_reuseFailAlloc_889_;
goto v_reusejp_887_;
}
v_reusejp_887_:
{
v___y_874_ = v___x_888_;
goto v___jp_873_;
}
}
}
}
case 1:
{
lean_object* v_node_891_; lean_object* v___x_893_; uint8_t v_isShared_894_; uint8_t v_isSharedCheck_903_; 
v_node_891_ = lean_ctor_get(v_v_870_, 0);
v_isSharedCheck_903_ = !lean_is_exclusive(v_v_870_);
if (v_isSharedCheck_903_ == 0)
{
v___x_893_ = v_v_870_;
v_isShared_894_ = v_isSharedCheck_903_;
goto v_resetjp_892_;
}
else
{
lean_inc(v_node_891_);
lean_dec(v_v_870_);
v___x_893_ = lean_box(0);
v_isShared_894_ = v_isSharedCheck_903_;
goto v_resetjp_892_;
}
v_resetjp_892_:
{
size_t v___x_895_; size_t v___x_896_; size_t v___x_897_; size_t v___x_898_; lean_object* v___x_899_; lean_object* v___x_901_; 
v___x_895_ = ((size_t)5ULL);
v___x_896_ = lean_usize_shift_right(v_x_856_, v___x_895_);
v___x_897_ = ((size_t)1ULL);
v___x_898_ = lean_usize_add(v_x_857_, v___x_897_);
v___x_899_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(v_node_891_, v___x_896_, v___x_898_, v_x_858_, v_x_859_);
if (v_isShared_894_ == 0)
{
lean_ctor_set(v___x_893_, 0, v___x_899_);
v___x_901_ = v___x_893_;
goto v_reusejp_900_;
}
else
{
lean_object* v_reuseFailAlloc_902_; 
v_reuseFailAlloc_902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_902_, 0, v___x_899_);
v___x_901_ = v_reuseFailAlloc_902_;
goto v_reusejp_900_;
}
v_reusejp_900_:
{
v___y_874_ = v___x_901_;
goto v___jp_873_;
}
}
}
case 2:
{
lean_object* v___x_904_; 
v___x_904_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_904_, 0, v_x_858_);
lean_ctor_set(v___x_904_, 1, v_x_859_);
v___y_874_ = v___x_904_;
goto v___jp_873_;
}
default: LEAN_UNREACHABLE();
}
v___jp_873_:
{
lean_object* v___x_875_; lean_object* v___x_877_; 
v___x_875_ = lean_array_fset(v_xs_x27_872_, v_j_863_, v___y_874_);
lean_dec(v_j_863_);
if (v_isShared_868_ == 0)
{
lean_ctor_set(v___x_867_, 0, v___x_875_);
v___x_877_ = v___x_867_;
goto v_reusejp_876_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v___x_875_);
v___x_877_ = v_reuseFailAlloc_878_;
goto v_reusejp_876_;
}
v_reusejp_876_:
{
return v___x_877_;
}
}
}
}
}
else
{
lean_object* v_ks_907_; lean_object* v_vs_908_; lean_object* v___x_910_; uint8_t v_isShared_911_; uint8_t v_isSharedCheck_926_; 
v_ks_907_ = lean_ctor_get(v_x_855_, 0);
v_vs_908_ = lean_ctor_get(v_x_855_, 1);
v_isSharedCheck_926_ = !lean_is_exclusive(v_x_855_);
if (v_isSharedCheck_926_ == 0)
{
v___x_910_ = v_x_855_;
v_isShared_911_ = v_isSharedCheck_926_;
goto v_resetjp_909_;
}
else
{
lean_inc(v_vs_908_);
lean_inc(v_ks_907_);
lean_dec(v_x_855_);
v___x_910_ = lean_box(0);
v_isShared_911_ = v_isSharedCheck_926_;
goto v_resetjp_909_;
}
v_resetjp_909_:
{
lean_object* v___x_913_; 
if (v_isShared_911_ == 0)
{
v___x_913_ = v___x_910_;
goto v_reusejp_912_;
}
else
{
lean_object* v_reuseFailAlloc_925_; 
v_reuseFailAlloc_925_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_925_, 0, v_ks_907_);
lean_ctor_set(v_reuseFailAlloc_925_, 1, v_vs_908_);
v___x_913_ = v_reuseFailAlloc_925_;
goto v_reusejp_912_;
}
v_reusejp_912_:
{
lean_object* v_newNode_914_; size_t v___x_915_; uint8_t v___x_916_; 
v_newNode_914_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1___redArg(v___x_913_, v_x_858_, v_x_859_);
v___x_915_ = ((size_t)7ULL);
v___x_916_ = lean_usize_dec_le(v___x_915_, v_x_857_);
if (v___x_916_ == 0)
{
lean_object* v___x_917_; lean_object* v___x_918_; uint8_t v___x_919_; 
v___x_917_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_914_);
v___x_918_ = lean_unsigned_to_nat(4u);
v___x_919_ = lean_nat_dec_lt(v___x_917_, v___x_918_);
lean_dec(v___x_917_);
if (v___x_919_ == 0)
{
lean_object* v_ks_920_; lean_object* v_vs_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; 
v_ks_920_ = lean_ctor_get(v_newNode_914_, 0);
lean_inc_ref(v_ks_920_);
v_vs_921_ = lean_ctor_get(v_newNode_914_, 1);
lean_inc_ref(v_vs_921_);
lean_dec_ref(v_newNode_914_);
v___x_922_ = lean_unsigned_to_nat(0u);
v___x_923_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___closed__0);
v___x_924_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg(v_x_857_, v_ks_920_, v_vs_921_, v___x_922_, v___x_923_);
lean_dec_ref(v_vs_921_);
lean_dec_ref(v_ks_920_);
return v___x_924_;
}
else
{
return v_newNode_914_;
}
}
else
{
return v_newNode_914_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg(size_t v_depth_927_, lean_object* v_keys_928_, lean_object* v_vals_929_, lean_object* v_i_930_, lean_object* v_entries_931_){
_start:
{
lean_object* v___x_932_; uint8_t v___x_933_; 
v___x_932_ = lean_array_get_size(v_keys_928_);
v___x_933_ = lean_nat_dec_lt(v_i_930_, v___x_932_);
if (v___x_933_ == 0)
{
lean_dec(v_i_930_);
return v_entries_931_;
}
else
{
lean_object* v_k_934_; lean_object* v_v_935_; uint64_t v___x_936_; size_t v_h_937_; size_t v___x_938_; lean_object* v___x_939_; size_t v___x_940_; size_t v___x_941_; size_t v___x_942_; size_t v_h_943_; lean_object* v___x_944_; lean_object* v___x_945_; 
v_k_934_ = lean_array_fget_borrowed(v_keys_928_, v_i_930_);
v_v_935_ = lean_array_fget_borrowed(v_vals_929_, v_i_930_);
v___x_936_ = l_Lean_Expr_hash(v_k_934_);
v_h_937_ = lean_uint64_to_usize(v___x_936_);
v___x_938_ = ((size_t)5ULL);
v___x_939_ = lean_unsigned_to_nat(1u);
v___x_940_ = ((size_t)1ULL);
v___x_941_ = lean_usize_sub(v_depth_927_, v___x_940_);
v___x_942_ = lean_usize_mul(v___x_938_, v___x_941_);
v_h_943_ = lean_usize_shift_right(v_h_937_, v___x_942_);
v___x_944_ = lean_nat_add(v_i_930_, v___x_939_);
lean_dec(v_i_930_);
lean_inc(v_v_935_);
lean_inc(v_k_934_);
v___x_945_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(v_entries_931_, v_h_943_, v_depth_927_, v_k_934_, v_v_935_);
v_i_930_ = v___x_944_;
v_entries_931_ = v___x_945_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_947_, lean_object* v_keys_948_, lean_object* v_vals_949_, lean_object* v_i_950_, lean_object* v_entries_951_){
_start:
{
size_t v_depth_boxed_952_; lean_object* v_res_953_; 
v_depth_boxed_952_ = lean_unbox_usize(v_depth_947_);
lean_dec(v_depth_947_);
v_res_953_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg(v_depth_boxed_952_, v_keys_948_, v_vals_949_, v_i_950_, v_entries_951_);
lean_dec_ref(v_vals_949_);
lean_dec_ref(v_keys_948_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg___boxed(lean_object* v_x_954_, lean_object* v_x_955_, lean_object* v_x_956_, lean_object* v_x_957_, lean_object* v_x_958_){
_start:
{
size_t v_x_29388__boxed_959_; size_t v_x_29389__boxed_960_; lean_object* v_res_961_; 
v_x_29388__boxed_959_ = lean_unbox_usize(v_x_955_);
lean_dec(v_x_955_);
v_x_29389__boxed_960_ = lean_unbox_usize(v_x_956_);
lean_dec(v_x_956_);
v_res_961_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(v_x_954_, v_x_29388__boxed_959_, v_x_29389__boxed_960_, v_x_957_, v_x_958_);
return v_res_961_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0___redArg(lean_object* v_x_962_, lean_object* v_x_963_, lean_object* v_x_964_){
_start:
{
uint64_t v___x_965_; size_t v___x_966_; size_t v___x_967_; lean_object* v___x_968_; 
v___x_965_ = l_Lean_Expr_hash(v_x_963_);
v___x_966_ = lean_uint64_to_usize(v___x_965_);
v___x_967_ = ((size_t)1ULL);
v___x_968_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(v_x_962_, v___x_966_, v___x_967_, v_x_963_, v_x_964_);
return v___x_968_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__6(lean_object* v_as_969_, size_t v_i_970_, size_t v_stop_971_, lean_object* v_b_972_){
_start:
{
uint8_t v___x_973_; 
v___x_973_ = lean_usize_dec_eq(v_i_970_, v_stop_971_);
if (v___x_973_ == 0)
{
lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; size_t v___x_977_; size_t v___x_978_; 
v___x_974_ = lean_array_uget_borrowed(v_as_969_, v_i_970_);
v___x_975_ = lean_box(0);
lean_inc(v___x_974_);
v___x_976_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0___redArg(v_b_972_, v___x_974_, v___x_975_);
v___x_977_ = ((size_t)1ULL);
v___x_978_ = lean_usize_add(v_i_970_, v___x_977_);
v_i_970_ = v___x_978_;
v_b_972_ = v___x_976_;
goto _start;
}
else
{
return v_b_972_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__6___boxed(lean_object* v_as_980_, lean_object* v_i_981_, lean_object* v_stop_982_, lean_object* v_b_983_){
_start:
{
size_t v_i_boxed_984_; size_t v_stop_boxed_985_; lean_object* v_res_986_; 
v_i_boxed_984_ = lean_unbox_usize(v_i_981_);
lean_dec(v_i_981_);
v_stop_boxed_985_ = lean_unbox_usize(v_stop_982_);
lean_dec(v_stop_982_);
v_res_986_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__6(v_as_980_, v_i_boxed_984_, v_stop_boxed_985_, v_b_983_);
lean_dec_ref(v_as_980_);
return v_res_986_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1_spec__2(lean_object* v_a_987_, lean_object* v_as_988_, size_t v_i_989_, size_t v_stop_990_){
_start:
{
uint8_t v___x_991_; 
v___x_991_ = lean_usize_dec_eq(v_i_989_, v_stop_990_);
if (v___x_991_ == 0)
{
lean_object* v___x_992_; uint8_t v___x_993_; 
v___x_992_ = lean_array_uget_borrowed(v_as_988_, v_i_989_);
v___x_993_ = lean_expr_eqv(v_a_987_, v___x_992_);
if (v___x_993_ == 0)
{
size_t v___x_994_; size_t v___x_995_; 
v___x_994_ = ((size_t)1ULL);
v___x_995_ = lean_usize_add(v_i_989_, v___x_994_);
v_i_989_ = v___x_995_;
goto _start;
}
else
{
return v___x_993_;
}
}
else
{
uint8_t v___x_997_; 
v___x_997_ = 0;
return v___x_997_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1_spec__2___boxed(lean_object* v_a_998_, lean_object* v_as_999_, lean_object* v_i_1000_, lean_object* v_stop_1001_){
_start:
{
size_t v_i_boxed_1002_; size_t v_stop_boxed_1003_; uint8_t v_res_1004_; lean_object* v_r_1005_; 
v_i_boxed_1002_ = lean_unbox_usize(v_i_1000_);
lean_dec(v_i_1000_);
v_stop_boxed_1003_ = lean_unbox_usize(v_stop_1001_);
lean_dec(v_stop_1001_);
v_res_1004_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1_spec__2(v_a_998_, v_as_999_, v_i_boxed_1002_, v_stop_boxed_1003_);
lean_dec_ref(v_as_999_);
lean_dec_ref(v_a_998_);
v_r_1005_ = lean_box(v_res_1004_);
return v_r_1005_;
}
}
LEAN_EXPORT uint8_t l_Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1(lean_object* v_as_1006_, lean_object* v_a_1007_){
_start:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; uint8_t v___x_1010_; 
v___x_1008_ = lean_unsigned_to_nat(0u);
v___x_1009_ = lean_array_get_size(v_as_1006_);
v___x_1010_ = lean_nat_dec_lt(v___x_1008_, v___x_1009_);
if (v___x_1010_ == 0)
{
return v___x_1010_;
}
else
{
size_t v___x_1011_; size_t v___x_1012_; uint8_t v___x_1013_; 
v___x_1011_ = ((size_t)0ULL);
v___x_1012_ = lean_usize_of_nat(v___x_1009_);
v___x_1013_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1_spec__2(v_a_1007_, v_as_1006_, v___x_1011_, v___x_1012_);
return v___x_1013_;
}
}
}
LEAN_EXPORT lean_object* l_Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1___boxed(lean_object* v_as_1014_, lean_object* v_a_1015_){
_start:
{
uint8_t v_res_1016_; lean_object* v_r_1017_; 
v_res_1016_ = l_Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1(v_as_1014_, v_a_1015_);
lean_dec_ref(v_a_1015_);
lean_dec_ref(v_as_1014_);
v_r_1017_ = lean_box(v_res_1016_);
return v_r_1017_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__2(lean_object* v___y_1018_, lean_object* v_as_1019_, size_t v_i_1020_, size_t v_stop_1021_){
_start:
{
uint8_t v___x_1022_; 
v___x_1022_ = lean_usize_dec_eq(v_i_1020_, v_stop_1021_);
if (v___x_1022_ == 0)
{
lean_object* v___x_1023_; uint8_t v___x_1024_; 
v___x_1023_ = lean_array_uget_borrowed(v_as_1019_, v_i_1020_);
v___x_1024_ = l_Array_contains___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__1(v___y_1018_, v___x_1023_);
if (v___x_1024_ == 0)
{
size_t v___x_1025_; size_t v___x_1026_; 
v___x_1025_ = ((size_t)1ULL);
v___x_1026_ = lean_usize_add(v_i_1020_, v___x_1025_);
v_i_1020_ = v___x_1026_;
goto _start;
}
else
{
return v___x_1024_;
}
}
else
{
uint8_t v___x_1028_; 
v___x_1028_ = 0;
return v___x_1028_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__2___boxed(lean_object* v___y_1029_, lean_object* v_as_1030_, lean_object* v_i_1031_, lean_object* v_stop_1032_){
_start:
{
size_t v_i_boxed_1033_; size_t v_stop_boxed_1034_; uint8_t v_res_1035_; lean_object* v_r_1036_; 
v_i_boxed_1033_ = lean_unbox_usize(v_i_1031_);
lean_dec(v_i_1031_);
v_stop_boxed_1034_ = lean_unbox_usize(v_stop_1032_);
lean_dec(v_stop_1032_);
v_res_1035_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__2(v___y_1029_, v_as_1030_, v_i_boxed_1033_, v_stop_boxed_1034_);
lean_dec_ref(v_as_1030_);
lean_dec_ref(v___y_1029_);
v_r_1036_ = lean_box(v_res_1035_);
return v_r_1036_;
}
}
LEAN_EXPORT lean_object* l_List_partition_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__3(lean_object* v___y_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_){
_start:
{
if (!lean_is_scalar(v_a_1038_))
{
lean_object* v_head_1051_; lean_object* v_tail_1052_; lean_object* v___x_1054_; uint8_t v_isShared_1055_; uint8_t v_isSharedCheck_1080_; 
v_head_1051_ = lean_ctor_get(v_a_1038_, 0);
v_tail_1052_ = lean_ctor_get(v_a_1038_, 1);
v_isSharedCheck_1080_ = !lean_is_exclusive(v_a_1038_);
if (v_isSharedCheck_1080_ == 0)
{
v___x_1054_ = v_a_1038_;
v_isShared_1055_ = v_isSharedCheck_1080_;
goto v_resetjp_1053_;
}
else
{
lean_inc(v_tail_1052_);
lean_inc(v_head_1051_);
lean_dec(v_a_1038_);
v___x_1054_ = lean_box(0);
v_isShared_1055_ = v_isSharedCheck_1080_;
goto v_resetjp_1053_;
}
v_resetjp_1053_:
{
lean_object* v_fst_1056_; lean_object* v_snd_1057_; lean_object* v___x_1059_; uint8_t v_isShared_1060_; uint8_t v_isSharedCheck_1079_; 
v_fst_1056_ = lean_ctor_get(v_a_1039_, 0);
v_snd_1057_ = lean_ctor_get(v_a_1039_, 1);
v_isSharedCheck_1079_ = !lean_is_exclusive(v_a_1039_);
if (v_isSharedCheck_1079_ == 0)
{
v___x_1059_ = v_a_1039_;
v_isShared_1060_ = v_isSharedCheck_1079_;
goto v_resetjp_1058_;
}
else
{
lean_inc(v_snd_1057_);
lean_inc(v_fst_1056_);
lean_dec(v_a_1039_);
v___x_1059_ = lean_box(0);
v_isShared_1060_ = v_isSharedCheck_1079_;
goto v_resetjp_1058_;
}
v_resetjp_1058_:
{
lean_object* v_keys_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; uint8_t v___x_1072_; 
v_keys_1069_ = lean_ctor_get(v_head_1051_, 4);
v___x_1070_ = lean_unsigned_to_nat(0u);
v___x_1071_ = lean_array_get_size(v_keys_1069_);
v___x_1072_ = lean_nat_dec_lt(v___x_1070_, v___x_1071_);
if (v___x_1072_ == 0)
{
goto v___jp_1061_;
}
else
{
if (v___x_1072_ == 0)
{
goto v___jp_1061_;
}
else
{
size_t v___x_1073_; size_t v___x_1074_; uint8_t v___x_1075_; 
v___x_1073_ = ((size_t)0ULL);
v___x_1074_ = lean_usize_of_nat(v___x_1071_);
v___x_1075_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__2(v___y_1037_, v_keys_1069_, v___x_1073_, v___x_1074_);
if (v___x_1075_ == 0)
{
goto v___jp_1061_;
}
else
{
lean_object* v___x_1076_; lean_object* v___x_1077_; 
lean_del_object(v___x_1059_);
lean_del_object(v___x_1054_);
v___x_1076_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1076_, 0, v_head_1051_);
lean_ctor_set(v___x_1076_, 1, v_fst_1056_);
v___x_1077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1077_, 0, v___x_1076_);
lean_ctor_set(v___x_1077_, 1, v_snd_1057_);
v_a_1038_ = v_tail_1052_;
v_a_1039_ = v___x_1077_;
goto _start;
}
}
}
v___jp_1061_:
{
lean_object* v___x_1063_; 
if (v_isShared_1055_ == 0)
{
lean_ctor_set(v___x_1054_, 1, v_snd_1057_);
v___x_1063_ = v___x_1054_;
goto v_reusejp_1062_;
}
else
{
lean_object* v_reuseFailAlloc_1068_; 
v_reuseFailAlloc_1068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1068_, 0, v_head_1051_);
lean_ctor_set(v_reuseFailAlloc_1068_, 1, v_snd_1057_);
v___x_1063_ = v_reuseFailAlloc_1068_;
goto v_reusejp_1062_;
}
v_reusejp_1062_:
{
lean_object* v___x_1065_; 
if (v_isShared_1060_ == 0)
{
lean_ctor_set(v___x_1059_, 1, v___x_1063_);
v___x_1065_ = v___x_1059_;
goto v_reusejp_1064_;
}
else
{
lean_object* v_reuseFailAlloc_1067_; 
v_reuseFailAlloc_1067_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1067_, 0, v_fst_1056_);
lean_ctor_set(v_reuseFailAlloc_1067_, 1, v___x_1063_);
v___x_1065_ = v_reuseFailAlloc_1067_;
goto v_reusejp_1064_;
}
v_reusejp_1064_:
{
v_a_1038_ = v_tail_1052_;
v_a_1039_ = v___x_1065_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v_fst_1040_; lean_object* v_snd_1041_; lean_object* v___x_1043_; uint8_t v_isShared_1044_; uint8_t v_isSharedCheck_1050_; 
v_fst_1040_ = lean_ctor_get(v_a_1039_, 0);
v_snd_1041_ = lean_ctor_get(v_a_1039_, 1);
v_isSharedCheck_1050_ = !lean_is_exclusive(v_a_1039_);
if (v_isSharedCheck_1050_ == 0)
{
v___x_1043_ = v_a_1039_;
v_isShared_1044_ = v_isSharedCheck_1050_;
goto v_resetjp_1042_;
}
else
{
lean_inc(v_snd_1041_);
lean_inc(v_fst_1040_);
lean_dec(v_a_1039_);
v___x_1043_ = lean_box(0);
v_isShared_1044_ = v_isSharedCheck_1050_;
goto v_resetjp_1042_;
}
v_resetjp_1042_:
{
lean_object* v___x_1045_; lean_object* v___x_1046_; lean_object* v___x_1048_; 
v___x_1045_ = l_List_reverse___redArg(v_fst_1040_);
v___x_1046_ = l_List_reverse___redArg(v_snd_1041_);
if (v_isShared_1044_ == 0)
{
lean_ctor_set(v___x_1043_, 1, v___x_1046_);
lean_ctor_set(v___x_1043_, 0, v___x_1045_);
v___x_1048_ = v___x_1043_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1049_; 
v_reuseFailAlloc_1049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1049_, 0, v___x_1045_);
lean_ctor_set(v_reuseFailAlloc_1049_, 1, v___x_1046_);
v___x_1048_ = v_reuseFailAlloc_1049_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
return v___x_1048_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_partition_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__3___boxed(lean_object* v___y_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_){
_start:
{
lean_object* v_res_1084_; 
v_res_1084_ = l_List_partition_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__3(v___y_1081_, v_a_1082_, v_a_1083_);
lean_dec_ref(v___y_1081_);
return v_res_1084_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6(lean_object* v_msgData_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_){
_start:
{
lean_object* v___x_1091_; lean_object* v_env_1092_; uint8_t v___x_1093_; lean_object* v_env_1094_; lean_object* v___x_1095_; lean_object* v_toCold_1096_; lean_object* v_mctx_1097_; lean_object* v_lctx_1098_; lean_object* v_options_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; 
v___x_1091_ = lean_st_ref_get(v___y_1089_);
v_env_1092_ = lean_ctor_get(v___x_1091_, 0);
lean_inc_ref(v_env_1092_);
lean_dec(v___x_1091_);
v___x_1093_ = 0;
v_env_1094_ = l_Lean_Environment_setRecordingDeps(v_env_1092_, v___x_1093_);
v___x_1095_ = lean_st_ref_get(v___y_1087_);
v_toCold_1096_ = lean_ctor_get(v___y_1088_, 0);
v_mctx_1097_ = lean_ctor_get(v___x_1095_, 0);
lean_inc_ref(v_mctx_1097_);
lean_dec(v___x_1095_);
v_lctx_1098_ = lean_ctor_get(v___y_1086_, 2);
v_options_1099_ = lean_ctor_get(v_toCold_1096_, 2);
lean_inc_ref(v_options_1099_);
lean_inc_ref(v_lctx_1098_);
v___x_1100_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1100_, 0, v_env_1094_);
lean_ctor_set(v___x_1100_, 1, v_mctx_1097_);
lean_ctor_set(v___x_1100_, 2, v_lctx_1098_);
lean_ctor_set(v___x_1100_, 3, v_options_1099_);
v___x_1101_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1101_, 0, v___x_1100_);
lean_ctor_set(v___x_1101_, 1, v_msgData_1085_);
v___x_1102_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1102_, 0, v___x_1101_);
return v___x_1102_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6___boxed(lean_object* v_msgData_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_, lean_object* v___y_1108_){
_start:
{
lean_object* v_res_1109_; 
v_res_1109_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6(v_msgData_1103_, v___y_1104_, v___y_1105_, v___y_1106_, v___y_1107_);
lean_dec(v___y_1107_);
lean_dec_ref(v___y_1106_);
lean_dec(v___y_1105_);
lean_dec_ref(v___y_1104_);
return v_res_1109_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(lean_object* v_cls_1113_, lean_object* v_msg_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_){
_start:
{
lean_object* v_ref_1120_; lean_object* v___x_1121_; lean_object* v_a_1122_; lean_object* v___x_1124_; uint8_t v_isShared_1125_; uint8_t v_isSharedCheck_1167_; 
v_ref_1120_ = lean_ctor_get(v___y_1117_, 2);
v___x_1121_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4_spec__6(v_msg_1114_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_);
v_a_1122_ = lean_ctor_get(v___x_1121_, 0);
v_isSharedCheck_1167_ = !lean_is_exclusive(v___x_1121_);
if (v_isSharedCheck_1167_ == 0)
{
v___x_1124_ = v___x_1121_;
v_isShared_1125_ = v_isSharedCheck_1167_;
goto v_resetjp_1123_;
}
else
{
lean_inc(v_a_1122_);
lean_dec(v___x_1121_);
v___x_1124_ = lean_box(0);
v_isShared_1125_ = v_isSharedCheck_1167_;
goto v_resetjp_1123_;
}
v_resetjp_1123_:
{
lean_object* v___x_1126_; lean_object* v_traceState_1127_; lean_object* v_env_1128_; lean_object* v_nextMacroScope_1129_; lean_object* v_ngen_1130_; lean_object* v_auxDeclNGen_1131_; lean_object* v_cache_1132_; lean_object* v_recordedDeps_1133_; lean_object* v_messages_1134_; lean_object* v_infoState_1135_; lean_object* v_snapshotTasks_1136_; lean_object* v___x_1138_; uint8_t v_isShared_1139_; uint8_t v_isSharedCheck_1166_; 
v___x_1126_ = lean_st_ref_take(v___y_1118_);
v_traceState_1127_ = lean_ctor_get(v___x_1126_, 4);
v_env_1128_ = lean_ctor_get(v___x_1126_, 0);
v_nextMacroScope_1129_ = lean_ctor_get(v___x_1126_, 1);
v_ngen_1130_ = lean_ctor_get(v___x_1126_, 2);
v_auxDeclNGen_1131_ = lean_ctor_get(v___x_1126_, 3);
v_cache_1132_ = lean_ctor_get(v___x_1126_, 5);
v_recordedDeps_1133_ = lean_ctor_get(v___x_1126_, 6);
v_messages_1134_ = lean_ctor_get(v___x_1126_, 7);
v_infoState_1135_ = lean_ctor_get(v___x_1126_, 8);
v_snapshotTasks_1136_ = lean_ctor_get(v___x_1126_, 9);
v_isSharedCheck_1166_ = !lean_is_exclusive(v___x_1126_);
if (v_isSharedCheck_1166_ == 0)
{
v___x_1138_ = v___x_1126_;
v_isShared_1139_ = v_isSharedCheck_1166_;
goto v_resetjp_1137_;
}
else
{
lean_inc(v_snapshotTasks_1136_);
lean_inc(v_infoState_1135_);
lean_inc(v_messages_1134_);
lean_inc(v_recordedDeps_1133_);
lean_inc(v_cache_1132_);
lean_inc(v_traceState_1127_);
lean_inc(v_auxDeclNGen_1131_);
lean_inc(v_ngen_1130_);
lean_inc(v_nextMacroScope_1129_);
lean_inc(v_env_1128_);
lean_dec(v___x_1126_);
v___x_1138_ = lean_box(0);
v_isShared_1139_ = v_isSharedCheck_1166_;
goto v_resetjp_1137_;
}
v_resetjp_1137_:
{
uint64_t v_tid_1140_; lean_object* v_traces_1141_; lean_object* v___x_1143_; uint8_t v_isShared_1144_; uint8_t v_isSharedCheck_1165_; 
v_tid_1140_ = lean_ctor_get_uint64(v_traceState_1127_, sizeof(void*)*1);
v_traces_1141_ = lean_ctor_get(v_traceState_1127_, 0);
v_isSharedCheck_1165_ = !lean_is_exclusive(v_traceState_1127_);
if (v_isSharedCheck_1165_ == 0)
{
v___x_1143_ = v_traceState_1127_;
v_isShared_1144_ = v_isSharedCheck_1165_;
goto v_resetjp_1142_;
}
else
{
lean_inc(v_traces_1141_);
lean_dec(v_traceState_1127_);
v___x_1143_ = lean_box(0);
v_isShared_1144_ = v_isSharedCheck_1165_;
goto v_resetjp_1142_;
}
v_resetjp_1142_:
{
lean_object* v___x_1145_; lean_object* v___x_1146_; double v___x_1147_; uint8_t v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1156_; 
v___x_1145_ = lean_box(0);
v___x_1146_ = lean_box(0);
v___x_1147_ = lean_float_of_bits(0ULL);
v___x_1148_ = 0;
v___x_1149_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__0));
v___x_1150_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1150_, 0, v_cls_1113_);
lean_ctor_set(v___x_1150_, 1, v___x_1146_);
lean_ctor_set(v___x_1150_, 2, v___x_1149_);
lean_ctor_set_float(v___x_1150_, sizeof(void*)*3, v___x_1147_);
lean_ctor_set_float(v___x_1150_, sizeof(void*)*3 + 8, v___x_1147_);
lean_ctor_set_uint8(v___x_1150_, sizeof(void*)*3 + 16, v___x_1148_);
v___x_1151_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___closed__1));
v___x_1152_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1152_, 0, v___x_1150_);
lean_ctor_set(v___x_1152_, 1, v_a_1122_);
lean_ctor_set(v___x_1152_, 2, v___x_1151_);
lean_inc(v_ref_1120_);
v___x_1153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1153_, 0, v_ref_1120_);
lean_ctor_set(v___x_1153_, 1, v___x_1152_);
v___x_1154_ = l_Lean_PersistentArray_push___redArg(v_traces_1141_, v___x_1153_);
if (v_isShared_1144_ == 0)
{
lean_ctor_set(v___x_1143_, 0, v___x_1154_);
v___x_1156_ = v___x_1143_;
goto v_reusejp_1155_;
}
else
{
lean_object* v_reuseFailAlloc_1164_; 
v_reuseFailAlloc_1164_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1164_, 0, v___x_1154_);
lean_ctor_set_uint64(v_reuseFailAlloc_1164_, sizeof(void*)*1, v_tid_1140_);
v___x_1156_ = v_reuseFailAlloc_1164_;
goto v_reusejp_1155_;
}
v_reusejp_1155_:
{
lean_object* v___x_1158_; 
if (v_isShared_1139_ == 0)
{
lean_ctor_set(v___x_1138_, 4, v___x_1156_);
v___x_1158_ = v___x_1138_;
goto v_reusejp_1157_;
}
else
{
lean_object* v_reuseFailAlloc_1163_; 
v_reuseFailAlloc_1163_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1163_, 0, v_env_1128_);
lean_ctor_set(v_reuseFailAlloc_1163_, 1, v_nextMacroScope_1129_);
lean_ctor_set(v_reuseFailAlloc_1163_, 2, v_ngen_1130_);
lean_ctor_set(v_reuseFailAlloc_1163_, 3, v_auxDeclNGen_1131_);
lean_ctor_set(v_reuseFailAlloc_1163_, 4, v___x_1156_);
lean_ctor_set(v_reuseFailAlloc_1163_, 5, v_cache_1132_);
lean_ctor_set(v_reuseFailAlloc_1163_, 6, v_recordedDeps_1133_);
lean_ctor_set(v_reuseFailAlloc_1163_, 7, v_messages_1134_);
lean_ctor_set(v_reuseFailAlloc_1163_, 8, v_infoState_1135_);
lean_ctor_set(v_reuseFailAlloc_1163_, 9, v_snapshotTasks_1136_);
v___x_1158_ = v_reuseFailAlloc_1163_;
goto v_reusejp_1157_;
}
v_reusejp_1157_:
{
lean_object* v___x_1159_; lean_object* v___x_1161_; 
v___x_1159_ = lean_st_ref_put(v___y_1118_, v___x_1158_);
if (v_isShared_1125_ == 0)
{
lean_ctor_set(v___x_1124_, 0, v___x_1145_);
v___x_1161_ = v___x_1124_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1162_; 
v_reuseFailAlloc_1162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1162_, 0, v___x_1145_);
v___x_1161_ = v_reuseFailAlloc_1162_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
return v___x_1161_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg___boxed(lean_object* v_cls_1168_, lean_object* v_msg_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_){
_start:
{
lean_object* v_res_1175_; 
v_res_1175_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(v_cls_1168_, v_msg_1169_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_);
lean_dec(v___y_1173_);
lean_dec_ref(v___y_1172_);
lean_dec(v___y_1171_);
lean_dec_ref(v___y_1170_);
return v_res_1175_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__7(lean_object* v___x_1176_, lean_object* v_as_1177_, size_t v_i_1178_, size_t v_stop_1179_, lean_object* v_b_1180_){
_start:
{
lean_object* v___y_1182_; uint8_t v___x_1186_; 
v___x_1186_ = lean_usize_dec_eq(v_i_1178_, v_stop_1179_);
if (v___x_1186_ == 0)
{
lean_object* v_keys_1187_; lean_object* v___x_1188_; uint8_t v___x_1189_; 
v_keys_1187_ = lean_ctor_get(v___x_1176_, 0);
v___x_1188_ = lean_array_uget_borrowed(v_as_1177_, v_i_1178_);
v___x_1189_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Relevance_checkFact_spec__1___redArg(v_keys_1187_, v___x_1188_);
if (v___x_1189_ == 0)
{
lean_object* v___x_1190_; 
lean_inc(v___x_1188_);
v___x_1190_ = lean_array_push(v_b_1180_, v___x_1188_);
v___y_1182_ = v___x_1190_;
goto v___jp_1181_;
}
else
{
v___y_1182_ = v_b_1180_;
goto v___jp_1181_;
}
}
else
{
return v_b_1180_;
}
v___jp_1181_:
{
size_t v___x_1183_; size_t v___x_1184_; 
v___x_1183_ = ((size_t)1ULL);
v___x_1184_ = lean_usize_add(v_i_1178_, v___x_1183_);
v_i_1178_ = v___x_1184_;
v_b_1180_ = v___y_1182_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__7___boxed(lean_object* v___x_1191_, lean_object* v_as_1192_, lean_object* v_i_1193_, lean_object* v_stop_1194_, lean_object* v_b_1195_){
_start:
{
size_t v_i_boxed_1196_; size_t v_stop_boxed_1197_; lean_object* v_res_1198_; 
v_i_boxed_1196_ = lean_unbox_usize(v_i_1193_);
lean_dec(v_i_1193_);
v_stop_boxed_1197_ = lean_unbox_usize(v_stop_1194_);
lean_dec(v_stop_1194_);
v_res_1198_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__7(v___x_1191_, v_as_1192_, v_i_boxed_1196_, v_stop_boxed_1197_, v_b_1195_);
lean_dec_ref(v_as_1192_);
lean_dec_ref(v___x_1191_);
return v_res_1198_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5(void){
_start:
{
lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; 
v___x_1207_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2));
v___x_1208_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__4));
v___x_1209_ = l_Lean_Name_append(v___x_1208_, v___x_1207_);
return v___x_1209_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__7(void){
_start:
{
lean_object* v___x_1211_; lean_object* v___x_1212_; 
v___x_1211_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__6));
v___x_1212_ = l_Lean_stringToMessageData(v___x_1211_);
return v___x_1212_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_registerKeys(lean_object* v_keys_1215_, lean_object* v_generation_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_, lean_object* v_a_1226_){
_start:
{
lean_object* v___x_1228_; lean_object* v_toGoalState_1229_; lean_object* v_relevance_1230_; lean_object* v___y_1232_; lean_object* v___y_1233_; lean_object* v___x_1362_; lean_object* v___y_1364_; lean_object* v___x_1374_; lean_object* v___x_1375_; uint8_t v___x_1376_; 
v___x_1228_ = lean_st_ref_get(v_a_1217_);
v_toGoalState_1229_ = lean_ctor_get(v___x_1228_, 0);
lean_inc_ref(v_toGoalState_1229_);
lean_dec(v___x_1228_);
v_relevance_1230_ = lean_ctor_get(v_toGoalState_1229_, 21);
lean_inc_ref(v_relevance_1230_);
lean_dec_ref(v_toGoalState_1229_);
v___x_1362_ = lean_unsigned_to_nat(0u);
v___x_1374_ = lean_array_get_size(v_keys_1215_);
v___x_1375_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
v___x_1376_ = lean_nat_dec_lt(v___x_1362_, v___x_1374_);
if (v___x_1376_ == 0)
{
v___y_1364_ = v___x_1375_;
goto v___jp_1363_;
}
else
{
size_t v___x_1377_; size_t v___x_1378_; lean_object* v___x_1379_; 
v___x_1377_ = ((size_t)0ULL);
v___x_1378_ = lean_usize_of_nat(v___x_1374_);
v___x_1379_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__7(v_relevance_1230_, v_keys_1215_, v___x_1377_, v___x_1378_, v___x_1375_);
v___y_1364_ = v___x_1379_;
goto v___jp_1363_;
}
v___jp_1231_:
{
lean_object* v___x_1234_; lean_object* v_toGoalState_1235_; lean_object* v_relevance_1236_; lean_object* v_mvarId_1237_; lean_object* v___x_1239_; uint8_t v_isShared_1240_; uint8_t v_isSharedCheck_1360_; 
v___x_1234_ = lean_st_ref_take(v_a_1217_);
v_toGoalState_1235_ = lean_ctor_get(v___x_1234_, 0);
lean_inc_ref(v_toGoalState_1235_);
v_relevance_1236_ = lean_ctor_get(v_toGoalState_1235_, 21);
lean_inc_ref(v_relevance_1236_);
v_mvarId_1237_ = lean_ctor_get(v___x_1234_, 1);
v_isSharedCheck_1360_ = !lean_is_exclusive(v___x_1234_);
if (v_isSharedCheck_1360_ == 0)
{
lean_object* v_unused_1361_; 
v_unused_1361_ = lean_ctor_get(v___x_1234_, 0);
lean_dec(v_unused_1361_);
v___x_1239_ = v___x_1234_;
v_isShared_1240_ = v_isSharedCheck_1360_;
goto v_resetjp_1238_;
}
else
{
lean_inc(v_mvarId_1237_);
lean_dec(v___x_1234_);
v___x_1239_ = lean_box(0);
v_isShared_1240_ = v_isSharedCheck_1360_;
goto v_resetjp_1238_;
}
v_resetjp_1238_:
{
lean_object* v_nextDeclIdx_1241_; lean_object* v_enodeMap_1242_; lean_object* v_exprs_1243_; lean_object* v_parents_1244_; lean_object* v_congrTable_1245_; lean_object* v_appMap_1246_; lean_object* v_indicesFound_1247_; lean_object* v_toProcess_1248_; lean_object* v_internalizing_1249_; uint8_t v_inconsistent_1250_; lean_object* v_nextIdx_1251_; lean_object* v_newRawFacts_1252_; lean_object* v_facts_1253_; lean_object* v_extThms_1254_; lean_object* v_numExtInstances_1255_; lean_object* v_ematch_1256_; lean_object* v_inj_1257_; lean_object* v_split_1258_; lean_object* v_clean_1259_; lean_object* v_sstates_1260_; lean_object* v_goalStack_1261_; uint64_t v_introBase_1262_; lean_object* v_numIntros_1263_; lean_object* v___x_1265_; uint8_t v_isShared_1266_; uint8_t v_isSharedCheck_1358_; 
v_nextDeclIdx_1241_ = lean_ctor_get(v_toGoalState_1235_, 0);
v_enodeMap_1242_ = lean_ctor_get(v_toGoalState_1235_, 1);
v_exprs_1243_ = lean_ctor_get(v_toGoalState_1235_, 2);
v_parents_1244_ = lean_ctor_get(v_toGoalState_1235_, 3);
v_congrTable_1245_ = lean_ctor_get(v_toGoalState_1235_, 4);
v_appMap_1246_ = lean_ctor_get(v_toGoalState_1235_, 5);
v_indicesFound_1247_ = lean_ctor_get(v_toGoalState_1235_, 6);
v_toProcess_1248_ = lean_ctor_get(v_toGoalState_1235_, 7);
v_internalizing_1249_ = lean_ctor_get(v_toGoalState_1235_, 8);
v_inconsistent_1250_ = lean_ctor_get_uint8(v_toGoalState_1235_, sizeof(void*)*22 + 8);
v_nextIdx_1251_ = lean_ctor_get(v_toGoalState_1235_, 9);
v_newRawFacts_1252_ = lean_ctor_get(v_toGoalState_1235_, 10);
v_facts_1253_ = lean_ctor_get(v_toGoalState_1235_, 11);
v_extThms_1254_ = lean_ctor_get(v_toGoalState_1235_, 12);
v_numExtInstances_1255_ = lean_ctor_get(v_toGoalState_1235_, 13);
v_ematch_1256_ = lean_ctor_get(v_toGoalState_1235_, 14);
v_inj_1257_ = lean_ctor_get(v_toGoalState_1235_, 15);
v_split_1258_ = lean_ctor_get(v_toGoalState_1235_, 16);
v_clean_1259_ = lean_ctor_get(v_toGoalState_1235_, 17);
v_sstates_1260_ = lean_ctor_get(v_toGoalState_1235_, 18);
v_goalStack_1261_ = lean_ctor_get(v_toGoalState_1235_, 19);
v_introBase_1262_ = lean_ctor_get_uint64(v_toGoalState_1235_, sizeof(void*)*22);
v_numIntros_1263_ = lean_ctor_get(v_toGoalState_1235_, 20);
v_isSharedCheck_1358_ = !lean_is_exclusive(v_toGoalState_1235_);
if (v_isSharedCheck_1358_ == 0)
{
lean_object* v_unused_1359_; 
v_unused_1359_ = lean_ctor_get(v_toGoalState_1235_, 21);
lean_dec(v_unused_1359_);
v___x_1265_ = v_toGoalState_1235_;
v_isShared_1266_ = v_isSharedCheck_1358_;
goto v_resetjp_1264_;
}
else
{
lean_inc(v_numIntros_1263_);
lean_inc(v_goalStack_1261_);
lean_inc(v_sstates_1260_);
lean_inc(v_clean_1259_);
lean_inc(v_split_1258_);
lean_inc(v_inj_1257_);
lean_inc(v_ematch_1256_);
lean_inc(v_numExtInstances_1255_);
lean_inc(v_extThms_1254_);
lean_inc(v_facts_1253_);
lean_inc(v_newRawFacts_1252_);
lean_inc(v_nextIdx_1251_);
lean_inc(v_internalizing_1249_);
lean_inc(v_toProcess_1248_);
lean_inc(v_indicesFound_1247_);
lean_inc(v_appMap_1246_);
lean_inc(v_congrTable_1245_);
lean_inc(v_parents_1244_);
lean_inc(v_exprs_1243_);
lean_inc(v_enodeMap_1242_);
lean_inc(v_nextDeclIdx_1241_);
lean_dec(v_toGoalState_1235_);
v___x_1265_ = lean_box(0);
v_isShared_1266_ = v_isSharedCheck_1358_;
goto v_resetjp_1264_;
}
v_resetjp_1264_:
{
lean_object* v_skipped_1267_; lean_object* v___x_1269_; uint8_t v_isShared_1270_; uint8_t v_isSharedCheck_1356_; 
v_skipped_1267_ = lean_ctor_get(v_relevance_1236_, 1);
v_isSharedCheck_1356_ = !lean_is_exclusive(v_relevance_1236_);
if (v_isSharedCheck_1356_ == 0)
{
lean_object* v_unused_1357_; 
v_unused_1357_ = lean_ctor_get(v_relevance_1236_, 0);
lean_dec(v_unused_1357_);
v___x_1269_ = v_relevance_1236_;
v_isShared_1270_ = v_isSharedCheck_1356_;
goto v_resetjp_1268_;
}
else
{
lean_inc(v_skipped_1267_);
lean_dec(v_relevance_1236_);
v___x_1269_ = lean_box(0);
v_isShared_1270_ = v_isSharedCheck_1356_;
goto v_resetjp_1268_;
}
v_resetjp_1268_:
{
lean_object* v___x_1272_; 
if (v_isShared_1270_ == 0)
{
lean_ctor_set(v___x_1269_, 0, v___y_1233_);
v___x_1272_ = v___x_1269_;
goto v_reusejp_1271_;
}
else
{
lean_object* v_reuseFailAlloc_1355_; 
v_reuseFailAlloc_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1355_, 0, v___y_1233_);
lean_ctor_set(v_reuseFailAlloc_1355_, 1, v_skipped_1267_);
v___x_1272_ = v_reuseFailAlloc_1355_;
goto v_reusejp_1271_;
}
v_reusejp_1271_:
{
lean_object* v___x_1274_; 
if (v_isShared_1266_ == 0)
{
lean_ctor_set(v___x_1265_, 21, v___x_1272_);
v___x_1274_ = v___x_1265_;
goto v_reusejp_1273_;
}
else
{
lean_object* v_reuseFailAlloc_1354_; 
v_reuseFailAlloc_1354_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_1354_, 0, v_nextDeclIdx_1241_);
lean_ctor_set(v_reuseFailAlloc_1354_, 1, v_enodeMap_1242_);
lean_ctor_set(v_reuseFailAlloc_1354_, 2, v_exprs_1243_);
lean_ctor_set(v_reuseFailAlloc_1354_, 3, v_parents_1244_);
lean_ctor_set(v_reuseFailAlloc_1354_, 4, v_congrTable_1245_);
lean_ctor_set(v_reuseFailAlloc_1354_, 5, v_appMap_1246_);
lean_ctor_set(v_reuseFailAlloc_1354_, 6, v_indicesFound_1247_);
lean_ctor_set(v_reuseFailAlloc_1354_, 7, v_toProcess_1248_);
lean_ctor_set(v_reuseFailAlloc_1354_, 8, v_internalizing_1249_);
lean_ctor_set(v_reuseFailAlloc_1354_, 9, v_nextIdx_1251_);
lean_ctor_set(v_reuseFailAlloc_1354_, 10, v_newRawFacts_1252_);
lean_ctor_set(v_reuseFailAlloc_1354_, 11, v_facts_1253_);
lean_ctor_set(v_reuseFailAlloc_1354_, 12, v_extThms_1254_);
lean_ctor_set(v_reuseFailAlloc_1354_, 13, v_numExtInstances_1255_);
lean_ctor_set(v_reuseFailAlloc_1354_, 14, v_ematch_1256_);
lean_ctor_set(v_reuseFailAlloc_1354_, 15, v_inj_1257_);
lean_ctor_set(v_reuseFailAlloc_1354_, 16, v_split_1258_);
lean_ctor_set(v_reuseFailAlloc_1354_, 17, v_clean_1259_);
lean_ctor_set(v_reuseFailAlloc_1354_, 18, v_sstates_1260_);
lean_ctor_set(v_reuseFailAlloc_1354_, 19, v_goalStack_1261_);
lean_ctor_set(v_reuseFailAlloc_1354_, 20, v_numIntros_1263_);
lean_ctor_set(v_reuseFailAlloc_1354_, 21, v___x_1272_);
lean_ctor_set_uint8(v_reuseFailAlloc_1354_, sizeof(void*)*22 + 8, v_inconsistent_1250_);
lean_ctor_set_uint64(v_reuseFailAlloc_1354_, sizeof(void*)*22, v_introBase_1262_);
v___x_1274_ = v_reuseFailAlloc_1354_;
goto v_reusejp_1273_;
}
v_reusejp_1273_:
{
lean_object* v___x_1276_; 
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 0, v___x_1274_);
v___x_1276_ = v___x_1239_;
goto v_reusejp_1275_;
}
else
{
lean_object* v_reuseFailAlloc_1353_; 
v_reuseFailAlloc_1353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1353_, 0, v___x_1274_);
lean_ctor_set(v_reuseFailAlloc_1353_, 1, v_mvarId_1237_);
v___x_1276_ = v_reuseFailAlloc_1353_;
goto v_reusejp_1275_;
}
v_reusejp_1275_:
{
lean_object* v___x_1277_; lean_object* v_skipped_1278_; uint8_t v___x_1279_; 
v___x_1277_ = lean_st_ref_put(v_a_1217_, v___x_1276_);
v_skipped_1278_ = lean_ctor_get(v_relevance_1230_, 1);
lean_inc(v_skipped_1278_);
lean_dec_ref(v_relevance_1230_);
v___x_1279_ = l_List_isEmpty___redArg(v_skipped_1278_);
if (v___x_1279_ == 0)
{
lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v_fst_1282_; lean_object* v_snd_1283_; uint8_t v___x_1284_; 
v___x_1280_ = ((lean_object*)(l_Lean_Meta_Grind_Relevance_registerKeys___closed__0));
v___x_1281_ = l_List_partition_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__3(v___y_1232_, v_skipped_1278_, v___x_1280_);
lean_dec_ref(v___y_1232_);
v_fst_1282_ = lean_ctor_get(v___x_1281_, 0);
lean_inc(v_fst_1282_);
v_snd_1283_ = lean_ctor_get(v___x_1281_, 1);
lean_inc(v_snd_1283_);
lean_dec_ref(v___x_1281_);
v___x_1284_ = l_List_isEmpty___redArg(v_fst_1282_);
if (v___x_1284_ == 0)
{
lean_object* v___x_1285_; lean_object* v_toGoalState_1286_; lean_object* v_relevance_1287_; lean_object* v_mvarId_1288_; lean_object* v___x_1290_; uint8_t v_isShared_1291_; uint8_t v_isSharedCheck_1347_; 
v___x_1285_ = lean_st_ref_take(v_a_1217_);
v_toGoalState_1286_ = lean_ctor_get(v___x_1285_, 0);
lean_inc_ref(v_toGoalState_1286_);
v_relevance_1287_ = lean_ctor_get(v_toGoalState_1286_, 21);
lean_inc_ref(v_relevance_1287_);
v_mvarId_1288_ = lean_ctor_get(v___x_1285_, 1);
v_isSharedCheck_1347_ = !lean_is_exclusive(v___x_1285_);
if (v_isSharedCheck_1347_ == 0)
{
lean_object* v_unused_1348_; 
v_unused_1348_ = lean_ctor_get(v___x_1285_, 0);
lean_dec(v_unused_1348_);
v___x_1290_ = v___x_1285_;
v_isShared_1291_ = v_isSharedCheck_1347_;
goto v_resetjp_1289_;
}
else
{
lean_inc(v_mvarId_1288_);
lean_dec(v___x_1285_);
v___x_1290_ = lean_box(0);
v_isShared_1291_ = v_isSharedCheck_1347_;
goto v_resetjp_1289_;
}
v_resetjp_1289_:
{
lean_object* v_nextDeclIdx_1292_; lean_object* v_enodeMap_1293_; lean_object* v_exprs_1294_; lean_object* v_parents_1295_; lean_object* v_congrTable_1296_; lean_object* v_appMap_1297_; lean_object* v_indicesFound_1298_; lean_object* v_toProcess_1299_; lean_object* v_internalizing_1300_; uint8_t v_inconsistent_1301_; lean_object* v_nextIdx_1302_; lean_object* v_newRawFacts_1303_; lean_object* v_facts_1304_; lean_object* v_extThms_1305_; lean_object* v_numExtInstances_1306_; lean_object* v_ematch_1307_; lean_object* v_inj_1308_; lean_object* v_split_1309_; lean_object* v_clean_1310_; lean_object* v_sstates_1311_; lean_object* v_goalStack_1312_; uint64_t v_introBase_1313_; lean_object* v_numIntros_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1345_; 
v_nextDeclIdx_1292_ = lean_ctor_get(v_toGoalState_1286_, 0);
v_enodeMap_1293_ = lean_ctor_get(v_toGoalState_1286_, 1);
v_exprs_1294_ = lean_ctor_get(v_toGoalState_1286_, 2);
v_parents_1295_ = lean_ctor_get(v_toGoalState_1286_, 3);
v_congrTable_1296_ = lean_ctor_get(v_toGoalState_1286_, 4);
v_appMap_1297_ = lean_ctor_get(v_toGoalState_1286_, 5);
v_indicesFound_1298_ = lean_ctor_get(v_toGoalState_1286_, 6);
v_toProcess_1299_ = lean_ctor_get(v_toGoalState_1286_, 7);
v_internalizing_1300_ = lean_ctor_get(v_toGoalState_1286_, 8);
v_inconsistent_1301_ = lean_ctor_get_uint8(v_toGoalState_1286_, sizeof(void*)*22 + 8);
v_nextIdx_1302_ = lean_ctor_get(v_toGoalState_1286_, 9);
v_newRawFacts_1303_ = lean_ctor_get(v_toGoalState_1286_, 10);
v_facts_1304_ = lean_ctor_get(v_toGoalState_1286_, 11);
v_extThms_1305_ = lean_ctor_get(v_toGoalState_1286_, 12);
v_numExtInstances_1306_ = lean_ctor_get(v_toGoalState_1286_, 13);
v_ematch_1307_ = lean_ctor_get(v_toGoalState_1286_, 14);
v_inj_1308_ = lean_ctor_get(v_toGoalState_1286_, 15);
v_split_1309_ = lean_ctor_get(v_toGoalState_1286_, 16);
v_clean_1310_ = lean_ctor_get(v_toGoalState_1286_, 17);
v_sstates_1311_ = lean_ctor_get(v_toGoalState_1286_, 18);
v_goalStack_1312_ = lean_ctor_get(v_toGoalState_1286_, 19);
v_introBase_1313_ = lean_ctor_get_uint64(v_toGoalState_1286_, sizeof(void*)*22);
v_numIntros_1314_ = lean_ctor_get(v_toGoalState_1286_, 20);
v_isSharedCheck_1345_ = !lean_is_exclusive(v_toGoalState_1286_);
if (v_isSharedCheck_1345_ == 0)
{
lean_object* v_unused_1346_; 
v_unused_1346_ = lean_ctor_get(v_toGoalState_1286_, 21);
lean_dec(v_unused_1346_);
v___x_1316_ = v_toGoalState_1286_;
v_isShared_1317_ = v_isSharedCheck_1345_;
goto v_resetjp_1315_;
}
else
{
lean_inc(v_numIntros_1314_);
lean_inc(v_goalStack_1312_);
lean_inc(v_sstates_1311_);
lean_inc(v_clean_1310_);
lean_inc(v_split_1309_);
lean_inc(v_inj_1308_);
lean_inc(v_ematch_1307_);
lean_inc(v_numExtInstances_1306_);
lean_inc(v_extThms_1305_);
lean_inc(v_facts_1304_);
lean_inc(v_newRawFacts_1303_);
lean_inc(v_nextIdx_1302_);
lean_inc(v_internalizing_1300_);
lean_inc(v_toProcess_1299_);
lean_inc(v_indicesFound_1298_);
lean_inc(v_appMap_1297_);
lean_inc(v_congrTable_1296_);
lean_inc(v_parents_1295_);
lean_inc(v_exprs_1294_);
lean_inc(v_enodeMap_1293_);
lean_inc(v_nextDeclIdx_1292_);
lean_dec(v_toGoalState_1286_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1345_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v_keys_1318_; lean_object* v___x_1320_; uint8_t v_isShared_1321_; uint8_t v_isSharedCheck_1343_; 
v_keys_1318_ = lean_ctor_get(v_relevance_1287_, 0);
v_isSharedCheck_1343_ = !lean_is_exclusive(v_relevance_1287_);
if (v_isSharedCheck_1343_ == 0)
{
lean_object* v_unused_1344_; 
v_unused_1344_ = lean_ctor_get(v_relevance_1287_, 1);
lean_dec(v_unused_1344_);
v___x_1320_ = v_relevance_1287_;
v_isShared_1321_ = v_isSharedCheck_1343_;
goto v_resetjp_1319_;
}
else
{
lean_inc(v_keys_1318_);
lean_dec(v_relevance_1287_);
v___x_1320_ = lean_box(0);
v_isShared_1321_ = v_isSharedCheck_1343_;
goto v_resetjp_1319_;
}
v_resetjp_1319_:
{
lean_object* v___x_1323_; 
if (v_isShared_1321_ == 0)
{
lean_ctor_set(v___x_1320_, 1, v_snd_1283_);
v___x_1323_ = v___x_1320_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v_keys_1318_);
lean_ctor_set(v_reuseFailAlloc_1342_, 1, v_snd_1283_);
v___x_1323_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
lean_object* v___x_1325_; 
if (v_isShared_1317_ == 0)
{
lean_ctor_set(v___x_1316_, 21, v___x_1323_);
v___x_1325_ = v___x_1316_;
goto v_reusejp_1324_;
}
else
{
lean_object* v_reuseFailAlloc_1341_; 
v_reuseFailAlloc_1341_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_1341_, 0, v_nextDeclIdx_1292_);
lean_ctor_set(v_reuseFailAlloc_1341_, 1, v_enodeMap_1293_);
lean_ctor_set(v_reuseFailAlloc_1341_, 2, v_exprs_1294_);
lean_ctor_set(v_reuseFailAlloc_1341_, 3, v_parents_1295_);
lean_ctor_set(v_reuseFailAlloc_1341_, 4, v_congrTable_1296_);
lean_ctor_set(v_reuseFailAlloc_1341_, 5, v_appMap_1297_);
lean_ctor_set(v_reuseFailAlloc_1341_, 6, v_indicesFound_1298_);
lean_ctor_set(v_reuseFailAlloc_1341_, 7, v_toProcess_1299_);
lean_ctor_set(v_reuseFailAlloc_1341_, 8, v_internalizing_1300_);
lean_ctor_set(v_reuseFailAlloc_1341_, 9, v_nextIdx_1302_);
lean_ctor_set(v_reuseFailAlloc_1341_, 10, v_newRawFacts_1303_);
lean_ctor_set(v_reuseFailAlloc_1341_, 11, v_facts_1304_);
lean_ctor_set(v_reuseFailAlloc_1341_, 12, v_extThms_1305_);
lean_ctor_set(v_reuseFailAlloc_1341_, 13, v_numExtInstances_1306_);
lean_ctor_set(v_reuseFailAlloc_1341_, 14, v_ematch_1307_);
lean_ctor_set(v_reuseFailAlloc_1341_, 15, v_inj_1308_);
lean_ctor_set(v_reuseFailAlloc_1341_, 16, v_split_1309_);
lean_ctor_set(v_reuseFailAlloc_1341_, 17, v_clean_1310_);
lean_ctor_set(v_reuseFailAlloc_1341_, 18, v_sstates_1311_);
lean_ctor_set(v_reuseFailAlloc_1341_, 19, v_goalStack_1312_);
lean_ctor_set(v_reuseFailAlloc_1341_, 20, v_numIntros_1314_);
lean_ctor_set(v_reuseFailAlloc_1341_, 21, v___x_1323_);
lean_ctor_set_uint8(v_reuseFailAlloc_1341_, sizeof(void*)*22 + 8, v_inconsistent_1301_);
lean_ctor_set_uint64(v_reuseFailAlloc_1341_, sizeof(void*)*22, v_introBase_1313_);
v___x_1325_ = v_reuseFailAlloc_1341_;
goto v_reusejp_1324_;
}
v_reusejp_1324_:
{
lean_object* v___x_1327_; 
if (v_isShared_1291_ == 0)
{
lean_ctor_set(v___x_1290_, 0, v___x_1325_);
v___x_1327_ = v___x_1290_;
goto v_reusejp_1326_;
}
else
{
lean_object* v_reuseFailAlloc_1340_; 
v_reuseFailAlloc_1340_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1340_, 0, v___x_1325_);
lean_ctor_set(v_reuseFailAlloc_1340_, 1, v_mvarId_1288_);
v___x_1327_ = v_reuseFailAlloc_1340_;
goto v_reusejp_1326_;
}
v_reusejp_1326_:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1330_; lean_object* v___x_1331_; 
v___x_1328_ = lean_st_ref_put(v_a_1217_, v___x_1327_);
v___x_1329_ = l_List_reverse___redArg(v_fst_1282_);
v___x_1330_ = lean_box(0);
v___x_1331_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg(v_generation_1216_, v___x_1329_, v___x_1330_, v_a_1217_, v_a_1218_, v_a_1219_, v_a_1220_, v_a_1221_, v_a_1222_, v_a_1223_, v_a_1224_, v_a_1225_, v_a_1226_);
lean_dec(v___x_1329_);
if (lean_ptr_tag(v___x_1331_) == 0)
{
lean_object* v___x_1333_; uint8_t v_isShared_1334_; uint8_t v_isSharedCheck_1338_; 
v_isSharedCheck_1338_ = !lean_is_exclusive(v___x_1331_);
if (v_isSharedCheck_1338_ == 0)
{
lean_object* v_unused_1339_; 
v_unused_1339_ = lean_ctor_get(v___x_1331_, 0);
lean_dec(v_unused_1339_);
v___x_1333_ = v___x_1331_;
v_isShared_1334_ = v_isSharedCheck_1338_;
goto v_resetjp_1332_;
}
else
{
lean_dec(v___x_1331_);
v___x_1333_ = lean_box(0);
v_isShared_1334_ = v_isSharedCheck_1338_;
goto v_resetjp_1332_;
}
v_resetjp_1332_:
{
lean_object* v___x_1336_; 
if (v_isShared_1334_ == 0)
{
lean_ctor_set(v___x_1333_, 0, v___x_1330_);
v___x_1336_ = v___x_1333_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v___x_1330_);
v___x_1336_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
return v___x_1336_;
}
}
}
else
{
return v___x_1331_;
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
lean_object* v___x_1349_; lean_object* v___x_1350_; 
lean_dec(v_snd_1283_);
lean_dec(v_fst_1282_);
lean_dec(v_generation_1216_);
v___x_1349_ = lean_box(0);
v___x_1350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1350_, 0, v___x_1349_);
return v___x_1350_;
}
}
else
{
lean_object* v___x_1351_; lean_object* v___x_1352_; 
lean_dec(v_skipped_1278_);
lean_dec_ref(v___y_1232_);
lean_dec(v_generation_1216_);
v___x_1351_ = lean_box(0);
v___x_1352_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1352_, 0, v___x_1351_);
return v___x_1352_;
}
}
}
}
}
}
}
}
v___jp_1363_:
{
lean_object* v___x_1365_; uint8_t v___x_1366_; 
v___x_1365_ = lean_array_get_size(v___y_1364_);
v___x_1366_ = lean_nat_dec_eq(v___x_1365_, v___x_1362_);
if (v___x_1366_ == 0)
{
lean_object* v_keys_1367_; uint8_t v___x_1368_; 
v_keys_1367_ = lean_ctor_get(v_relevance_1230_, 0);
v___x_1368_ = lean_nat_dec_lt(v___x_1362_, v___x_1365_);
if (v___x_1368_ == 0)
{
lean_inc_ref(v_keys_1367_);
v___y_1232_ = v___y_1364_;
v___y_1233_ = v_keys_1367_;
goto v___jp_1231_;
}
else
{
size_t v___x_1369_; size_t v___x_1370_; lean_object* v___x_1371_; 
v___x_1369_ = ((size_t)0ULL);
v___x_1370_ = lean_usize_of_nat(v___x_1365_);
lean_inc_ref(v_keys_1367_);
v___x_1371_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__6(v___y_1364_, v___x_1369_, v___x_1370_, v_keys_1367_);
v___y_1232_ = v___y_1364_;
v___y_1233_ = v___x_1371_;
goto v___jp_1231_;
}
}
else
{
lean_object* v___x_1372_; lean_object* v___x_1373_; 
lean_dec_ref(v___y_1364_);
lean_dec_ref(v_relevance_1230_);
lean_dec(v_generation_1216_);
v___x_1372_ = lean_box(0);
v___x_1373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1373_, 0, v___x_1372_);
return v___x_1373_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg(lean_object* v_generation_1380_, lean_object* v_as_x27_1381_, lean_object* v_b_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_){
_start:
{
if (!lean_is_scalar(v_as_x27_1381_))
{
lean_object* v_toCold_1395_; lean_object* v_options_1396_; lean_object* v_head_1397_; lean_object* v_tail_1398_; lean_object* v_inheritedTraceOptions_1399_; uint8_t v_hasTrace_1400_; lean_object* v___x_1401_; lean_object* v___y_1403_; lean_object* v___y_1404_; lean_object* v___y_1405_; lean_object* v___y_1406_; lean_object* v___y_1407_; lean_object* v___y_1408_; lean_object* v___y_1409_; lean_object* v___y_1410_; lean_object* v___y_1411_; lean_object* v___y_1412_; lean_object* v___y_1413_; lean_object* v___y_1414_; lean_object* v___y_1415_; lean_object* v___y_1416_; lean_object* v___y_1424_; lean_object* v___y_1425_; lean_object* v___y_1426_; lean_object* v___y_1427_; lean_object* v___y_1428_; lean_object* v___y_1429_; lean_object* v___y_1430_; lean_object* v___y_1431_; lean_object* v___y_1432_; lean_object* v___y_1433_; 
v_toCold_1395_ = lean_ctor_get(v___y_1391_, 0);
v_options_1396_ = lean_ctor_get(v_toCold_1395_, 2);
v_head_1397_ = lean_ctor_get(v_as_x27_1381_, 0);
v_tail_1398_ = lean_ctor_get(v_as_x27_1381_, 1);
v_inheritedTraceOptions_1399_ = lean_ctor_get(v_toCold_1395_, 11);
v_hasTrace_1400_ = lean_ctor_get_uint8(v_options_1396_, sizeof(void*)*1);
v___x_1401_ = lean_box(0);
if (v_hasTrace_1400_ == 0)
{
v___y_1424_ = v___y_1383_;
v___y_1425_ = v___y_1384_;
v___y_1426_ = v___y_1385_;
v___y_1427_ = v___y_1386_;
v___y_1428_ = v___y_1387_;
v___y_1429_ = v___y_1388_;
v___y_1430_ = v___y_1389_;
v___y_1431_ = v___y_1390_;
v___y_1432_ = v___y_1391_;
v___y_1433_ = v___y_1392_;
goto v___jp_1423_;
}
else
{
lean_object* v___x_1439_; lean_object* v___x_1440_; uint8_t v___x_1441_; 
v___x_1439_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2));
v___x_1440_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5, &l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5);
v___x_1441_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1399_, v_options_1396_, v___x_1440_);
if (v___x_1441_ == 0)
{
v___y_1424_ = v___y_1383_;
v___y_1425_ = v___y_1384_;
v___y_1426_ = v___y_1385_;
v___y_1427_ = v___y_1386_;
v___y_1428_ = v___y_1387_;
v___y_1429_ = v___y_1388_;
v___y_1430_ = v___y_1389_;
v___y_1431_ = v___y_1390_;
v___y_1432_ = v___y_1391_;
v___y_1433_ = v___y_1392_;
goto v___jp_1423_;
}
else
{
lean_object* v_prop_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; 
v_prop_1442_ = lean_ctor_get(v_head_1397_, 1);
v___x_1443_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__7, &l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__7_once, _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__7);
lean_inc_ref(v_prop_1442_);
v___x_1444_ = l_Lean_indentExpr(v_prop_1442_);
v___x_1445_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1445_, 0, v___x_1443_);
lean_ctor_set(v___x_1445_, 1, v___x_1444_);
v___x_1446_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(v___x_1439_, v___x_1445_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_);
if (lean_ptr_tag(v___x_1446_) == 0)
{
lean_dec_ref_known(v___x_1446_, 1);
v___y_1424_ = v___y_1383_;
v___y_1425_ = v___y_1384_;
v___y_1426_ = v___y_1385_;
v___y_1427_ = v___y_1386_;
v___y_1428_ = v___y_1387_;
v___y_1429_ = v___y_1388_;
v___y_1430_ = v___y_1389_;
v___y_1431_ = v___y_1390_;
v___y_1432_ = v___y_1391_;
v___y_1433_ = v___y_1392_;
goto v___jp_1423_;
}
else
{
lean_dec(v_generation_1380_);
return v___x_1446_;
}
}
}
v___jp_1402_:
{
lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; 
v___x_1417_ = lean_box(6);
v___x_1418_ = lean_box(1);
v___x_1419_ = l_Lean_Meta_Grind_addNewRawFact___redArg(v___y_1406_, v___y_1414_, v___y_1416_, v___x_1417_, v___x_1418_, v___y_1410_, v___y_1415_, v___y_1411_, v___y_1408_, v___y_1413_, v___y_1403_);
if (lean_ptr_tag(v___x_1419_) == 0)
{
lean_object* v___x_1420_; lean_object* v___x_1421_; 
lean_dec_ref_known(v___x_1419_, 1);
v___x_1420_ = l_Lean_Meta_Grind_Relevance_getRelevantKeys(v___y_1409_);
lean_dec_ref(v___y_1409_);
lean_inc(v_generation_1380_);
v___x_1421_ = l_Lean_Meta_Grind_Relevance_registerKeys(v___x_1420_, v_generation_1380_, v___y_1410_, v___y_1404_, v___y_1415_, v___y_1412_, v___y_1407_, v___y_1405_, v___y_1411_, v___y_1408_, v___y_1413_, v___y_1403_);
lean_dec_ref(v___x_1420_);
if (lean_ptr_tag(v___x_1421_) == 0)
{
lean_dec_ref_known(v___x_1421_, 1);
v_as_x27_1381_ = v_tail_1398_;
v_b_1382_ = v___x_1401_;
goto _start;
}
else
{
lean_dec(v_generation_1380_);
return v___x_1421_;
}
}
else
{
lean_dec_ref(v___y_1409_);
lean_dec(v_generation_1380_);
return v___x_1419_;
}
}
v___jp_1423_:
{
lean_object* v_proof_1434_; lean_object* v_prop_1435_; lean_object* v_generation_1436_; lean_object* v_atoms_1437_; uint8_t v___x_1438_; 
v_proof_1434_ = lean_ctor_get(v_head_1397_, 0);
v_prop_1435_ = lean_ctor_get(v_head_1397_, 1);
v_generation_1436_ = lean_ctor_get(v_head_1397_, 2);
v_atoms_1437_ = lean_ctor_get(v_head_1397_, 3);
v___x_1438_ = lean_nat_dec_le(v_generation_1380_, v_generation_1436_);
if (v___x_1438_ == 0)
{
lean_inc(v_generation_1380_);
lean_inc_ref(v_prop_1435_);
lean_inc_ref(v_atoms_1437_);
lean_inc_ref(v_proof_1434_);
v___y_1403_ = v___y_1433_;
v___y_1404_ = v___y_1425_;
v___y_1405_ = v___y_1429_;
v___y_1406_ = v_proof_1434_;
v___y_1407_ = v___y_1428_;
v___y_1408_ = v___y_1431_;
v___y_1409_ = v_atoms_1437_;
v___y_1410_ = v___y_1424_;
v___y_1411_ = v___y_1430_;
v___y_1412_ = v___y_1427_;
v___y_1413_ = v___y_1432_;
v___y_1414_ = v_prop_1435_;
v___y_1415_ = v___y_1426_;
v___y_1416_ = v_generation_1380_;
goto v___jp_1402_;
}
else
{
lean_inc(v_generation_1436_);
lean_inc_ref(v_prop_1435_);
lean_inc_ref(v_atoms_1437_);
lean_inc_ref(v_proof_1434_);
v___y_1403_ = v___y_1433_;
v___y_1404_ = v___y_1425_;
v___y_1405_ = v___y_1429_;
v___y_1406_ = v_proof_1434_;
v___y_1407_ = v___y_1428_;
v___y_1408_ = v___y_1431_;
v___y_1409_ = v_atoms_1437_;
v___y_1410_ = v___y_1424_;
v___y_1411_ = v___y_1430_;
v___y_1412_ = v___y_1427_;
v___y_1413_ = v___y_1432_;
v___y_1414_ = v_prop_1435_;
v___y_1415_ = v___y_1426_;
v___y_1416_ = v_generation_1436_;
goto v___jp_1402_;
}
}
}
else
{
lean_object* v___x_1394_; 
lean_dec(v_generation_1380_);
v___x_1394_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1394_, 0, v_b_1382_);
return v___x_1394_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___boxed(lean_object* v_generation_1447_, lean_object* v_as_x27_1448_, lean_object* v_b_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_, lean_object* v___y_1457_, lean_object* v___y_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_){
_start:
{
lean_object* v_res_1461_; 
v_res_1461_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg(v_generation_1447_, v_as_x27_1448_, v_b_1449_, v___y_1450_, v___y_1451_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_, v___y_1456_, v___y_1457_, v___y_1458_, v___y_1459_);
lean_dec(v___y_1459_);
lean_dec_ref(v___y_1458_);
lean_dec(v___y_1457_);
lean_dec_ref(v___y_1456_);
lean_dec(v___y_1455_);
lean_dec_ref(v___y_1454_);
lean_dec(v___y_1453_);
lean_dec_ref(v___y_1452_);
lean_dec(v___y_1451_);
lean_dec(v___y_1450_);
lean_dec(v_as_x27_1448_);
return v_res_1461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Relevance_registerKeys___boxed(lean_object* v_keys_1462_, lean_object* v_generation_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_, lean_object* v_a_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_, lean_object* v_a_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_){
_start:
{
lean_object* v_res_1475_; 
v_res_1475_ = l_Lean_Meta_Grind_Relevance_registerKeys(v_keys_1462_, v_generation_1463_, v_a_1464_, v_a_1465_, v_a_1466_, v_a_1467_, v_a_1468_, v_a_1469_, v_a_1470_, v_a_1471_, v_a_1472_, v_a_1473_);
lean_dec(v_a_1473_);
lean_dec_ref(v_a_1472_);
lean_dec(v_a_1471_);
lean_dec_ref(v_a_1470_);
lean_dec(v_a_1469_);
lean_dec_ref(v_a_1468_);
lean_dec(v_a_1467_);
lean_dec_ref(v_a_1466_);
lean_dec(v_a_1465_);
lean_dec(v_a_1464_);
lean_dec_ref(v_keys_1462_);
return v_res_1475_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0(lean_object* v_00_u03b2_1476_, lean_object* v_x_1477_, lean_object* v_x_1478_, lean_object* v_x_1479_){
_start:
{
lean_object* v___x_1480_; 
v___x_1480_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0___redArg(v_x_1477_, v_x_1478_, v_x_1479_);
return v___x_1480_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4(lean_object* v_cls_1481_, lean_object* v_msg_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_){
_start:
{
lean_object* v___x_1494_; 
v___x_1494_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(v_cls_1481_, v_msg_1482_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_);
return v___x_1494_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___boxed(lean_object* v_cls_1495_, lean_object* v_msg_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_){
_start:
{
lean_object* v_res_1508_; 
v_res_1508_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4(v_cls_1495_, v_msg_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_);
lean_dec(v___y_1506_);
lean_dec_ref(v___y_1505_);
lean_dec(v___y_1504_);
lean_dec_ref(v___y_1503_);
lean_dec(v___y_1502_);
lean_dec_ref(v___y_1501_);
lean_dec(v___y_1500_);
lean_dec_ref(v___y_1499_);
lean_dec(v___y_1498_);
lean_dec(v___y_1497_);
return v_res_1508_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5(lean_object* v_generation_1509_, lean_object* v_as_1510_, lean_object* v_as_x27_1511_, lean_object* v_b_1512_, lean_object* v_a_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_){
_start:
{
lean_object* v___x_1525_; 
v___x_1525_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg(v_generation_1509_, v_as_x27_1511_, v_b_1512_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_);
return v___x_1525_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___boxed(lean_object* v_generation_1526_, lean_object* v_as_1527_, lean_object* v_as_x27_1528_, lean_object* v_b_1529_, lean_object* v_a_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_){
_start:
{
lean_object* v_res_1542_; 
v_res_1542_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5(v_generation_1526_, v_as_1527_, v_as_x27_1528_, v_b_1529_, v_a_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_);
lean_dec(v___y_1540_);
lean_dec_ref(v___y_1539_);
lean_dec(v___y_1538_);
lean_dec_ref(v___y_1537_);
lean_dec(v___y_1536_);
lean_dec_ref(v___y_1535_);
lean_dec(v___y_1534_);
lean_dec_ref(v___y_1533_);
lean_dec(v___y_1532_);
lean_dec(v___y_1531_);
lean_dec(v_as_x27_1528_);
lean_dec(v_as_1527_);
return v_res_1542_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0(lean_object* v_00_u03b2_1543_, lean_object* v_x_1544_, size_t v_x_1545_, size_t v_x_1546_, lean_object* v_x_1547_, lean_object* v_x_1548_){
_start:
{
lean_object* v___x_1549_; 
v___x_1549_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___redArg(v_x_1544_, v_x_1545_, v_x_1546_, v_x_1547_, v_x_1548_);
return v___x_1549_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1550_, lean_object* v_x_1551_, lean_object* v_x_1552_, lean_object* v_x_1553_, lean_object* v_x_1554_, lean_object* v_x_1555_){
_start:
{
size_t v_x_30298__boxed_1556_; size_t v_x_30299__boxed_1557_; lean_object* v_res_1558_; 
v_x_30298__boxed_1556_ = lean_unbox_usize(v_x_1552_);
lean_dec(v_x_1552_);
v_x_30299__boxed_1557_ = lean_unbox_usize(v_x_1553_);
lean_dec(v_x_1553_);
v_res_1558_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0(v_00_u03b2_1550_, v_x_1551_, v_x_30298__boxed_1556_, v_x_30299__boxed_1557_, v_x_1554_, v_x_1555_);
return v_res_1558_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1559_, lean_object* v_n_1560_, lean_object* v_k_1561_, lean_object* v_v_1562_){
_start:
{
lean_object* v___x_1563_; 
v___x_1563_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1___redArg(v_n_1560_, v_k_1561_, v_v_1562_);
return v___x_1563_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1564_, size_t v_depth_1565_, lean_object* v_keys_1566_, lean_object* v_vals_1567_, lean_object* v_heq_1568_, lean_object* v_i_1569_, lean_object* v_entries_1570_){
_start:
{
lean_object* v___x_1571_; 
v___x_1571_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___redArg(v_depth_1565_, v_keys_1566_, v_vals_1567_, v_i_1569_, v_entries_1570_);
return v___x_1571_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1572_, lean_object* v_depth_1573_, lean_object* v_keys_1574_, lean_object* v_vals_1575_, lean_object* v_heq_1576_, lean_object* v_i_1577_, lean_object* v_entries_1578_){
_start:
{
size_t v_depth_boxed_1579_; lean_object* v_res_1580_; 
v_depth_boxed_1579_ = lean_unbox_usize(v_depth_1573_);
lean_dec(v_depth_1573_);
v_res_1580_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__2(v_00_u03b2_1572_, v_depth_boxed_1579_, v_keys_1574_, v_vals_1575_, v_heq_1576_, v_i_1577_, v_entries_1578_);
lean_dec_ref(v_vals_1575_);
lean_dec_ref(v_keys_1574_);
return v_res_1580_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1_spec__10(lean_object* v_00_u03b2_1581_, lean_object* v_x_1582_, lean_object* v_x_1583_, lean_object* v_x_1584_, lean_object* v_x_1585_){
_start:
{
lean_object* v___x_1586_; 
v___x_1586_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__0_spec__0_spec__1_spec__10___redArg(v_x_1582_, v_x_1583_, v_x_1584_, v_x_1585_);
return v___x_1586_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(lean_object* v_e_1587_, lean_object* v___y_1588_){
_start:
{
uint8_t v___x_1590_; 
v___x_1590_ = l_Lean_Expr_hasMVar(v_e_1587_);
if (v___x_1590_ == 0)
{
lean_object* v___x_1591_; 
v___x_1591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1591_, 0, v_e_1587_);
return v___x_1591_;
}
else
{
lean_object* v___x_1592_; lean_object* v_mctx_1593_; lean_object* v___x_1594_; lean_object* v_fst_1595_; lean_object* v_snd_1596_; lean_object* v___x_1597_; lean_object* v_cache_1598_; lean_object* v_zetaDeltaFVarIds_1599_; lean_object* v_postponed_1600_; lean_object* v_diag_1601_; lean_object* v___x_1603_; uint8_t v_isShared_1604_; uint8_t v_isSharedCheck_1610_; 
v___x_1592_ = lean_st_ref_get(v___y_1588_);
v_mctx_1593_ = lean_ctor_get(v___x_1592_, 0);
lean_inc_ref(v_mctx_1593_);
lean_dec(v___x_1592_);
v___x_1594_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1587_, v_mctx_1593_);
v_fst_1595_ = lean_ctor_get(v___x_1594_, 0);
lean_inc(v_fst_1595_);
v_snd_1596_ = lean_ctor_get(v___x_1594_, 1);
lean_inc(v_snd_1596_);
lean_dec_ref(v___x_1594_);
v___x_1597_ = lean_st_ref_take(v___y_1588_);
v_cache_1598_ = lean_ctor_get(v___x_1597_, 1);
v_zetaDeltaFVarIds_1599_ = lean_ctor_get(v___x_1597_, 2);
v_postponed_1600_ = lean_ctor_get(v___x_1597_, 3);
v_diag_1601_ = lean_ctor_get(v___x_1597_, 4);
v_isSharedCheck_1610_ = !lean_is_exclusive(v___x_1597_);
if (v_isSharedCheck_1610_ == 0)
{
lean_object* v_unused_1611_; 
v_unused_1611_ = lean_ctor_get(v___x_1597_, 0);
lean_dec(v_unused_1611_);
v___x_1603_ = v___x_1597_;
v_isShared_1604_ = v_isSharedCheck_1610_;
goto v_resetjp_1602_;
}
else
{
lean_inc(v_diag_1601_);
lean_inc(v_postponed_1600_);
lean_inc(v_zetaDeltaFVarIds_1599_);
lean_inc(v_cache_1598_);
lean_dec(v___x_1597_);
v___x_1603_ = lean_box(0);
v_isShared_1604_ = v_isSharedCheck_1610_;
goto v_resetjp_1602_;
}
v_resetjp_1602_:
{
lean_object* v___x_1606_; 
if (v_isShared_1604_ == 0)
{
lean_ctor_set(v___x_1603_, 0, v_snd_1596_);
v___x_1606_ = v___x_1603_;
goto v_reusejp_1605_;
}
else
{
lean_object* v_reuseFailAlloc_1609_; 
v_reuseFailAlloc_1609_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1609_, 0, v_snd_1596_);
lean_ctor_set(v_reuseFailAlloc_1609_, 1, v_cache_1598_);
lean_ctor_set(v_reuseFailAlloc_1609_, 2, v_zetaDeltaFVarIds_1599_);
lean_ctor_set(v_reuseFailAlloc_1609_, 3, v_postponed_1600_);
lean_ctor_set(v_reuseFailAlloc_1609_, 4, v_diag_1601_);
v___x_1606_ = v_reuseFailAlloc_1609_;
goto v_reusejp_1605_;
}
v_reusejp_1605_:
{
lean_object* v___x_1607_; lean_object* v___x_1608_; 
v___x_1607_ = lean_st_ref_put(v___y_1588_, v___x_1606_);
v___x_1608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1608_, 0, v_fst_1595_);
return v___x_1608_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg___boxed(lean_object* v_e_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_){
_start:
{
lean_object* v_res_1615_; 
v_res_1615_ = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(v_e_1612_, v___y_1613_);
lean_dec(v___y_1613_);
return v_res_1615_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0(lean_object* v_e_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_){
_start:
{
lean_object* v___x_1628_; 
v___x_1628_ = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(v_e_1616_, v___y_1624_);
return v___x_1628_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___boxed(lean_object* v_e_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_){
_start:
{
lean_object* v_res_1641_; 
v_res_1641_ = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0(v_e_1629_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_);
lean_dec(v___y_1639_);
lean_dec_ref(v___y_1638_);
lean_dec(v___y_1637_);
lean_dec_ref(v___y_1636_);
lean_dec(v___y_1635_);
lean_dec_ref(v___y_1634_);
lean_dec(v___y_1633_);
lean_dec_ref(v___y_1632_);
lean_dec(v___y_1631_);
lean_dec(v___y_1630_);
return v_res_1641_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkIrrelevant_x3f(lean_object* v_prop_1642_, lean_object* v_generation_1643_, lean_object* v_a_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_, lean_object* v_a_1651_, lean_object* v_a_1652_, lean_object* v_a_1653_){
_start:
{
uint8_t v_filterFacts_1655_; 
v_filterFacts_1655_ = lean_ctor_get_uint8(v_a_1646_, sizeof(void*)*13);
if (v_filterFacts_1655_ == 0)
{
lean_object* v___x_1656_; lean_object* v___x_1657_; 
lean_dec(v_generation_1643_);
lean_dec_ref(v_prop_1642_);
v___x_1656_ = lean_box(0);
v___x_1657_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1657_, 0, v___x_1656_);
return v___x_1657_;
}
else
{
lean_object* v___x_1658_; lean_object* v_a_1659_; lean_object* v___x_1661_; uint8_t v_isShared_1662_; uint8_t v_isSharedCheck_1706_; 
v___x_1658_ = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(v_prop_1642_, v_a_1651_);
v_a_1659_ = lean_ctor_get(v___x_1658_, 0);
v_isSharedCheck_1706_ = !lean_is_exclusive(v___x_1658_);
if (v_isSharedCheck_1706_ == 0)
{
v___x_1661_ = v___x_1658_;
v_isShared_1662_ = v_isSharedCheck_1706_;
goto v_resetjp_1660_;
}
else
{
lean_inc(v_a_1659_);
lean_dec(v___x_1658_);
v___x_1661_ = lean_box(0);
v_isShared_1662_ = v_isSharedCheck_1706_;
goto v_resetjp_1660_;
}
v_resetjp_1660_:
{
lean_object* v___x_1663_; 
v___x_1663_ = l_Lean_Meta_Grind_Relevance_checkFact(v_a_1659_, v_a_1644_, v_a_1645_, v_a_1646_, v_a_1647_, v_a_1648_, v_a_1649_, v_a_1650_, v_a_1651_, v_a_1652_, v_a_1653_);
if (lean_ptr_tag(v___x_1663_) == 0)
{
lean_object* v_a_1664_; lean_object* v___x_1666_; uint8_t v_isShared_1667_; uint8_t v_isSharedCheck_1697_; 
v_a_1664_ = lean_ctor_get(v___x_1663_, 0);
v_isSharedCheck_1697_ = !lean_is_exclusive(v___x_1663_);
if (v_isSharedCheck_1697_ == 0)
{
v___x_1666_ = v___x_1663_;
v_isShared_1667_ = v_isSharedCheck_1697_;
goto v_resetjp_1665_;
}
else
{
lean_inc(v_a_1664_);
lean_dec(v___x_1663_);
v___x_1666_ = lean_box(0);
v_isShared_1667_ = v_isSharedCheck_1697_;
goto v_resetjp_1665_;
}
v_resetjp_1665_:
{
lean_object* v_fst_1668_; uint8_t v___x_1669_; 
v_fst_1668_ = lean_ctor_get(v_a_1664_, 0);
v___x_1669_ = lean_unbox(v_fst_1668_);
if (v___x_1669_ == 0)
{
lean_object* v_snd_1670_; lean_object* v___x_1672_; 
lean_dec(v_generation_1643_);
v_snd_1670_ = lean_ctor_get(v_a_1664_, 1);
lean_inc(v_snd_1670_);
lean_dec(v_a_1664_);
if (v_isShared_1662_ == 0)
{
lean_ctor_set_tag(v___x_1661_, 1);
lean_ctor_set(v___x_1661_, 0, v_snd_1670_);
v___x_1672_ = v___x_1661_;
goto v_reusejp_1671_;
}
else
{
lean_object* v_reuseFailAlloc_1676_; 
v_reuseFailAlloc_1676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1676_, 0, v_snd_1670_);
v___x_1672_ = v_reuseFailAlloc_1676_;
goto v_reusejp_1671_;
}
v_reusejp_1671_:
{
lean_object* v___x_1674_; 
if (v_isShared_1667_ == 0)
{
lean_ctor_set(v___x_1666_, 0, v___x_1672_);
v___x_1674_ = v___x_1666_;
goto v_reusejp_1673_;
}
else
{
lean_object* v_reuseFailAlloc_1675_; 
v_reuseFailAlloc_1675_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1675_, 0, v___x_1672_);
v___x_1674_ = v_reuseFailAlloc_1675_;
goto v_reusejp_1673_;
}
v_reusejp_1673_:
{
return v___x_1674_;
}
}
}
else
{
lean_object* v_snd_1677_; lean_object* v___x_1678_; lean_object* v___x_1679_; 
lean_del_object(v___x_1666_);
lean_del_object(v___x_1661_);
v_snd_1677_ = lean_ctor_get(v_a_1664_, 1);
lean_inc(v_snd_1677_);
lean_dec(v_a_1664_);
v___x_1678_ = l_Lean_Meta_Grind_Relevance_getRelevantKeys(v_snd_1677_);
lean_dec(v_snd_1677_);
v___x_1679_ = l_Lean_Meta_Grind_Relevance_registerKeys(v___x_1678_, v_generation_1643_, v_a_1644_, v_a_1645_, v_a_1646_, v_a_1647_, v_a_1648_, v_a_1649_, v_a_1650_, v_a_1651_, v_a_1652_, v_a_1653_);
lean_dec_ref(v___x_1678_);
if (lean_ptr_tag(v___x_1679_) == 0)
{
lean_object* v___x_1681_; uint8_t v_isShared_1682_; uint8_t v_isSharedCheck_1687_; 
v_isSharedCheck_1687_ = !lean_is_exclusive(v___x_1679_);
if (v_isSharedCheck_1687_ == 0)
{
lean_object* v_unused_1688_; 
v_unused_1688_ = lean_ctor_get(v___x_1679_, 0);
lean_dec(v_unused_1688_);
v___x_1681_ = v___x_1679_;
v_isShared_1682_ = v_isSharedCheck_1687_;
goto v_resetjp_1680_;
}
else
{
lean_dec(v___x_1679_);
v___x_1681_ = lean_box(0);
v_isShared_1682_ = v_isSharedCheck_1687_;
goto v_resetjp_1680_;
}
v_resetjp_1680_:
{
lean_object* v___x_1683_; lean_object* v___x_1685_; 
v___x_1683_ = lean_box(0);
if (v_isShared_1682_ == 0)
{
lean_ctor_set(v___x_1681_, 0, v___x_1683_);
v___x_1685_ = v___x_1681_;
goto v_reusejp_1684_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v___x_1683_);
v___x_1685_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1684_;
}
v_reusejp_1684_:
{
return v___x_1685_;
}
}
}
else
{
lean_object* v_a_1689_; lean_object* v___x_1691_; uint8_t v_isShared_1692_; uint8_t v_isSharedCheck_1696_; 
v_a_1689_ = lean_ctor_get(v___x_1679_, 0);
v_isSharedCheck_1696_ = !lean_is_exclusive(v___x_1679_);
if (v_isSharedCheck_1696_ == 0)
{
v___x_1691_ = v___x_1679_;
v_isShared_1692_ = v_isSharedCheck_1696_;
goto v_resetjp_1690_;
}
else
{
lean_inc(v_a_1689_);
lean_dec(v___x_1679_);
v___x_1691_ = lean_box(0);
v_isShared_1692_ = v_isSharedCheck_1696_;
goto v_resetjp_1690_;
}
v_resetjp_1690_:
{
lean_object* v___x_1694_; 
if (v_isShared_1692_ == 0)
{
v___x_1694_ = v___x_1691_;
goto v_reusejp_1693_;
}
else
{
lean_object* v_reuseFailAlloc_1695_; 
v_reuseFailAlloc_1695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1695_, 0, v_a_1689_);
v___x_1694_ = v_reuseFailAlloc_1695_;
goto v_reusejp_1693_;
}
v_reusejp_1693_:
{
return v___x_1694_;
}
}
}
}
}
}
else
{
lean_object* v_a_1698_; lean_object* v___x_1700_; uint8_t v_isShared_1701_; uint8_t v_isSharedCheck_1705_; 
lean_del_object(v___x_1661_);
lean_dec(v_generation_1643_);
v_a_1698_ = lean_ctor_get(v___x_1663_, 0);
v_isSharedCheck_1705_ = !lean_is_exclusive(v___x_1663_);
if (v_isSharedCheck_1705_ == 0)
{
v___x_1700_ = v___x_1663_;
v_isShared_1701_ = v_isSharedCheck_1705_;
goto v_resetjp_1699_;
}
else
{
lean_inc(v_a_1698_);
lean_dec(v___x_1663_);
v___x_1700_ = lean_box(0);
v_isShared_1701_ = v_isSharedCheck_1705_;
goto v_resetjp_1699_;
}
v_resetjp_1699_:
{
lean_object* v___x_1703_; 
if (v_isShared_1701_ == 0)
{
v___x_1703_ = v___x_1700_;
goto v_reusejp_1702_;
}
else
{
lean_object* v_reuseFailAlloc_1704_; 
v_reuseFailAlloc_1704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1704_, 0, v_a_1698_);
v___x_1703_ = v_reuseFailAlloc_1704_;
goto v_reusejp_1702_;
}
v_reusejp_1702_:
{
return v___x_1703_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkIrrelevant_x3f___boxed(lean_object* v_prop_1707_, lean_object* v_generation_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_, lean_object* v_a_1712_, lean_object* v_a_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_){
_start:
{
lean_object* v_res_1720_; 
v_res_1720_ = l_Lean_Meta_Grind_checkIrrelevant_x3f(v_prop_1707_, v_generation_1708_, v_a_1709_, v_a_1710_, v_a_1711_, v_a_1712_, v_a_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_, v_a_1718_);
lean_dec(v_a_1718_);
lean_dec_ref(v_a_1717_);
lean_dec(v_a_1716_);
lean_dec_ref(v_a_1715_);
lean_dec(v_a_1714_);
lean_dec_ref(v_a_1713_);
lean_dec(v_a_1712_);
lean_dec_ref(v_a_1711_);
lean_dec(v_a_1710_);
lean_dec(v_a_1709_);
return v_res_1720_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_skipFact___redArg___closed__1(void){
_start:
{
lean_object* v___x_1722_; lean_object* v___x_1723_; 
v___x_1722_ = ((lean_object*)(l_Lean_Meta_Grind_skipFact___redArg___closed__0));
v___x_1723_ = l_Lean_stringToMessageData(v___x_1722_);
return v___x_1723_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact___redArg(lean_object* v_proof_1724_, lean_object* v_prop_1725_, lean_object* v_atoms_1726_, lean_object* v_generation_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_, lean_object* v_a_1730_, lean_object* v_a_1731_, lean_object* v_a_1732_){
_start:
{
lean_object* v___y_1735_; lean_object* v_toCold_1794_; lean_object* v_options_1795_; uint8_t v_hasTrace_1796_; 
v_toCold_1794_ = lean_ctor_get(v_a_1731_, 0);
v_options_1795_ = lean_ctor_get(v_toCold_1794_, 2);
v_hasTrace_1796_ = lean_ctor_get_uint8(v_options_1795_, sizeof(void*)*1);
if (v_hasTrace_1796_ == 0)
{
v___y_1735_ = v_a_1728_;
goto v___jp_1734_;
}
else
{
lean_object* v_inheritedTraceOptions_1797_; lean_object* v_cls_1798_; lean_object* v___x_1799_; uint8_t v___x_1800_; 
v_inheritedTraceOptions_1797_ = lean_ctor_get(v_toCold_1794_, 11);
v_cls_1798_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2));
v___x_1799_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5, &l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__5);
v___x_1800_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1797_, v_options_1795_, v___x_1799_);
if (v___x_1800_ == 0)
{
v___y_1735_ = v_a_1728_;
goto v___jp_1734_;
}
else
{
lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; lean_object* v___x_1804_; 
v___x_1801_ = lean_obj_once(&l_Lean_Meta_Grind_skipFact___redArg___closed__1, &l_Lean_Meta_Grind_skipFact___redArg___closed__1_once, _init_l_Lean_Meta_Grind_skipFact___redArg___closed__1);
lean_inc_ref(v_prop_1725_);
v___x_1802_ = l_Lean_indentExpr(v_prop_1725_);
v___x_1803_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1803_, 0, v___x_1801_);
lean_ctor_set(v___x_1803_, 1, v___x_1802_);
v___x_1804_ = l_Lean_addTrace___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__4___redArg(v_cls_1798_, v___x_1803_, v_a_1729_, v_a_1730_, v_a_1731_, v_a_1732_);
if (lean_ptr_tag(v___x_1804_) == 0)
{
lean_dec_ref_known(v___x_1804_, 1);
v___y_1735_ = v_a_1728_;
goto v___jp_1734_;
}
else
{
lean_dec(v_generation_1727_);
lean_dec_ref(v_atoms_1726_);
lean_dec_ref(v_prop_1725_);
lean_dec_ref(v_proof_1724_);
return v___x_1804_;
}
}
}
v___jp_1734_:
{
lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v_toGoalState_1738_; lean_object* v_relevance_1739_; lean_object* v_mvarId_1740_; lean_object* v___x_1742_; uint8_t v_isShared_1743_; uint8_t v_isSharedCheck_1792_; 
v___x_1736_ = l_Lean_Meta_Grind_Relevance_getSkippedKeys(v_atoms_1726_);
v___x_1737_ = lean_st_ref_take(v___y_1735_);
v_toGoalState_1738_ = lean_ctor_get(v___x_1737_, 0);
lean_inc_ref(v_toGoalState_1738_);
v_relevance_1739_ = lean_ctor_get(v_toGoalState_1738_, 21);
lean_inc_ref(v_relevance_1739_);
v_mvarId_1740_ = lean_ctor_get(v___x_1737_, 1);
v_isSharedCheck_1792_ = !lean_is_exclusive(v___x_1737_);
if (v_isSharedCheck_1792_ == 0)
{
lean_object* v_unused_1793_; 
v_unused_1793_ = lean_ctor_get(v___x_1737_, 0);
lean_dec(v_unused_1793_);
v___x_1742_ = v___x_1737_;
v_isShared_1743_ = v_isSharedCheck_1792_;
goto v_resetjp_1741_;
}
else
{
lean_inc(v_mvarId_1740_);
lean_dec(v___x_1737_);
v___x_1742_ = lean_box(0);
v_isShared_1743_ = v_isSharedCheck_1792_;
goto v_resetjp_1741_;
}
v_resetjp_1741_:
{
lean_object* v_nextDeclIdx_1744_; lean_object* v_enodeMap_1745_; lean_object* v_exprs_1746_; lean_object* v_parents_1747_; lean_object* v_congrTable_1748_; lean_object* v_appMap_1749_; lean_object* v_indicesFound_1750_; lean_object* v_toProcess_1751_; lean_object* v_internalizing_1752_; uint8_t v_inconsistent_1753_; lean_object* v_nextIdx_1754_; lean_object* v_newRawFacts_1755_; lean_object* v_facts_1756_; lean_object* v_extThms_1757_; lean_object* v_numExtInstances_1758_; lean_object* v_ematch_1759_; lean_object* v_inj_1760_; lean_object* v_split_1761_; lean_object* v_clean_1762_; lean_object* v_sstates_1763_; lean_object* v_goalStack_1764_; uint64_t v_introBase_1765_; lean_object* v_numIntros_1766_; lean_object* v___x_1768_; uint8_t v_isShared_1769_; uint8_t v_isSharedCheck_1790_; 
v_nextDeclIdx_1744_ = lean_ctor_get(v_toGoalState_1738_, 0);
v_enodeMap_1745_ = lean_ctor_get(v_toGoalState_1738_, 1);
v_exprs_1746_ = lean_ctor_get(v_toGoalState_1738_, 2);
v_parents_1747_ = lean_ctor_get(v_toGoalState_1738_, 3);
v_congrTable_1748_ = lean_ctor_get(v_toGoalState_1738_, 4);
v_appMap_1749_ = lean_ctor_get(v_toGoalState_1738_, 5);
v_indicesFound_1750_ = lean_ctor_get(v_toGoalState_1738_, 6);
v_toProcess_1751_ = lean_ctor_get(v_toGoalState_1738_, 7);
v_internalizing_1752_ = lean_ctor_get(v_toGoalState_1738_, 8);
v_inconsistent_1753_ = lean_ctor_get_uint8(v_toGoalState_1738_, sizeof(void*)*22 + 8);
v_nextIdx_1754_ = lean_ctor_get(v_toGoalState_1738_, 9);
v_newRawFacts_1755_ = lean_ctor_get(v_toGoalState_1738_, 10);
v_facts_1756_ = lean_ctor_get(v_toGoalState_1738_, 11);
v_extThms_1757_ = lean_ctor_get(v_toGoalState_1738_, 12);
v_numExtInstances_1758_ = lean_ctor_get(v_toGoalState_1738_, 13);
v_ematch_1759_ = lean_ctor_get(v_toGoalState_1738_, 14);
v_inj_1760_ = lean_ctor_get(v_toGoalState_1738_, 15);
v_split_1761_ = lean_ctor_get(v_toGoalState_1738_, 16);
v_clean_1762_ = lean_ctor_get(v_toGoalState_1738_, 17);
v_sstates_1763_ = lean_ctor_get(v_toGoalState_1738_, 18);
v_goalStack_1764_ = lean_ctor_get(v_toGoalState_1738_, 19);
v_introBase_1765_ = lean_ctor_get_uint64(v_toGoalState_1738_, sizeof(void*)*22);
v_numIntros_1766_ = lean_ctor_get(v_toGoalState_1738_, 20);
v_isSharedCheck_1790_ = !lean_is_exclusive(v_toGoalState_1738_);
if (v_isSharedCheck_1790_ == 0)
{
lean_object* v_unused_1791_; 
v_unused_1791_ = lean_ctor_get(v_toGoalState_1738_, 21);
lean_dec(v_unused_1791_);
v___x_1768_ = v_toGoalState_1738_;
v_isShared_1769_ = v_isSharedCheck_1790_;
goto v_resetjp_1767_;
}
else
{
lean_inc(v_numIntros_1766_);
lean_inc(v_goalStack_1764_);
lean_inc(v_sstates_1763_);
lean_inc(v_clean_1762_);
lean_inc(v_split_1761_);
lean_inc(v_inj_1760_);
lean_inc(v_ematch_1759_);
lean_inc(v_numExtInstances_1758_);
lean_inc(v_extThms_1757_);
lean_inc(v_facts_1756_);
lean_inc(v_newRawFacts_1755_);
lean_inc(v_nextIdx_1754_);
lean_inc(v_internalizing_1752_);
lean_inc(v_toProcess_1751_);
lean_inc(v_indicesFound_1750_);
lean_inc(v_appMap_1749_);
lean_inc(v_congrTable_1748_);
lean_inc(v_parents_1747_);
lean_inc(v_exprs_1746_);
lean_inc(v_enodeMap_1745_);
lean_inc(v_nextDeclIdx_1744_);
lean_dec(v_toGoalState_1738_);
v___x_1768_ = lean_box(0);
v_isShared_1769_ = v_isSharedCheck_1790_;
goto v_resetjp_1767_;
}
v_resetjp_1767_:
{
lean_object* v_keys_1770_; lean_object* v_skipped_1771_; lean_object* v___x_1773_; uint8_t v_isShared_1774_; uint8_t v_isSharedCheck_1789_; 
v_keys_1770_ = lean_ctor_get(v_relevance_1739_, 0);
v_skipped_1771_ = lean_ctor_get(v_relevance_1739_, 1);
v_isSharedCheck_1789_ = !lean_is_exclusive(v_relevance_1739_);
if (v_isSharedCheck_1789_ == 0)
{
v___x_1773_ = v_relevance_1739_;
v_isShared_1774_ = v_isSharedCheck_1789_;
goto v_resetjp_1772_;
}
else
{
lean_inc(v_skipped_1771_);
lean_inc(v_keys_1770_);
lean_dec(v_relevance_1739_);
v___x_1773_ = lean_box(0);
v_isShared_1774_ = v_isSharedCheck_1789_;
goto v_resetjp_1772_;
}
v_resetjp_1772_:
{
lean_object* v___x_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1779_; 
v___x_1775_ = lean_box(0);
v___x_1776_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1776_, 0, v_proof_1724_);
lean_ctor_set(v___x_1776_, 1, v_prop_1725_);
lean_ctor_set(v___x_1776_, 2, v_generation_1727_);
lean_ctor_set(v___x_1776_, 3, v_atoms_1726_);
lean_ctor_set(v___x_1776_, 4, v___x_1736_);
v___x_1777_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1777_, 0, v___x_1776_);
lean_ctor_set(v___x_1777_, 1, v_skipped_1771_);
if (v_isShared_1774_ == 0)
{
lean_ctor_set(v___x_1773_, 1, v___x_1777_);
v___x_1779_ = v___x_1773_;
goto v_reusejp_1778_;
}
else
{
lean_object* v_reuseFailAlloc_1788_; 
v_reuseFailAlloc_1788_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1788_, 0, v_keys_1770_);
lean_ctor_set(v_reuseFailAlloc_1788_, 1, v___x_1777_);
v___x_1779_ = v_reuseFailAlloc_1788_;
goto v_reusejp_1778_;
}
v_reusejp_1778_:
{
lean_object* v___x_1781_; 
if (v_isShared_1769_ == 0)
{
lean_ctor_set(v___x_1768_, 21, v___x_1779_);
v___x_1781_ = v___x_1768_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1787_; 
v_reuseFailAlloc_1787_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_1787_, 0, v_nextDeclIdx_1744_);
lean_ctor_set(v_reuseFailAlloc_1787_, 1, v_enodeMap_1745_);
lean_ctor_set(v_reuseFailAlloc_1787_, 2, v_exprs_1746_);
lean_ctor_set(v_reuseFailAlloc_1787_, 3, v_parents_1747_);
lean_ctor_set(v_reuseFailAlloc_1787_, 4, v_congrTable_1748_);
lean_ctor_set(v_reuseFailAlloc_1787_, 5, v_appMap_1749_);
lean_ctor_set(v_reuseFailAlloc_1787_, 6, v_indicesFound_1750_);
lean_ctor_set(v_reuseFailAlloc_1787_, 7, v_toProcess_1751_);
lean_ctor_set(v_reuseFailAlloc_1787_, 8, v_internalizing_1752_);
lean_ctor_set(v_reuseFailAlloc_1787_, 9, v_nextIdx_1754_);
lean_ctor_set(v_reuseFailAlloc_1787_, 10, v_newRawFacts_1755_);
lean_ctor_set(v_reuseFailAlloc_1787_, 11, v_facts_1756_);
lean_ctor_set(v_reuseFailAlloc_1787_, 12, v_extThms_1757_);
lean_ctor_set(v_reuseFailAlloc_1787_, 13, v_numExtInstances_1758_);
lean_ctor_set(v_reuseFailAlloc_1787_, 14, v_ematch_1759_);
lean_ctor_set(v_reuseFailAlloc_1787_, 15, v_inj_1760_);
lean_ctor_set(v_reuseFailAlloc_1787_, 16, v_split_1761_);
lean_ctor_set(v_reuseFailAlloc_1787_, 17, v_clean_1762_);
lean_ctor_set(v_reuseFailAlloc_1787_, 18, v_sstates_1763_);
lean_ctor_set(v_reuseFailAlloc_1787_, 19, v_goalStack_1764_);
lean_ctor_set(v_reuseFailAlloc_1787_, 20, v_numIntros_1766_);
lean_ctor_set(v_reuseFailAlloc_1787_, 21, v___x_1779_);
lean_ctor_set_uint8(v_reuseFailAlloc_1787_, sizeof(void*)*22 + 8, v_inconsistent_1753_);
lean_ctor_set_uint64(v_reuseFailAlloc_1787_, sizeof(void*)*22, v_introBase_1765_);
v___x_1781_ = v_reuseFailAlloc_1787_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
lean_object* v___x_1783_; 
if (v_isShared_1743_ == 0)
{
lean_ctor_set(v___x_1742_, 0, v___x_1781_);
v___x_1783_ = v___x_1742_;
goto v_reusejp_1782_;
}
else
{
lean_object* v_reuseFailAlloc_1786_; 
v_reuseFailAlloc_1786_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1786_, 0, v___x_1781_);
lean_ctor_set(v_reuseFailAlloc_1786_, 1, v_mvarId_1740_);
v___x_1783_ = v_reuseFailAlloc_1786_;
goto v_reusejp_1782_;
}
v_reusejp_1782_:
{
lean_object* v___x_1784_; lean_object* v___x_1785_; 
v___x_1784_ = lean_st_ref_put(v___y_1735_, v___x_1783_);
v___x_1785_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1785_, 0, v___x_1775_);
return v___x_1785_;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact___redArg___boxed(lean_object* v_proof_1805_, lean_object* v_prop_1806_, lean_object* v_atoms_1807_, lean_object* v_generation_1808_, lean_object* v_a_1809_, lean_object* v_a_1810_, lean_object* v_a_1811_, lean_object* v_a_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_){
_start:
{
lean_object* v_res_1815_; 
v_res_1815_ = l_Lean_Meta_Grind_skipFact___redArg(v_proof_1805_, v_prop_1806_, v_atoms_1807_, v_generation_1808_, v_a_1809_, v_a_1810_, v_a_1811_, v_a_1812_, v_a_1813_);
lean_dec(v_a_1813_);
lean_dec_ref(v_a_1812_);
lean_dec(v_a_1811_);
lean_dec_ref(v_a_1810_);
lean_dec(v_a_1809_);
return v_res_1815_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact(lean_object* v_proof_1816_, lean_object* v_prop_1817_, lean_object* v_atoms_1818_, lean_object* v_generation_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_, lean_object* v_a_1828_, lean_object* v_a_1829_){
_start:
{
lean_object* v___x_1831_; 
v___x_1831_ = l_Lean_Meta_Grind_skipFact___redArg(v_proof_1816_, v_prop_1817_, v_atoms_1818_, v_generation_1819_, v_a_1820_, v_a_1826_, v_a_1827_, v_a_1828_, v_a_1829_);
return v___x_1831_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_skipFact___boxed(lean_object* v_proof_1832_, lean_object* v_prop_1833_, lean_object* v_atoms_1834_, lean_object* v_generation_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_, lean_object* v_a_1844_, lean_object* v_a_1845_, lean_object* v_a_1846_){
_start:
{
lean_object* v_res_1847_; 
v_res_1847_ = l_Lean_Meta_Grind_skipFact(v_proof_1832_, v_prop_1833_, v_atoms_1834_, v_generation_1835_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_, v_a_1841_, v_a_1842_, v_a_1843_, v_a_1844_, v_a_1845_);
lean_dec(v_a_1845_);
lean_dec_ref(v_a_1844_);
lean_dec(v_a_1843_);
lean_dec_ref(v_a_1842_);
lean_dec(v_a_1841_);
lean_dec_ref(v_a_1840_);
lean_dec(v_a_1839_);
lean_dec_ref(v_a_1838_);
lean_dec(v_a_1837_);
lean_dec(v_a_1836_);
return v_res_1847_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_filterFact(lean_object* v_prop_1848_, lean_object* v_proof_1849_, lean_object* v_generation_1850_, lean_object* v_a_1851_, lean_object* v_a_1852_, lean_object* v_a_1853_, lean_object* v_a_1854_, lean_object* v_a_1855_, lean_object* v_a_1856_, lean_object* v_a_1857_, lean_object* v_a_1858_, lean_object* v_a_1859_, lean_object* v_a_1860_){
_start:
{
lean_object* v___x_1862_; 
lean_inc(v_generation_1850_);
lean_inc_ref(v_prop_1848_);
v___x_1862_ = l_Lean_Meta_Grind_checkIrrelevant_x3f(v_prop_1848_, v_generation_1850_, v_a_1851_, v_a_1852_, v_a_1853_, v_a_1854_, v_a_1855_, v_a_1856_, v_a_1857_, v_a_1858_, v_a_1859_, v_a_1860_);
if (lean_ptr_tag(v___x_1862_) == 0)
{
lean_object* v_a_1863_; lean_object* v___x_1865_; uint8_t v_isShared_1866_; uint8_t v_isSharedCheck_1892_; 
v_a_1863_ = lean_ctor_get(v___x_1862_, 0);
v_isSharedCheck_1892_ = !lean_is_exclusive(v___x_1862_);
if (v_isSharedCheck_1892_ == 0)
{
v___x_1865_ = v___x_1862_;
v_isShared_1866_ = v_isSharedCheck_1892_;
goto v_resetjp_1864_;
}
else
{
lean_inc(v_a_1863_);
lean_dec(v___x_1862_);
v___x_1865_ = lean_box(0);
v_isShared_1866_ = v_isSharedCheck_1892_;
goto v_resetjp_1864_;
}
v_resetjp_1864_:
{
if (lean_obj_tag(v_a_1863_) == 1)
{
lean_object* v_val_1867_; lean_object* v___x_1868_; 
lean_del_object(v___x_1865_);
v_val_1867_ = lean_ctor_get(v_a_1863_, 0);
lean_inc(v_val_1867_);
lean_dec_ref_known(v_a_1863_, 1);
v___x_1868_ = l_Lean_Meta_Grind_skipFact___redArg(v_proof_1849_, v_prop_1848_, v_val_1867_, v_generation_1850_, v_a_1851_, v_a_1857_, v_a_1858_, v_a_1859_, v_a_1860_);
if (lean_ptr_tag(v___x_1868_) == 0)
{
lean_object* v___x_1870_; uint8_t v_isShared_1871_; uint8_t v_isSharedCheck_1877_; 
v_isSharedCheck_1877_ = !lean_is_exclusive(v___x_1868_);
if (v_isSharedCheck_1877_ == 0)
{
lean_object* v_unused_1878_; 
v_unused_1878_ = lean_ctor_get(v___x_1868_, 0);
lean_dec(v_unused_1878_);
v___x_1870_ = v___x_1868_;
v_isShared_1871_ = v_isSharedCheck_1877_;
goto v_resetjp_1869_;
}
else
{
lean_dec(v___x_1868_);
v___x_1870_ = lean_box(0);
v_isShared_1871_ = v_isSharedCheck_1877_;
goto v_resetjp_1869_;
}
v_resetjp_1869_:
{
uint8_t v___x_1872_; lean_object* v___x_1873_; lean_object* v___x_1875_; 
v___x_1872_ = 0;
v___x_1873_ = lean_box(v___x_1872_);
if (v_isShared_1871_ == 0)
{
lean_ctor_set(v___x_1870_, 0, v___x_1873_);
v___x_1875_ = v___x_1870_;
goto v_reusejp_1874_;
}
else
{
lean_object* v_reuseFailAlloc_1876_; 
v_reuseFailAlloc_1876_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1876_, 0, v___x_1873_);
v___x_1875_ = v_reuseFailAlloc_1876_;
goto v_reusejp_1874_;
}
v_reusejp_1874_:
{
return v___x_1875_;
}
}
}
else
{
lean_object* v_a_1879_; lean_object* v___x_1881_; uint8_t v_isShared_1882_; uint8_t v_isSharedCheck_1886_; 
v_a_1879_ = lean_ctor_get(v___x_1868_, 0);
v_isSharedCheck_1886_ = !lean_is_exclusive(v___x_1868_);
if (v_isSharedCheck_1886_ == 0)
{
v___x_1881_ = v___x_1868_;
v_isShared_1882_ = v_isSharedCheck_1886_;
goto v_resetjp_1880_;
}
else
{
lean_inc(v_a_1879_);
lean_dec(v___x_1868_);
v___x_1881_ = lean_box(0);
v_isShared_1882_ = v_isSharedCheck_1886_;
goto v_resetjp_1880_;
}
v_resetjp_1880_:
{
lean_object* v___x_1884_; 
if (v_isShared_1882_ == 0)
{
v___x_1884_ = v___x_1881_;
goto v_reusejp_1883_;
}
else
{
lean_object* v_reuseFailAlloc_1885_; 
v_reuseFailAlloc_1885_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1885_, 0, v_a_1879_);
v___x_1884_ = v_reuseFailAlloc_1885_;
goto v_reusejp_1883_;
}
v_reusejp_1883_:
{
return v___x_1884_;
}
}
}
}
else
{
uint8_t v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1890_; 
lean_dec(v_a_1863_);
lean_dec(v_generation_1850_);
lean_dec_ref(v_proof_1849_);
lean_dec_ref(v_prop_1848_);
v___x_1887_ = 1;
v___x_1888_ = lean_box(v___x_1887_);
if (v_isShared_1866_ == 0)
{
lean_ctor_set(v___x_1865_, 0, v___x_1888_);
v___x_1890_ = v___x_1865_;
goto v_reusejp_1889_;
}
else
{
lean_object* v_reuseFailAlloc_1891_; 
v_reuseFailAlloc_1891_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1891_, 0, v___x_1888_);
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
else
{
lean_object* v_a_1893_; lean_object* v___x_1895_; uint8_t v_isShared_1896_; uint8_t v_isSharedCheck_1900_; 
lean_dec(v_generation_1850_);
lean_dec_ref(v_proof_1849_);
lean_dec_ref(v_prop_1848_);
v_a_1893_ = lean_ctor_get(v___x_1862_, 0);
v_isSharedCheck_1900_ = !lean_is_exclusive(v___x_1862_);
if (v_isSharedCheck_1900_ == 0)
{
v___x_1895_ = v___x_1862_;
v_isShared_1896_ = v_isSharedCheck_1900_;
goto v_resetjp_1894_;
}
else
{
lean_inc(v_a_1893_);
lean_dec(v___x_1862_);
v___x_1895_ = lean_box(0);
v_isShared_1896_ = v_isSharedCheck_1900_;
goto v_resetjp_1894_;
}
v_resetjp_1894_:
{
lean_object* v___x_1898_; 
if (v_isShared_1896_ == 0)
{
v___x_1898_ = v___x_1895_;
goto v_reusejp_1897_;
}
else
{
lean_object* v_reuseFailAlloc_1899_; 
v_reuseFailAlloc_1899_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1899_, 0, v_a_1893_);
v___x_1898_ = v_reuseFailAlloc_1899_;
goto v_reusejp_1897_;
}
v_reusejp_1897_:
{
return v___x_1898_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_filterFact___boxed(lean_object* v_prop_1901_, lean_object* v_proof_1902_, lean_object* v_generation_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_, lean_object* v_a_1909_, lean_object* v_a_1910_, lean_object* v_a_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_){
_start:
{
lean_object* v_res_1915_; 
v_res_1915_ = l_Lean_Meta_Grind_filterFact(v_prop_1901_, v_proof_1902_, v_generation_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_, v_a_1910_, v_a_1911_, v_a_1912_, v_a_1913_);
lean_dec(v_a_1913_);
lean_dec_ref(v_a_1912_);
lean_dec(v_a_1911_);
lean_dec_ref(v_a_1910_);
lean_dec(v_a_1909_);
lean_dec_ref(v_a_1908_);
lean_dec(v_a_1907_);
lean_dec_ref(v_a_1906_);
lean_dec(v_a_1905_);
lean_dec(v_a_1904_);
return v_res_1915_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_registerRelevantFact(lean_object* v_prop_1916_, lean_object* v_generation_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_, lean_object* v_a_1924_, lean_object* v_a_1925_, lean_object* v_a_1926_, lean_object* v_a_1927_){
_start:
{
uint8_t v_filterFacts_1929_; 
v_filterFacts_1929_ = lean_ctor_get_uint8(v_a_1920_, sizeof(void*)*13);
if (v_filterFacts_1929_ == 0)
{
lean_object* v___x_1930_; lean_object* v___x_1931_; 
lean_dec(v_generation_1917_);
lean_dec_ref(v_prop_1916_);
v___x_1930_ = lean_box(0);
v___x_1931_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1931_, 0, v___x_1930_);
return v___x_1931_;
}
else
{
lean_object* v___x_1932_; lean_object* v_a_1933_; lean_object* v___x_1934_; 
v___x_1932_ = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_checkIrrelevant_x3f_spec__0___redArg(v_prop_1916_, v_a_1925_);
v_a_1933_ = lean_ctor_get(v___x_1932_, 0);
lean_inc(v_a_1933_);
lean_dec_ref(v___x_1932_);
v___x_1934_ = l_Lean_Meta_Grind_getConfig___redArg(v_a_1920_);
if (lean_ptr_tag(v___x_1934_) == 0)
{
lean_object* v_a_1935_; uint8_t v___y_1937_; lean_object* v_ematch_1942_; lean_object* v_genLocal_1943_; lean_object* v___x_1944_; uint8_t v___x_1945_; 
v_a_1935_ = lean_ctor_get(v___x_1934_, 0);
lean_inc(v_a_1935_);
lean_dec_ref_known(v___x_1934_, 1);
v_ematch_1942_ = lean_ctor_get(v_a_1935_, 2);
lean_inc(v_ematch_1942_);
v_genLocal_1943_ = lean_ctor_get(v_a_1935_, 4);
lean_inc(v_genLocal_1943_);
lean_dec(v_a_1935_);
v___x_1944_ = lean_unsigned_to_nat(0u);
v___x_1945_ = lean_nat_dec_lt(v___x_1944_, v_ematch_1942_);
lean_dec(v_ematch_1942_);
if (v___x_1945_ == 0)
{
lean_dec(v_genLocal_1943_);
v___y_1937_ = v___x_1945_;
goto v___jp_1936_;
}
else
{
uint8_t v___x_1946_; 
v___x_1946_ = lean_nat_dec_lt(v___x_1944_, v_genLocal_1943_);
lean_dec(v_genLocal_1943_);
v___y_1937_ = v___x_1946_;
goto v___jp_1936_;
}
v___jp_1936_:
{
lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; 
v___x_1938_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_Relevance_getEqFVarSides___closed__0));
v___x_1939_ = l_Lean_Meta_Grind_Relevance_collectAtoms(v_a_1933_, v___y_1937_, v___x_1938_);
v___x_1940_ = l_Lean_Meta_Grind_Relevance_getRelevantKeys(v___x_1939_);
lean_dec_ref(v___x_1939_);
v___x_1941_ = l_Lean_Meta_Grind_Relevance_registerKeys(v___x_1940_, v_generation_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_, v_a_1923_, v_a_1924_, v_a_1925_, v_a_1926_, v_a_1927_);
lean_dec_ref(v___x_1940_);
return v___x_1941_;
}
}
else
{
lean_object* v_a_1947_; lean_object* v___x_1949_; uint8_t v_isShared_1950_; uint8_t v_isSharedCheck_1954_; 
lean_dec(v_a_1933_);
lean_dec(v_generation_1917_);
v_a_1947_ = lean_ctor_get(v___x_1934_, 0);
v_isSharedCheck_1954_ = !lean_is_exclusive(v___x_1934_);
if (v_isSharedCheck_1954_ == 0)
{
v___x_1949_ = v___x_1934_;
v_isShared_1950_ = v_isSharedCheck_1954_;
goto v_resetjp_1948_;
}
else
{
lean_inc(v_a_1947_);
lean_dec(v___x_1934_);
v___x_1949_ = lean_box(0);
v_isShared_1950_ = v_isSharedCheck_1954_;
goto v_resetjp_1948_;
}
v_resetjp_1948_:
{
lean_object* v___x_1952_; 
if (v_isShared_1950_ == 0)
{
v___x_1952_ = v___x_1949_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v_a_1947_);
v___x_1952_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
return v___x_1952_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_registerRelevantFact___boxed(lean_object* v_prop_1955_, lean_object* v_generation_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_){
_start:
{
lean_object* v_res_1968_; 
v_res_1968_ = l_Lean_Meta_Grind_registerRelevantFact(v_prop_1955_, v_generation_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v_a_1966_);
lean_dec(v_a_1966_);
lean_dec_ref(v_a_1965_);
lean_dec(v_a_1964_);
lean_dec_ref(v_a_1963_);
lean_dec(v_a_1962_);
lean_dec_ref(v_a_1961_);
lean_dec(v_a_1960_);
lean_dec_ref(v_a_1959_);
lean_dec(v_a_1958_);
lean_dec(v_a_1957_);
return v_res_1968_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2026_; lean_object* v___x_2027_; lean_object* v___x_2028_; 
v___x_2026_ = lean_unsigned_to_nat(2530342220u);
v___x_2027_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__22_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_));
v___x_2028_ = l_Lean_Name_num___override(v___x_2027_, v___x_2026_);
return v___x_2028_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; 
v___x_2030_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__24_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_));
v___x_2031_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__23_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_);
v___x_2032_ = l_Lean_Name_str___override(v___x_2031_, v___x_2030_);
return v___x_2032_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; 
v___x_2034_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__26_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_));
v___x_2035_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__25_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_);
v___x_2036_ = l_Lean_Name_str___override(v___x_2035_, v___x_2034_);
return v___x_2036_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_(void){
_start:
{
lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; 
v___x_2037_ = lean_unsigned_to_nat(2u);
v___x_2038_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__27_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_);
v___x_2039_ = l_Lean_Name_num___override(v___x_2038_, v___x_2037_);
return v___x_2039_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_2041_; uint8_t v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; 
v___x_2041_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Relevance_registerKeys_spec__5___redArg___closed__2));
v___x_2042_ = 0;
v___x_2043_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_, &l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2__once, _init_l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn___closed__28_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_);
v___x_2044_ = l_Lean_registerTraceClass(v___x_2041_, v___x_2042_, v___x_2043_);
return v___x_2044_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2____boxed(lean_object* v_a_2045_){
_start:
{
lean_object* v_res_2046_; 
v_res_2046_ = l___private_Lean_Meta_Tactic_Grind_Relevance_0__Lean_Meta_Grind_initFn_00___x40_Lean_Meta_Tactic_Grind_Relevance_2530342220____hygCtx___hyg_2_();
return v_res_2046_;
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
