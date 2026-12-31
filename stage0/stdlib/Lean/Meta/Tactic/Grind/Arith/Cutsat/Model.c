// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Cutsat.Model
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Cutsat.Types import Lean.Meta.Tactic.Grind.Arith.ModelUtil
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
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Goal_getENode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_ENode_isRoot(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Int_mkType;
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Nat_mkType;
struct lean_results_1 l_Lean_Meta_Grind_Goal_getRoot(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_instInhabitedError;
lean_object* l_instInhabitedEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
lean_object* l_Lean_Meta_Grind_SolverExtension_getTerm___redArg(lean_object*, lean_object*);
extern lean_object* l_instInhabitedRat;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_getStateCoreImpl___redArg(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_getIntValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Rat_ofInt(lean_object*);
struct lean_results_1 l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_assignEqc(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_toArray___redArg(lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_finalizeModel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_traceModel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Model"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 103, .m_capacity = 103, .m_length = 102, .m_data = "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Model.0.Lean.Meta.Grind.Arith.Cutsat.getCutsatAssignment\?"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "assertion violation: isSameExpr node.self node.root\n  "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ISize"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "toBitVec"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(110, 52, 237, 35, 121, 142, 86, 222)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(91, 57, 122, 235, 182, 82, 28, 168)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int64"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(67, 100, 38, 50, 157, 43, 83, 90)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(42, 26, 57, 165, 14, 135, 135, 191)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int32"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__5_value),LEAN_SCALAR_PTR_LITERAL(202, 24, 245, 188, 10, 96, 206, 241)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(231, 54, 185, 195, 30, 183, 107, 8)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__6_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int16"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(61, 121, 89, 120, 57, 100, 28, 22)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(44, 210, 78, 221, 232, 52, 28, 161)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__8_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Int8"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__9_value),LEAN_SCALAR_PTR_LITERAL(17, 171, 155, 218, 43, 77, 1, 67)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__10_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(144, 114, 73, 21, 161, 185, 192, 185)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__10_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "USize"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__11_value),LEAN_SCALAR_PTR_LITERAL(109, 217, 26, 131, 232, 198, 207, 245)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__12_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(156, 179, 78, 164, 17, 99, 115, 128)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__12_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt64"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__13_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__13_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__14_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(151, 144, 45, 221, 65, 48, 204, 242)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__14 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__14_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt32"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__15 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__15_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__16_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(95, 106, 42, 185, 61, 138, 17, 12)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__16 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__16_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt16"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__17 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__17_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__17_value),LEAN_SCALAR_PTR_LITERAL(6, 214, 154, 233, 192, 74, 99, 135)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__18_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(83, 21, 175, 117, 0, 32, 88, 5)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__18 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__18_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__19 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__19_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__19_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__20_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(165, 247, 174, 117, 226, 108, 136, 114)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__20 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__20_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__21 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__21_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toInt"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__22 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__22_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__23_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__21_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__23_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__22_value),LEAN_SCALAR_PTR_LITERAL(36, 9, 44, 71, 206, 78, 188, 190)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__23 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__23_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toNat"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__24 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__24_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__21_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__25_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__24_value),LEAN_SCALAR_PTR_LITERAL(142, 44, 53, 46, 180, 233, 253, 99)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__25 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__25_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fin"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__26 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__26_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "val"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__27 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__27_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__28_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__26_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__28_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__27_value),LEAN_SCALAR_PTR_LITERAL(165, 91, 87, 132, 175, 103, 206, 109)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__28 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__28_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "NatCast"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "natCast"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(65, 128, 63, 191, 243, 154, 52, 80)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(47, 224, 192, 179, 253, 143, 7, 98)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "instNatCastInt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 224, 75, 57, 255, 108, 159, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Int_cast___at___00Lean_Meta_Grind_Arith_Cutsat_getAssignment_x3f_spec__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getAssignment_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getAssignment_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__4_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__3_spec__6(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__1;
static const lean_closure_object l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode___boxed, .m_arity = 6, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lia"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "model"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__3_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__4_value),LEAN_SCALAR_PTR_LITERAL(24, 23, 180, 58, 194, 72, 175, 153)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__6_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__5_value),LEAN_SCALAR_PTR_LITERAL(172, 153, 248, 110, 186, 235, 101, 152)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__6_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_mkModel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkModel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode___lam__0(lean_object* v_self_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_){
_start:
{
lean_object* v___x_7_; 
v___x_7_ = lean_infer_type(v_self_1_, v___y_2_, v___y_3_, v___y_4_, v___y_5_);
if (lean_ptr_tag(v___x_7_) == 0)
{
lean_object* v_a_8_; lean_object* v___x_9_; lean_object* v___y_10_; uint8_t v___y_11_; 
v_a_8_ = lean_ctor_get(v___x_7_, 0);
lean_inc_n(v_a_8_, 2);
lean_dec_ref_known(v___x_7_, 1);
v___x_9_ = l_Lean_Int_mkType;
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_8_, v___x_9_, v___y_2_, v___y_3_, v___y_4_, v___y_5_);
v___y_10_ = _res.v0;
v___y_11_ = _res.v1;
}
if (v___y_11_ == 0)
{
uint8_t v___x_12_; 
v___x_12_ = lean_unbox(v___y_10_);
if (v___x_12_ == 0)
{
lean_object* v___x_13_; 
lean_dec(v___y_10_);
v___x_13_ = l_Lean_Nat_mkType;
return l_Lean_Meta_isExprDefEq(v_a_8_, v___x_13_, v___y_2_, v___y_3_, v___y_4_, v___y_5_);
}
else
{
lean_dec(v_a_8_);
struct lean_results_1 _res = {v___y_10_, v___y_11_};
return _res;
}
}
else
{
lean_dec(v_a_8_);
struct lean_results_1 _res = {v___y_10_, v___y_11_};
return _res;
}
}
else
{
lean_object* v_a_16_; uint8_t v_tag_17_; 
v_a_16_ = lean_ctor_get(v___x_7_, 0);
lean_inc(v_a_16_);
lean_dec_ref_known(v___x_7_, 1);
v_tag_17_ = 1;
struct lean_results_1 _res = {v_a_16_, v_tag_17_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode___lam__0___boxed(lean_object* v_self_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_){
_start:
{
lean_object* v_res_24_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode___lam__0(v_self_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_);
v_res_24_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_24_, 0, _res.v0);
}
lean_dec(v___y_22_);
lean_dec_ref(v___y_21_);
lean_dec(v___y_20_);
lean_dec_ref(v___y_19_);
return v_res_24_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode(lean_object* v_n_25_, lean_object* v_a_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_){
_start:
{
lean_object* v___y_32_; lean_object* v_self_37_; lean_object* v___x_38_; uint8_t v_transparency_39_; uint8_t v___x_40_; uint8_t v___x_41_; 
v_self_37_ = lean_ctor_get(v_n_25_, 0);
lean_inc_ref(v_self_37_);
lean_dec_ref(v_n_25_);
v___x_38_ = l_Lean_Meta_Context_config(v_a_26_);
v_transparency_39_ = lean_ctor_get_uint8(v___x_38_, 9);
lean_dec_ref(v___x_38_);
v___x_40_ = 1;
v___x_41_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_39_, v___x_40_);
if (v___x_41_ == 0)
{
lean_object* v_keyedConfig_42_; uint8_t v_trackZetaDelta_43_; lean_object* v_zetaDeltaSet_44_; lean_object* v_lctx_45_; lean_object* v_localInstances_46_; lean_object* v_defEqCtx_x3f_47_; lean_object* v_synthPendingDepth_48_; lean_object* v_customCanUnfoldPredicate_x3f_49_; uint8_t v_univApprox_50_; uint8_t v_inTypeClassResolution_51_; uint8_t v_cacheInferType_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; 
v_keyedConfig_42_ = lean_ctor_get(v_a_26_, 0);
v_trackZetaDelta_43_ = lean_ctor_get_uint8(v_a_26_, sizeof(void*)*7);
v_zetaDeltaSet_44_ = lean_ctor_get(v_a_26_, 1);
v_lctx_45_ = lean_ctor_get(v_a_26_, 2);
v_localInstances_46_ = lean_ctor_get(v_a_26_, 3);
v_defEqCtx_x3f_47_ = lean_ctor_get(v_a_26_, 4);
v_synthPendingDepth_48_ = lean_ctor_get(v_a_26_, 5);
v_customCanUnfoldPredicate_x3f_49_ = lean_ctor_get(v_a_26_, 6);
v_univApprox_50_ = lean_ctor_get_uint8(v_a_26_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_51_ = lean_ctor_get_uint8(v_a_26_, sizeof(void*)*7 + 2);
v_cacheInferType_52_ = lean_ctor_get_uint8(v_a_26_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_42_);
v___x_53_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_40_, v_keyedConfig_42_);
lean_inc(v_customCanUnfoldPredicate_x3f_49_);
lean_inc(v_synthPendingDepth_48_);
lean_inc(v_defEqCtx_x3f_47_);
lean_inc_ref(v_localInstances_46_);
lean_inc_ref(v_lctx_45_);
lean_inc(v_zetaDeltaSet_44_);
v___x_54_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_54_, 0, v___x_53_);
lean_ctor_set(v___x_54_, 1, v_zetaDeltaSet_44_);
lean_ctor_set(v___x_54_, 2, v_lctx_45_);
lean_ctor_set(v___x_54_, 3, v_localInstances_46_);
lean_ctor_set(v___x_54_, 4, v_defEqCtx_x3f_47_);
lean_ctor_set(v___x_54_, 5, v_synthPendingDepth_48_);
lean_ctor_set(v___x_54_, 6, v_customCanUnfoldPredicate_x3f_49_);
lean_ctor_set_uint8(v___x_54_, sizeof(void*)*7, v_trackZetaDelta_43_);
lean_ctor_set_uint8(v___x_54_, sizeof(void*)*7 + 1, v_univApprox_50_);
lean_ctor_set_uint8(v___x_54_, sizeof(void*)*7 + 2, v_inTypeClassResolution_51_);
lean_ctor_set_uint8(v___x_54_, sizeof(void*)*7 + 3, v_cacheInferType_52_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode___lam__0(v_self_37_, v___x_54_, v_a_27_, v_a_28_, v_a_29_);
v___x_55_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_55_, 0, _res.v0);
}
lean_dec_ref_known(v___x_54_, 7);
v___y_32_ = v___x_55_;
goto v___jp_31_;
}
else
{
lean_object* v___x_56_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode___lam__0(v_self_37_, v_a_26_, v_a_27_, v_a_28_, v_a_29_);
v___x_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_56_, 0, _res.v0);
}
v___y_32_ = v___x_56_;
goto v___jp_31_;
}
v___jp_31_:
{
if (lean_ptr_tag(v___y_32_) == 0)
{
lean_object* v_a_33_; uint8_t v_tag_34_; 
v_a_33_ = lean_ctor_get(v___y_32_, 0);
lean_inc(v_a_33_);
lean_dec_ref_known(v___y_32_, 1);
v_tag_34_ = 0;
struct lean_results_1 _res = {v_a_33_, v_tag_34_};
return _res;
}
else
{
lean_object* v_a_35_; uint8_t v_tag_36_; 
v_a_35_ = lean_ctor_get(v___y_32_, 0);
lean_inc(v_a_35_);
lean_dec_ref_known(v___y_32_, 1);
v_tag_36_ = 1;
struct lean_results_1 _res = {v_a_35_, v_tag_36_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode___boxed(lean_object* v_n_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_){
_start:
{
lean_object* v_res_63_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode(v_n_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_);
v_res_63_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_63_, 0, _res.v0);
}
lean_dec(v_a_61_);
lean_dec_ref(v_a_60_);
lean_dec(v_a_59_);
lean_dec_ref(v_a_58_);
return v_res_63_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__0___closed__0(void){
_start:
{
lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_64_ = l_instInhabitedError;
v___x_65_ = lean_alloc_closure((void*)(l_instInhabitedEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_65_, 0, lean_box(0));
lean_closure_set(v___x_65_, 1, lean_box(0));
lean_closure_set(v___x_65_, 2, v___x_64_);
return v___x_65_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__0(lean_object* v_msg_66_){
_start:
{
lean_object* v___x_68_; lean_object* v___x_444__overap_69_; lean_object* v___x_70_; 
v___x_68_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__0___closed__0, &l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__0___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__0___closed__0);
v___x_444__overap_69_ = lean_panic_fn_borrowed(v___x_68_, v_msg_66_);
v___x_70_ = lean_apply_1(v___x_444__overap_69_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_70_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_70_);
lean_dec_ref(v___x_70_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__0___boxed(lean_object* v_msg_71_, lean_object* v___y_72_){
_start:
{
lean_object* v_res_73_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__0(v_msg_71_);
v_res_73_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_73_, 0, _res.v0);
}
return v_res_73_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1_spec__2___redArg(lean_object* v_keys_74_, lean_object* v_vals_75_, lean_object* v_k_76_, lean_object* v_miss_77_, size_t v_i_78_){
_start:
{
size_t v___x_79_; uint8_t v___x_80_; 
v___x_79_ = lean_array_size(v_keys_74_);
v___x_80_ = lean_usize_dec_lt(v_i_78_, v___x_79_);
if (v___x_80_ == 0)
{
lean_inc(v_miss_77_);
return v_miss_77_;
}
else
{
lean_object* v_key_81_; size_t v___x_82_; size_t v___x_83_; uint8_t v___x_84_; 
v_key_81_ = lean_array_uget_borrowed(v_keys_74_, v_i_78_);
v___x_82_ = lean_ptr_addr(v_k_76_);
v___x_83_ = lean_ptr_addr(v_key_81_);
v___x_84_ = lean_usize_dec_eq(v___x_82_, v___x_83_);
if (v___x_84_ == 0)
{
size_t v___x_85_; size_t v___x_86_; 
v___x_85_ = ((size_t)1ULL);
v___x_86_ = lean_usize_add(v_i_78_, v___x_85_);
v_i_78_ = v___x_86_;
goto _start;
}
else
{
lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_88_ = lean_array_uget_borrowed(v_vals_75_, v_i_78_);
lean_inc(v___x_88_);
v___x_89_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_89_, 0, v___x_88_);
return v___x_89_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_keys_90_, lean_object* v_vals_91_, lean_object* v_k_92_, lean_object* v_miss_93_, lean_object* v_i_94_){
_start:
{
size_t v_i_boxed_95_; lean_object* v_res_96_; 
v_i_boxed_95_ = lean_unbox_usize(v_i_94_);
lean_dec(v_i_94_);
v_res_96_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1_spec__2___redArg(v_keys_90_, v_vals_91_, v_k_92_, v_miss_93_, v_i_boxed_95_);
lean_dec(v_miss_93_);
lean_dec_ref(v_k_92_);
lean_dec_ref(v_vals_91_);
lean_dec_ref(v_keys_90_);
return v_res_96_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1___redArg(lean_object* v_x_97_, size_t v_x_98_, lean_object* v_x_99_){
_start:
{
if (lean_ptr_tag(v_x_97_) == 0)
{
lean_object* v_es_100_; lean_object* v___x_101_; size_t v___x_102_; size_t v___x_103_; lean_object* v_j_104_; lean_object* v___x_105_; 
v_es_100_ = lean_ctor_get(v_x_97_, 0);
v___x_101_ = lean_box(2);
v___x_102_ = ((size_t)31ULL);
v___x_103_ = lean_usize_land(v_x_98_, v___x_102_);
v_j_104_ = lean_usize_to_nat(v___x_103_);
v___x_105_ = lean_array_get_borrowed(v___x_101_, v_es_100_, v_j_104_);
lean_dec(v_j_104_);
switch(lean_obj_tag(v___x_105_))
{
case 0:
{
lean_object* v_key_106_; lean_object* v_val_107_; size_t v___x_108_; size_t v___x_109_; uint8_t v___x_110_; 
v_key_106_ = lean_ctor_get(v___x_105_, 0);
v_val_107_ = lean_ctor_get(v___x_105_, 1);
v___x_108_ = lean_ptr_addr(v_x_99_);
v___x_109_ = lean_ptr_addr(v_key_106_);
v___x_110_ = lean_usize_dec_eq(v___x_108_, v___x_109_);
if (v___x_110_ == 0)
{
lean_object* v___x_111_; 
v___x_111_ = lean_box(0);
return v___x_111_;
}
else
{
lean_object* v___x_112_; 
lean_inc(v_val_107_);
v___x_112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_112_, 0, v_val_107_);
return v___x_112_;
}
}
case 1:
{
lean_object* v_node_113_; size_t v___x_114_; size_t v___x_115_; 
v_node_113_ = lean_ctor_get(v___x_105_, 0);
v___x_114_ = ((size_t)5ULL);
v___x_115_ = lean_usize_shift_right(v_x_98_, v___x_114_);
v_x_97_ = v_node_113_;
v_x_98_ = v___x_115_;
goto _start;
}
case 2:
{
lean_object* v___x_117_; 
v___x_117_ = lean_box(0);
return v___x_117_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_118_; lean_object* v_vs_119_; lean_object* v___x_120_; size_t v_i_121_; lean_object* v___x_122_; 
v_ks_118_ = lean_ctor_get(v_x_97_, 0);
v_vs_119_ = lean_ctor_get(v_x_97_, 1);
v___x_120_ = lean_box(0);
v_i_121_ = ((size_t)0ULL);
v___x_122_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1_spec__2___redArg(v_ks_118_, v_vs_119_, v_x_99_, v___x_120_, v_i_121_);
return v___x_122_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1___redArg___boxed(lean_object* v_x_123_, lean_object* v_x_124_, lean_object* v_x_125_){
_start:
{
size_t v_x_669__boxed_126_; lean_object* v_res_127_; 
v_x_669__boxed_126_ = lean_unbox_usize(v_x_124_);
lean_dec(v_x_124_);
v_res_127_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1___redArg(v_x_123_, v_x_669__boxed_126_, v_x_125_);
lean_dec_ref(v_x_125_);
lean_dec_ref(v_x_123_);
return v_res_127_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1___redArg(lean_object* v_x_128_, lean_object* v_x_129_){
_start:
{
size_t v___x_130_; size_t v___x_131_; size_t v___x_132_; uint64_t v___x_133_; size_t v___x_134_; lean_object* v___x_135_; 
v___x_130_ = lean_ptr_addr(v_x_129_);
v___x_131_ = ((size_t)3ULL);
v___x_132_ = lean_usize_shift_right(v___x_130_, v___x_131_);
v___x_133_ = lean_usize_to_uint64(v___x_132_);
v___x_134_ = lean_uint64_to_usize(v___x_133_);
v___x_135_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1___redArg(v_x_128_, v___x_134_, v_x_129_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1___redArg___boxed(lean_object* v_x_136_, lean_object* v_x_137_){
_start:
{
lean_object* v_res_138_; 
v_res_138_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1___redArg(v_x_136_, v_x_137_);
lean_dec_ref(v_x_137_);
lean_dec_ref(v_x_136_);
return v_res_138_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__3(void){
_start:
{
lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_142_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__2));
v___x_143_ = lean_unsigned_to_nat(2u);
v___x_144_ = lean_unsigned_to_nat(21u);
v___x_145_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__1));
v___x_146_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__0));
v___x_147_ = l_mkPanicMessageWithDecl(v___x_146_, v___x_145_, v___x_144_, v___x_143_, v___x_142_);
return v___x_147_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f(lean_object* v_goal_148_, lean_object* v_node_149_){
_start:
{
lean_object* v_self_154_; lean_object* v_root_155_; size_t v___x_156_; size_t v___x_157_; uint8_t v___x_158_; 
v_self_154_ = lean_ctor_get(v_node_149_, 0);
v_root_155_ = lean_ctor_get(v_node_149_, 2);
v___x_156_ = lean_ptr_addr(v_self_154_);
v___x_157_ = lean_ptr_addr(v_root_155_);
v___x_158_ = lean_usize_dec_eq(v___x_156_, v___x_157_);
if (v___x_158_ == 0)
{
lean_object* v___x_159_; 
v___x_159_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___closed__3);
return l_panic___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__0(v___x_159_);
}
else
{
lean_object* v___x_162_; lean_object* v___x_163_; 
v___x_162_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
v___x_163_ = l_Lean_Meta_Grind_SolverExtension_getTerm___redArg(v___x_162_, v_node_149_);
if (lean_obj_tag(v___x_163_) == 1)
{
lean_object* v_val_164_; uint8_t v___x_165_; lean_object* v___x_166_; lean_object* v___y_167_; uint8_t v___y_168_; 
v_val_164_ = lean_ctor_get(v___x_163_, 0);
lean_inc(v_val_164_);
lean_dec_ref_known(v___x_163_, 1);
v___x_165_ = 0;
v___x_166_ = l_instInhabitedRat;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_getStateCoreImpl___redArg(v___x_162_, v_goal_148_);
v___y_167_ = _res.v0;
v___y_168_ = _res.v1;
}
if (v___y_168_ == 0)
{
lean_object* v_varMap_169_; lean_object* v_active_170_; lean_object* v_assignment_171_; lean_object* v___x_172_; 
v_varMap_169_ = lean_ctor_get(v___y_167_, 1);
lean_inc_ref(v_varMap_169_);
v_active_170_ = lean_ctor_get(v___y_167_, 10);
lean_inc_ref(v_active_170_);
v_assignment_171_ = lean_ctor_get(v___y_167_, 13);
lean_inc_ref(v_assignment_171_);
lean_dec(v___y_167_);
v___x_172_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1___redArg(v_varMap_169_, v_val_164_);
lean_dec(v_val_164_);
lean_dec_ref(v_varMap_169_);
if (lean_obj_tag(v___x_172_) == 1)
{
lean_object* v_val_173_; lean_object* v___x_175_; uint8_t v_isShared_176_; uint8_t v_isSharedCheck_194_; 
v_val_173_ = lean_ctor_get(v___x_172_, 0);
v_isSharedCheck_194_ = !lean_is_exclusive(v___x_172_);
if (v_isSharedCheck_194_ == 0)
{
v___x_175_ = v___x_172_;
v_isShared_176_ = v_isSharedCheck_194_;
goto v_resetjp_174_;
}
else
{
lean_inc(v_val_173_);
lean_dec(v___x_172_);
v___x_175_ = lean_box(0);
v_isShared_176_ = v_isSharedCheck_194_;
goto v_resetjp_174_;
}
v_resetjp_174_:
{
uint8_t v___y_178_; lean_object* v_size_186_; uint8_t v___x_187_; 
v_size_186_ = lean_ctor_get(v_active_170_, 2);
v___x_187_ = lean_nat_dec_lt(v_val_173_, v_size_186_);
if (v___x_187_ == 0)
{
lean_object* v___x_188_; lean_object* v___x_189_; uint8_t v___x_190_; 
lean_dec_ref(v_active_170_);
v___x_188_ = lean_box(v___x_165_);
v___x_189_ = l_outOfBounds___redArg(v___x_188_);
lean_dec(v___x_188_);
v___x_190_ = lean_unbox(v___x_189_);
lean_dec(v___x_189_);
v___y_178_ = v___x_190_;
goto v___jp_177_;
}
else
{
lean_object* v___x_191_; lean_object* v___x_192_; uint8_t v___x_193_; 
v___x_191_ = lean_box(v___x_165_);
v___x_192_ = l_Lean_PersistentArray_get_x21___redArg(v___x_191_, v_active_170_, v_val_173_);
lean_dec_ref(v_active_170_);
lean_dec(v___x_191_);
v___x_193_ = lean_unbox(v___x_192_);
lean_dec(v___x_192_);
v___y_178_ = v___x_193_;
goto v___jp_177_;
}
v___jp_177_:
{
if (v___y_178_ == 0)
{
lean_del_object(v___x_175_);
lean_dec(v_val_173_);
lean_dec_ref(v_assignment_171_);
goto v___jp_151_;
}
else
{
lean_object* v_size_179_; uint8_t v___x_180_; 
v_size_179_ = lean_ctor_get(v_assignment_171_, 2);
v___x_180_ = lean_nat_dec_lt(v_val_173_, v_size_179_);
if (v___x_180_ == 0)
{
lean_del_object(v___x_175_);
lean_dec(v_val_173_);
lean_dec_ref(v_assignment_171_);
goto v___jp_151_;
}
else
{
lean_object* v___x_181_; lean_object* v___x_183_; 
v___x_181_ = l_Lean_PersistentArray_get_x21___redArg(v___x_166_, v_assignment_171_, v_val_173_);
lean_dec(v_val_173_);
lean_dec_ref(v_assignment_171_);
if (v_isShared_176_ == 0)
{
lean_ctor_set(v___x_175_, 0, v___x_181_);
v___x_183_ = v___x_175_;
goto v_reusejp_182_;
}
else
{
lean_object* v_reuseFailAlloc_185_; 
v_reuseFailAlloc_185_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_185_, 0, v___x_181_);
v___x_183_ = v_reuseFailAlloc_185_;
goto v_reusejp_182_;
}
v_reusejp_182_:
{
uint8_t v_tag_184_; 
v_tag_184_ = 0;
struct lean_results_1 _res = {v___x_183_, v_tag_184_};
return _res;
}
}
}
}
}
}
else
{
lean_object* v___x_195_; uint8_t v_tag_196_; 
lean_dec(v___x_172_);
lean_dec_ref(v_assignment_171_);
lean_dec_ref(v_active_170_);
v___x_195_ = lean_box(0);
v_tag_196_ = 0;
struct lean_results_1 _res = {v___x_195_, v_tag_196_};
return _res;
}
}
else
{
uint8_t v_tag_197_; 
lean_dec(v_val_164_);
v_tag_197_ = 1;
struct lean_results_1 _res = {v___y_167_, v_tag_197_};
return _res;
}
}
else
{
lean_object* v___x_198_; uint8_t v_tag_199_; 
lean_dec(v___x_163_);
v___x_198_ = lean_box(0);
v_tag_199_ = 0;
struct lean_results_1 _res = {v___x_198_, v_tag_199_};
return _res;
}
}
v___jp_151_:
{
lean_object* v___x_152_; uint8_t v_tag_153_; 
v___x_152_ = lean_box(0);
v_tag_153_ = 0;
struct lean_results_1 _res = {v___x_152_, v_tag_153_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f___boxed(lean_object* v_goal_200_, lean_object* v_node_201_, lean_object* v_a_202_){
_start:
{
lean_object* v_res_203_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f(v_goal_200_, v_node_201_);
v_res_203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_203_, 0, _res.v0);
}
lean_dec_ref(v_node_201_);
lean_dec_ref(v_goal_200_);
return v_res_203_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1(lean_object* v_00_u03b2_204_, lean_object* v_x_205_, lean_object* v_x_206_){
_start:
{
lean_object* v___x_207_; 
v___x_207_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1___redArg(v_x_205_, v_x_206_);
return v___x_207_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1___boxed(lean_object* v_00_u03b2_208_, lean_object* v_x_209_, lean_object* v_x_210_){
_start:
{
lean_object* v_res_211_; 
v_res_211_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1(v_00_u03b2_208_, v_x_209_, v_x_210_);
lean_dec_ref(v_x_210_);
lean_dec_ref(v_x_209_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1(lean_object* v_00_u03b2_212_, lean_object* v_x_213_, size_t v_x_214_, lean_object* v_x_215_){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1___redArg(v_x_213_, v_x_214_, v_x_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1___boxed(lean_object* v_00_u03b2_217_, lean_object* v_x_218_, lean_object* v_x_219_, lean_object* v_x_220_){
_start:
{
size_t v_x_869__boxed_221_; lean_object* v_res_222_; 
v_x_869__boxed_221_ = lean_unbox_usize(v_x_219_);
lean_dec(v_x_219_);
v_res_222_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1(v_00_u03b2_217_, v_x_218_, v_x_869__boxed_221_, v_x_220_);
lean_dec_ref(v_x_220_);
lean_dec_ref(v_x_218_);
return v_res_222_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_223_, lean_object* v_keys_224_, lean_object* v_vals_225_, lean_object* v_heq_226_, lean_object* v_k_227_, lean_object* v_miss_228_, size_t v_i_229_){
_start:
{
lean_object* v___x_230_; 
v___x_230_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1_spec__2___redArg(v_keys_224_, v_vals_225_, v_k_227_, v_miss_228_, v_i_229_);
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_231_, lean_object* v_keys_232_, lean_object* v_vals_233_, lean_object* v_heq_234_, lean_object* v_k_235_, lean_object* v_miss_236_, lean_object* v_i_237_){
_start:
{
size_t v_i_boxed_238_; lean_object* v_res_239_; 
v_i_boxed_238_ = lean_unbox_usize(v_i_237_);
lean_dec(v_i_237_);
v_res_239_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f_spec__1_spec__1_spec__2(v_00_u03b2_231_, v_keys_232_, v_vals_233_, v_heq_234_, v_k_235_, v_miss_236_, v_i_boxed_238_);
lean_dec(v_miss_236_);
lean_dec_ref(v_k_235_);
lean_dec_ref(v_vals_233_);
lean_dec_ref(v_keys_232_);
return v_res_239_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f(lean_object* v_e_295_){
_start:
{
lean_object* v___x_296_; uint8_t v___x_297_; 
v___x_296_ = l_Lean_Expr_cleanupAnnotations(v_e_295_);
v___x_297_ = l_Lean_Expr_isApp(v___x_296_);
if (v___x_297_ == 0)
{
lean_object* v___x_298_; 
lean_dec_ref(v___x_296_);
v___x_298_ = lean_box(0);
return v___x_298_;
}
else
{
lean_object* v_arg_299_; lean_object* v___x_300_; lean_object* v___x_301_; uint8_t v___x_302_; 
v_arg_299_ = lean_ctor_get(v___x_296_, 1);
lean_inc_ref(v_arg_299_);
v___x_300_ = l_Lean_Expr_appFnCleanup___redArg(v___x_296_);
lean_dec_ref(v___x_296_);
v___x_301_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__2));
v___x_302_ = l_Lean_Expr_isConstOf(v___x_300_, v___x_301_);
if (v___x_302_ == 0)
{
lean_object* v___x_303_; uint8_t v___x_304_; 
v___x_303_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__4));
v___x_304_ = l_Lean_Expr_isConstOf(v___x_300_, v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; uint8_t v___x_306_; 
v___x_305_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__6));
v___x_306_ = l_Lean_Expr_isConstOf(v___x_300_, v___x_305_);
if (v___x_306_ == 0)
{
lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_307_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__8));
v___x_308_ = l_Lean_Expr_isConstOf(v___x_300_, v___x_307_);
if (v___x_308_ == 0)
{
lean_object* v___x_309_; uint8_t v___x_310_; 
v___x_309_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__10));
v___x_310_ = l_Lean_Expr_isConstOf(v___x_300_, v___x_309_);
if (v___x_310_ == 0)
{
lean_object* v___x_311_; uint8_t v___x_312_; 
v___x_311_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__12));
v___x_312_ = l_Lean_Expr_isConstOf(v___x_300_, v___x_311_);
if (v___x_312_ == 0)
{
lean_object* v___x_313_; uint8_t v___x_314_; 
v___x_313_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__14));
v___x_314_ = l_Lean_Expr_isConstOf(v___x_300_, v___x_313_);
if (v___x_314_ == 0)
{
lean_object* v___x_315_; uint8_t v___x_316_; 
v___x_315_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__16));
v___x_316_ = l_Lean_Expr_isConstOf(v___x_300_, v___x_315_);
if (v___x_316_ == 0)
{
lean_object* v___x_317_; uint8_t v___x_318_; 
v___x_317_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__18));
v___x_318_ = l_Lean_Expr_isConstOf(v___x_300_, v___x_317_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; uint8_t v___x_320_; 
v___x_319_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__20));
v___x_320_ = l_Lean_Expr_isConstOf(v___x_300_, v___x_319_);
if (v___x_320_ == 0)
{
uint8_t v___x_321_; 
v___x_321_ = l_Lean_Expr_isApp(v___x_300_);
if (v___x_321_ == 0)
{
lean_object* v___x_322_; 
lean_dec_ref(v___x_300_);
lean_dec_ref(v_arg_299_);
v___x_322_ = lean_box(0);
return v___x_322_;
}
else
{
lean_object* v___x_323_; lean_object* v___x_324_; uint8_t v___x_325_; 
v___x_323_ = l_Lean_Expr_appFnCleanup___redArg(v___x_300_);
lean_dec_ref(v___x_300_);
v___x_324_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__23));
v___x_325_ = l_Lean_Expr_isConstOf(v___x_323_, v___x_324_);
if (v___x_325_ == 0)
{
lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_326_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__25));
v___x_327_ = l_Lean_Expr_isConstOf(v___x_323_, v___x_326_);
if (v___x_327_ == 0)
{
lean_object* v___x_328_; uint8_t v___x_329_; 
v___x_328_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___closed__28));
v___x_329_ = l_Lean_Expr_isConstOf(v___x_323_, v___x_328_);
lean_dec_ref(v___x_323_);
if (v___x_329_ == 0)
{
lean_object* v___x_330_; 
lean_dec_ref(v_arg_299_);
v___x_330_ = lean_box(0);
return v___x_330_;
}
else
{
lean_object* v___x_331_; 
v___x_331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_331_, 0, v_arg_299_);
return v___x_331_;
}
}
else
{
lean_object* v___x_332_; 
lean_dec_ref(v___x_323_);
v___x_332_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_332_, 0, v_arg_299_);
return v___x_332_;
}
}
else
{
lean_object* v___x_333_; 
lean_dec_ref(v___x_323_);
v___x_333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_333_, 0, v_arg_299_);
return v___x_333_;
}
}
}
else
{
lean_object* v___x_334_; 
lean_dec_ref(v___x_300_);
v___x_334_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_334_, 0, v_arg_299_);
return v___x_334_;
}
}
else
{
lean_object* v___x_335_; 
lean_dec_ref(v___x_300_);
v___x_335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_335_, 0, v_arg_299_);
return v___x_335_;
}
}
else
{
lean_object* v___x_336_; 
lean_dec_ref(v___x_300_);
v___x_336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_336_, 0, v_arg_299_);
return v___x_336_;
}
}
else
{
lean_object* v___x_337_; 
lean_dec_ref(v___x_300_);
v___x_337_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_337_, 0, v_arg_299_);
return v___x_337_;
}
}
else
{
lean_object* v___x_338_; 
lean_dec_ref(v___x_300_);
v___x_338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_338_, 0, v_arg_299_);
return v___x_338_;
}
}
else
{
lean_object* v___x_339_; 
lean_dec_ref(v___x_300_);
v___x_339_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_339_, 0, v_arg_299_);
return v___x_339_;
}
}
else
{
lean_object* v___x_340_; 
lean_dec_ref(v___x_300_);
v___x_340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_340_, 0, v_arg_299_);
return v___x_340_;
}
}
else
{
lean_object* v___x_341_; 
lean_dec_ref(v___x_300_);
v___x_341_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_341_, 0, v_arg_299_);
return v___x_341_;
}
}
else
{
lean_object* v___x_342_; 
lean_dec_ref(v___x_300_);
v___x_342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_342_, 0, v_arg_299_);
return v___x_342_;
}
}
else
{
lean_object* v___x_343_; 
lean_dec_ref(v___x_300_);
v___x_343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_343_, 0, v_arg_299_);
return v___x_343_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f___boxed(lean_object* v_e_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f(v_e_344_);
lean_dec_ref(v_e_344_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f(lean_object* v_e_354_){
_start:
{
lean_object* v___x_355_; uint8_t v___x_356_; 
v___x_355_ = l_Lean_Expr_cleanupAnnotations(v_e_354_);
v___x_356_ = l_Lean_Expr_isApp(v___x_355_);
if (v___x_356_ == 0)
{
lean_object* v___x_357_; 
lean_dec_ref(v___x_355_);
v___x_357_ = l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f(v_e_354_);
return v___x_357_;
}
else
{
lean_object* v___x_358_; uint8_t v___x_359_; 
v___x_358_ = l_Lean_Expr_appFnCleanup___redArg(v___x_355_);
v___x_359_ = l_Lean_Expr_isApp(v___x_358_);
if (v___x_359_ == 0)
{
lean_object* v___x_360_; 
lean_dec_ref(v___x_358_);
lean_dec_ref(v___x_355_);
v___x_360_ = l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f(v_e_354_);
return v___x_360_;
}
else
{
lean_object* v___x_361_; uint8_t v___x_362_; 
v___x_361_ = l_Lean_Expr_appFnCleanup___redArg(v___x_358_);
v___x_362_ = l_Lean_Expr_isApp(v___x_361_);
if (v___x_362_ == 0)
{
lean_object* v___x_363_; 
lean_dec_ref(v___x_361_);
lean_dec_ref(v___x_358_);
lean_dec_ref(v___x_355_);
v___x_363_ = l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f(v_e_354_);
return v___x_363_;
}
else
{
lean_object* v___x_364_; lean_object* v___x_365_; uint8_t v___x_366_; 
v___x_364_ = l_Lean_Expr_appFnCleanup___redArg(v___x_361_);
lean_dec_ref(v___x_361_);
v___x_365_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__2));
v___x_366_ = l_Lean_Expr_isConstOf(v___x_364_, v___x_365_);
lean_dec_ref(v___x_364_);
if (v___x_366_ == 0)
{
lean_object* v___x_367_; 
lean_dec_ref(v___x_358_);
lean_dec_ref(v___x_355_);
v___x_367_ = l_Lean_Meta_Grind_Arith_Cutsat_embeddingArg_x3f(v_e_354_);
return v___x_367_;
}
else
{
lean_object* v_arg_368_; lean_object* v___x_369_; lean_object* v___x_370_; uint8_t v___x_371_; 
v_arg_368_ = lean_ctor_get(v___x_358_, 1);
lean_inc_ref(v_arg_368_);
lean_dec_ref(v___x_358_);
v___x_369_ = l_Lean_Expr_cleanupAnnotations(v_arg_368_);
lean_dec_ref(v_arg_368_);
v___x_370_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___closed__4));
v___x_371_ = l_Lean_Expr_isConstOf(v___x_369_, v___x_370_);
lean_dec_ref(v___x_369_);
if (v___x_371_ == 0)
{
lean_object* v___x_372_; 
lean_dec_ref(v___x_355_);
v___x_372_ = lean_box(0);
return v___x_372_;
}
else
{
lean_object* v_arg_373_; lean_object* v___x_374_; 
v_arg_373_ = lean_ctor_get(v___x_355_, 1);
lean_inc_ref(v_arg_373_);
lean_dec_ref(v___x_355_);
v___x_374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_374_, 0, v_arg_373_);
return v___x_374_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f___boxed(lean_object* v_e_375_){
_start:
{
lean_object* v_res_376_; 
v_res_376_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f(v_e_375_);
lean_dec_ref(v_e_375_);
return v_res_376_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00Lean_Meta_Grind_Arith_Cutsat_getAssignment_x3f_spec__0(lean_object* v_a_377_){
_start:
{
lean_object* v___x_378_; 
v___x_378_ = l_Rat_ofInt(v_a_377_);
return v___x_378_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getAssignment_x3f(lean_object* v_goal_379_, lean_object* v_e_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_){
_start:
{
lean_object* v___y_386_; uint8_t v___y_387_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getRoot(v_goal_379_, v_e_380_, v_a_381_, v_a_382_, v_a_383_, v_a_384_);
v___y_386_ = _res.v0;
v___y_387_ = _res.v1;
}
if (v___y_387_ == 0)
{
lean_object* v___y_388_; uint8_t v___y_389_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_379_, v___y_386_, v_a_381_, v_a_382_, v_a_383_, v_a_384_);
v___y_388_ = _res.v0;
v___y_389_ = _res.v1;
}
if (v___y_389_ == 0)
{
lean_object* v_ref_390_; lean_object* v___y_391_; uint8_t v___y_392_; 
v_ref_390_ = lean_ctor_get(v_a_383_, 2);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_getCutsatAssignment_x3f(v_goal_379_, v___y_388_);
v___y_391_ = _res.v0;
v___y_392_ = _res.v1;
}
if (v___y_392_ == 0)
{
if (lean_obj_tag(v___y_391_) == 1)
{
uint8_t v_tag_393_; 
lean_dec(v___y_388_);
v_tag_393_ = 0;
struct lean_results_1 _res = {v___y_391_, v_tag_393_};
return _res;
}
else
{
lean_object* v_self_394_; lean_object* v___y_395_; uint8_t v___y_396_; 
lean_dec(v___y_391_);
v_self_394_ = lean_ctor_get(v___y_388_, 0);
lean_inc_ref_n(v_self_394_, 2);
lean_dec(v___y_388_);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_self_394_, v_a_381_, v_a_382_, v_a_383_, v_a_384_);
v___y_395_ = _res.v0;
v___y_396_ = _res.v1;
}
if (v___y_396_ == 0)
{
if (lean_obj_tag(v___y_395_) == 1)
{
lean_object* v_val_397_; lean_object* v___x_399_; uint8_t v_isShared_400_; uint8_t v_isSharedCheck_406_; 
lean_dec_ref(v_self_394_);
v_val_397_ = lean_ctor_get(v___y_395_, 0);
v_isSharedCheck_406_ = !lean_is_exclusive(v___y_395_);
if (v_isSharedCheck_406_ == 0)
{
v___x_399_ = v___y_395_;
v_isShared_400_ = v_isSharedCheck_406_;
goto v_resetjp_398_;
}
else
{
lean_inc(v_val_397_);
lean_dec(v___y_395_);
v___x_399_ = lean_box(0);
v_isShared_400_ = v_isSharedCheck_406_;
goto v_resetjp_398_;
}
v_resetjp_398_:
{
lean_object* v___x_401_; lean_object* v___x_403_; 
v___x_401_ = l_Rat_ofInt(v_val_397_);
if (v_isShared_400_ == 0)
{
lean_ctor_set(v___x_399_, 0, v___x_401_);
v___x_403_ = v___x_399_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_405_; 
v_reuseFailAlloc_405_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_405_, 0, v___x_401_);
v___x_403_ = v_reuseFailAlloc_405_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
uint8_t v_tag_404_; 
v_tag_404_ = 0;
struct lean_results_1 _res = {v___x_403_, v_tag_404_};
return _res;
}
}
}
else
{
lean_object* v___y_407_; uint8_t v___y_408_; 
lean_dec(v___y_395_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_self_394_, v_a_381_, v_a_382_, v_a_383_, v_a_384_);
v___y_407_ = _res.v0;
v___y_408_ = _res.v1;
}
lean_dec_ref(v_self_394_);
if (v___y_408_ == 0)
{
if (lean_obj_tag(v___y_407_) == 1)
{
lean_object* v_val_409_; lean_object* v___x_411_; uint8_t v_isShared_412_; uint8_t v_isSharedCheck_419_; 
v_val_409_ = lean_ctor_get(v___y_407_, 0);
v_isSharedCheck_419_ = !lean_is_exclusive(v___y_407_);
if (v_isSharedCheck_419_ == 0)
{
v___x_411_ = v___y_407_;
v_isShared_412_ = v_isSharedCheck_419_;
goto v_resetjp_410_;
}
else
{
lean_inc(v_val_409_);
lean_dec(v___y_407_);
v___x_411_ = lean_box(0);
v_isShared_412_ = v_isSharedCheck_419_;
goto v_resetjp_410_;
}
v_resetjp_410_:
{
lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_416_; 
v___x_413_ = lean_nat_to_int(v_val_409_);
v___x_414_ = l_Rat_ofInt(v___x_413_);
if (v_isShared_412_ == 0)
{
lean_ctor_set(v___x_411_, 0, v___x_414_);
v___x_416_ = v___x_411_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v___x_414_);
v___x_416_ = v_reuseFailAlloc_418_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
uint8_t v_tag_417_; 
v_tag_417_ = 0;
struct lean_results_1 _res = {v___x_416_, v_tag_417_};
return _res;
}
}
}
else
{
lean_object* v___x_420_; uint8_t v_tag_421_; 
lean_dec(v___y_407_);
v___x_420_ = lean_box(0);
v_tag_421_ = 0;
struct lean_results_1 _res = {v___x_420_, v_tag_421_};
return _res;
}
}
else
{
uint8_t v_tag_422_; 
v_tag_422_ = 1;
struct lean_results_1 _res = {v___y_407_, v_tag_422_};
return _res;
}
}
}
else
{
uint8_t v_tag_423_; 
lean_dec_ref(v_self_394_);
v_tag_423_ = 1;
struct lean_results_1 _res = {v___y_395_, v_tag_423_};
return _res;
}
}
}
else
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; uint8_t v_tag_428_; 
lean_dec(v___y_388_);
v___x_424_ = lean_io_error_to_string(v___y_391_);
v___x_425_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_425_, 0, v___x_424_);
v___x_426_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_426_, 0, v___x_425_);
lean_inc(v_ref_390_);
v___x_427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_427_, 0, v_ref_390_);
lean_ctor_set(v___x_427_, 1, v___x_426_);
v_tag_428_ = 1;
struct lean_results_1 _res = {v___x_427_, v_tag_428_};
return _res;
}
}
else
{
uint8_t v_tag_429_; 
v_tag_429_ = 1;
struct lean_results_1 _res = {v___y_388_, v_tag_429_};
return _res;
}
}
else
{
uint8_t v_tag_430_; 
v_tag_430_ = 1;
struct lean_results_1 _res = {v___y_386_, v_tag_430_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getAssignment_x3f___boxed(lean_object* v_goal_431_, lean_object* v_e_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_, lean_object* v_a_437_){
_start:
{
lean_object* v_res_438_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getAssignment_x3f(v_goal_431_, v_e_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_);
v_res_438_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_438_, 0, _res.v0);
}
lean_dec(v_a_436_);
lean_dec_ref(v_a_435_);
lean_dec(v_a_434_);
lean_dec_ref(v_a_433_);
lean_dec_ref(v_goal_431_);
return v_res_438_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__4_spec__6(lean_object* v_goal_439_, lean_object* v_as_440_, size_t v_sz_441_, size_t v_i_442_, lean_object* v_b_443_, lean_object* v___y_444_, lean_object* v___y_445_, lean_object* v___y_446_, lean_object* v___y_447_){
_start:
{
uint8_t v___x_449_; 
v___x_449_ = lean_usize_dec_lt(v_i_442_, v_sz_441_);
if (v___x_449_ == 0)
{
uint8_t v_tag_450_; 
lean_dec_ref(v_goal_439_);
v_tag_450_ = 0;
struct lean_results_1 _res = {v_b_443_, v_tag_450_};
return _res;
}
else
{
lean_object* v_snd_451_; lean_object* v___x_453_; uint8_t v_isShared_454_; uint8_t v_isSharedCheck_480_; 
v_snd_451_ = lean_ctor_get(v_b_443_, 1);
v_isSharedCheck_480_ = !lean_is_exclusive(v_b_443_);
if (v_isSharedCheck_480_ == 0)
{
lean_object* v_unused_481_; 
v_unused_481_ = lean_ctor_get(v_b_443_, 0);
lean_dec(v_unused_481_);
v___x_453_ = v_b_443_;
v_isShared_454_ = v_isSharedCheck_480_;
goto v_resetjp_452_;
}
else
{
lean_inc(v_snd_451_);
lean_dec(v_b_443_);
v___x_453_ = lean_box(0);
v_isShared_454_ = v_isSharedCheck_480_;
goto v_resetjp_452_;
}
v_resetjp_452_:
{
lean_object* v___x_455_; lean_object* v_a_457_; lean_object* v_a_465_; lean_object* v___y_466_; uint8_t v___y_467_; 
v___x_455_ = lean_box(0);
v_a_465_ = lean_array_uget_borrowed(v_as_440_, v_i_442_);
lean_inc(v_a_465_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_439_, v_a_465_, v___y_444_, v___y_445_, v___y_446_, v___y_447_);
v___y_466_ = _res.v0;
v___y_467_ = _res.v1;
}
if (v___y_467_ == 0)
{
uint8_t v___x_468_; 
v___x_468_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_466_);
if (v___x_468_ == 0)
{
lean_dec(v___y_466_);
v_a_457_ = v_snd_451_;
goto v___jp_456_;
}
else
{
lean_object* v___y_469_; uint8_t v___y_470_; 
lean_inc(v___y_466_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode(v___y_466_, v___y_444_, v___y_445_, v___y_446_, v___y_447_);
v___y_469_ = _res.v0;
v___y_470_ = _res.v1;
}
if (v___y_470_ == 0)
{
uint8_t v___x_471_; 
v___x_471_ = lean_unbox(v___y_469_);
lean_dec(v___y_469_);
if (v___x_471_ == 0)
{
lean_dec(v___y_466_);
v_a_457_ = v_snd_451_;
goto v___jp_456_;
}
else
{
lean_object* v_self_472_; lean_object* v___y_473_; uint8_t v___y_474_; 
v_self_472_ = lean_ctor_get(v___y_466_, 0);
lean_inc_ref_n(v_self_472_, 2);
lean_dec(v___y_466_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getAssignment_x3f(v_goal_439_, v_self_472_, v___y_444_, v___y_445_, v___y_446_, v___y_447_);
v___y_473_ = _res.v0;
v___y_474_ = _res.v1;
}
if (v___y_474_ == 0)
{
if (lean_obj_tag(v___y_473_) == 1)
{
lean_object* v_val_475_; lean_object* v___x_476_; 
v_val_475_ = lean_ctor_get(v___y_473_, 0);
lean_inc(v_val_475_);
lean_dec_ref_known(v___y_473_, 1);
lean_inc_ref(v_goal_439_);
v___x_476_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_439_, v_self_472_, v_val_475_, v_snd_451_);
v_a_457_ = v___x_476_;
goto v___jp_456_;
}
else
{
lean_dec(v___y_473_);
lean_dec_ref(v_self_472_);
v_a_457_ = v_snd_451_;
goto v___jp_456_;
}
}
else
{
uint8_t v_tag_477_; 
lean_dec_ref(v_self_472_);
lean_del_object(v___x_453_);
lean_dec(v_snd_451_);
lean_dec_ref(v_goal_439_);
v_tag_477_ = 1;
struct lean_results_1 _res = {v___y_473_, v_tag_477_};
return _res;
}
}
}
else
{
uint8_t v_tag_478_; 
lean_dec(v___y_466_);
lean_del_object(v___x_453_);
lean_dec(v_snd_451_);
lean_dec_ref(v_goal_439_);
v_tag_478_ = 1;
struct lean_results_1 _res = {v___y_469_, v_tag_478_};
return _res;
}
}
}
else
{
uint8_t v_tag_479_; 
lean_del_object(v___x_453_);
lean_dec(v_snd_451_);
lean_dec_ref(v_goal_439_);
v_tag_479_ = 1;
struct lean_results_1 _res = {v___y_466_, v_tag_479_};
return _res;
}
v___jp_456_:
{
lean_object* v___x_459_; 
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 1, v_a_457_);
lean_ctor_set(v___x_453_, 0, v___x_455_);
v___x_459_ = v___x_453_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v___x_455_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v_a_457_);
v___x_459_ = v_reuseFailAlloc_464_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
size_t v___x_460_; size_t v___x_461_; 
v___x_460_ = ((size_t)1ULL);
v___x_461_ = lean_usize_add(v_i_442_, v___x_460_);
v_i_442_ = v___x_461_;
v_b_443_ = v___x_459_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__4_spec__6___boxed(lean_object* v_goal_482_, lean_object* v_as_483_, lean_object* v_sz_484_, lean_object* v_i_485_, lean_object* v_b_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_){
_start:
{
size_t v_sz_boxed_492_; size_t v_i_boxed_493_; lean_object* v_res_494_; 
v_sz_boxed_492_ = lean_unbox_usize(v_sz_484_);
lean_dec(v_sz_484_);
v_i_boxed_493_ = lean_unbox_usize(v_i_485_);
lean_dec(v_i_485_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__4_spec__6(v_goal_482_, v_as_483_, v_sz_boxed_492_, v_i_boxed_493_, v_b_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
v_res_494_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_494_, 0, _res.v0);
}
lean_dec(v___y_490_);
lean_dec_ref(v___y_489_);
lean_dec(v___y_488_);
lean_dec_ref(v___y_487_);
lean_dec_ref(v_as_483_);
return v_res_494_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__4(lean_object* v_goal_495_, lean_object* v_as_496_, size_t v_sz_497_, size_t v_i_498_, lean_object* v_b_499_, lean_object* v___y_500_, lean_object* v___y_501_, lean_object* v___y_502_, lean_object* v___y_503_){
_start:
{
uint8_t v___x_505_; 
v___x_505_ = lean_usize_dec_lt(v_i_498_, v_sz_497_);
if (v___x_505_ == 0)
{
uint8_t v_tag_506_; 
lean_dec_ref(v_goal_495_);
v_tag_506_ = 0;
struct lean_results_1 _res = {v_b_499_, v_tag_506_};
return _res;
}
else
{
lean_object* v_snd_507_; lean_object* v___x_509_; uint8_t v_isShared_510_; uint8_t v_isSharedCheck_536_; 
v_snd_507_ = lean_ctor_get(v_b_499_, 1);
v_isSharedCheck_536_ = !lean_is_exclusive(v_b_499_);
if (v_isSharedCheck_536_ == 0)
{
lean_object* v_unused_537_; 
v_unused_537_ = lean_ctor_get(v_b_499_, 0);
lean_dec(v_unused_537_);
v___x_509_ = v_b_499_;
v_isShared_510_ = v_isSharedCheck_536_;
goto v_resetjp_508_;
}
else
{
lean_inc(v_snd_507_);
lean_dec(v_b_499_);
v___x_509_ = lean_box(0);
v_isShared_510_ = v_isSharedCheck_536_;
goto v_resetjp_508_;
}
v_resetjp_508_:
{
lean_object* v___x_511_; lean_object* v_a_513_; lean_object* v_a_521_; lean_object* v___y_522_; uint8_t v___y_523_; 
v___x_511_ = lean_box(0);
v_a_521_ = lean_array_uget_borrowed(v_as_496_, v_i_498_);
lean_inc(v_a_521_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_495_, v_a_521_, v___y_500_, v___y_501_, v___y_502_, v___y_503_);
v___y_522_ = _res.v0;
v___y_523_ = _res.v1;
}
if (v___y_523_ == 0)
{
uint8_t v___x_524_; 
v___x_524_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_522_);
if (v___x_524_ == 0)
{
lean_dec(v___y_522_);
v_a_513_ = v_snd_507_;
goto v___jp_512_;
}
else
{
lean_object* v___y_525_; uint8_t v___y_526_; 
lean_inc(v___y_522_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode(v___y_522_, v___y_500_, v___y_501_, v___y_502_, v___y_503_);
v___y_525_ = _res.v0;
v___y_526_ = _res.v1;
}
if (v___y_526_ == 0)
{
uint8_t v___x_527_; 
v___x_527_ = lean_unbox(v___y_525_);
lean_dec(v___y_525_);
if (v___x_527_ == 0)
{
lean_dec(v___y_522_);
v_a_513_ = v_snd_507_;
goto v___jp_512_;
}
else
{
lean_object* v_self_528_; lean_object* v___y_529_; uint8_t v___y_530_; 
v_self_528_ = lean_ctor_get(v___y_522_, 0);
lean_inc_ref_n(v_self_528_, 2);
lean_dec(v___y_522_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getAssignment_x3f(v_goal_495_, v_self_528_, v___y_500_, v___y_501_, v___y_502_, v___y_503_);
v___y_529_ = _res.v0;
v___y_530_ = _res.v1;
}
if (v___y_530_ == 0)
{
if (lean_obj_tag(v___y_529_) == 1)
{
lean_object* v_val_531_; lean_object* v___x_532_; 
v_val_531_ = lean_ctor_get(v___y_529_, 0);
lean_inc(v_val_531_);
lean_dec_ref_known(v___y_529_, 1);
lean_inc_ref(v_goal_495_);
v___x_532_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_495_, v_self_528_, v_val_531_, v_snd_507_);
v_a_513_ = v___x_532_;
goto v___jp_512_;
}
else
{
lean_dec(v___y_529_);
lean_dec_ref(v_self_528_);
v_a_513_ = v_snd_507_;
goto v___jp_512_;
}
}
else
{
uint8_t v_tag_533_; 
lean_dec_ref(v_self_528_);
lean_del_object(v___x_509_);
lean_dec(v_snd_507_);
lean_dec_ref(v_goal_495_);
v_tag_533_ = 1;
struct lean_results_1 _res = {v___y_529_, v_tag_533_};
return _res;
}
}
}
else
{
uint8_t v_tag_534_; 
lean_dec(v___y_522_);
lean_del_object(v___x_509_);
lean_dec(v_snd_507_);
lean_dec_ref(v_goal_495_);
v_tag_534_ = 1;
struct lean_results_1 _res = {v___y_525_, v_tag_534_};
return _res;
}
}
}
else
{
uint8_t v_tag_535_; 
lean_del_object(v___x_509_);
lean_dec(v_snd_507_);
lean_dec_ref(v_goal_495_);
v_tag_535_ = 1;
struct lean_results_1 _res = {v___y_522_, v_tag_535_};
return _res;
}
v___jp_512_:
{
lean_object* v___x_515_; 
if (v_isShared_510_ == 0)
{
lean_ctor_set(v___x_509_, 1, v_a_513_);
lean_ctor_set(v___x_509_, 0, v___x_511_);
v___x_515_ = v___x_509_;
goto v_reusejp_514_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v___x_511_);
lean_ctor_set(v_reuseFailAlloc_520_, 1, v_a_513_);
v___x_515_ = v_reuseFailAlloc_520_;
goto v_reusejp_514_;
}
v_reusejp_514_:
{
size_t v___x_516_; size_t v___x_517_; 
v___x_516_ = ((size_t)1ULL);
v___x_517_ = lean_usize_add(v_i_498_, v___x_516_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__4_spec__6(v_goal_495_, v_as_496_, v_sz_497_, v___x_517_, v___x_515_, v___y_500_, v___y_501_, v___y_502_, v___y_503_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__4___boxed(lean_object* v_goal_538_, lean_object* v_as_539_, lean_object* v_sz_540_, lean_object* v_i_541_, lean_object* v_b_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_){
_start:
{
size_t v_sz_boxed_548_; size_t v_i_boxed_549_; lean_object* v_res_550_; 
v_sz_boxed_548_ = lean_unbox_usize(v_sz_540_);
lean_dec(v_sz_540_);
v_i_boxed_549_ = lean_unbox_usize(v_i_541_);
lean_dec(v_i_541_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__4(v_goal_538_, v_as_539_, v_sz_boxed_548_, v_i_boxed_549_, v_b_542_, v___y_543_, v___y_544_, v___y_545_, v___y_546_);
v_res_550_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_550_, 0, _res.v0);
}
lean_dec(v___y_546_);
lean_dec_ref(v___y_545_);
lean_dec(v___y_544_);
lean_dec_ref(v___y_543_);
lean_dec_ref(v_as_539_);
return v_res_550_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2(lean_object* v_init_551_, lean_object* v_goal_552_, lean_object* v_n_553_, lean_object* v_b_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_){
_start:
{
if (lean_ptr_tag(v_n_553_) == 0)
{
lean_object* v_cs_560_; lean_object* v___x_561_; lean_object* v___x_562_; size_t v_sz_563_; size_t v___x_564_; lean_object* v___y_565_; uint8_t v___y_566_; 
v_cs_560_ = lean_ctor_get(v_n_553_, 0);
v___x_561_ = lean_box(0);
v___x_562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_562_, 0, v___x_561_);
lean_ctor_set(v___x_562_, 1, v_b_554_);
v_sz_563_ = lean_array_size(v_cs_560_);
v___x_564_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__3(v_init_551_, v_goal_552_, v_cs_560_, v_sz_563_, v___x_564_, v___x_562_, v___y_555_, v___y_556_, v___y_557_, v___y_558_);
v___y_565_ = _res.v0;
v___y_566_ = _res.v1;
}
if (v___y_566_ == 0)
{
lean_object* v_fst_567_; 
v_fst_567_ = lean_ctor_get(v___y_565_, 0);
if (!lean_is_scalar(v_fst_567_))
{
lean_object* v_val_571_; uint8_t v_tag_572_; 
lean_inc_ref(v_fst_567_);
lean_dec(v___y_565_);
v_val_571_ = lean_ctor_get(v_fst_567_, 0);
lean_inc(v_val_571_);
lean_dec_ref_known(v_fst_567_, 1);
v_tag_572_ = 0;
struct lean_results_1 _res = {v_val_571_, v_tag_572_};
return _res;
}
else
{
lean_object* v_snd_568_; lean_object* v___x_569_; uint8_t v_tag_570_; 
v_snd_568_ = lean_ctor_get(v___y_565_, 1);
lean_inc(v_snd_568_);
lean_dec(v___y_565_);
v___x_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_569_, 0, v_snd_568_);
v_tag_570_ = 0;
struct lean_results_1 _res = {v___x_569_, v_tag_570_};
return _res;
}
}
else
{
uint8_t v_tag_573_; 
v_tag_573_ = 1;
struct lean_results_1 _res = {v___y_565_, v_tag_573_};
return _res;
}
}
else
{
lean_object* v_vs_574_; lean_object* v___x_575_; lean_object* v___x_576_; size_t v_sz_577_; size_t v___x_578_; lean_object* v___y_579_; uint8_t v___y_580_; 
v_vs_574_ = lean_ctor_get(v_n_553_, 0);
v___x_575_ = lean_box(0);
v___x_576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_576_, 0, v___x_575_);
lean_ctor_set(v___x_576_, 1, v_b_554_);
v_sz_577_ = lean_array_size(v_vs_574_);
v___x_578_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__4(v_goal_552_, v_vs_574_, v_sz_577_, v___x_578_, v___x_576_, v___y_555_, v___y_556_, v___y_557_, v___y_558_);
v___y_579_ = _res.v0;
v___y_580_ = _res.v1;
}
if (v___y_580_ == 0)
{
lean_object* v_fst_581_; 
v_fst_581_ = lean_ctor_get(v___y_579_, 0);
if (!lean_is_scalar(v_fst_581_))
{
lean_object* v_val_585_; uint8_t v_tag_586_; 
lean_inc_ref(v_fst_581_);
lean_dec(v___y_579_);
v_val_585_ = lean_ctor_get(v_fst_581_, 0);
lean_inc(v_val_585_);
lean_dec_ref_known(v_fst_581_, 1);
v_tag_586_ = 0;
struct lean_results_1 _res = {v_val_585_, v_tag_586_};
return _res;
}
else
{
lean_object* v_snd_582_; lean_object* v___x_583_; uint8_t v_tag_584_; 
v_snd_582_ = lean_ctor_get(v___y_579_, 1);
lean_inc(v_snd_582_);
lean_dec(v___y_579_);
v___x_583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_583_, 0, v_snd_582_);
v_tag_584_ = 0;
struct lean_results_1 _res = {v___x_583_, v_tag_584_};
return _res;
}
}
else
{
uint8_t v_tag_587_; 
v_tag_587_ = 1;
struct lean_results_1 _res = {v___y_579_, v_tag_587_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__3(lean_object* v_init_588_, lean_object* v_goal_589_, lean_object* v_as_590_, size_t v_sz_591_, size_t v_i_592_, lean_object* v_b_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_){
_start:
{
uint8_t v___x_599_; 
v___x_599_ = lean_usize_dec_lt(v_i_592_, v_sz_591_);
if (v___x_599_ == 0)
{
uint8_t v_tag_600_; 
lean_dec_ref(v_goal_589_);
v_tag_600_ = 0;
struct lean_results_1 _res = {v_b_593_, v_tag_600_};
return _res;
}
else
{
lean_object* v_snd_601_; lean_object* v___x_603_; uint8_t v_isShared_604_; uint8_t v_isSharedCheck_623_; 
v_snd_601_ = lean_ctor_get(v_b_593_, 1);
v_isSharedCheck_623_ = !lean_is_exclusive(v_b_593_);
if (v_isSharedCheck_623_ == 0)
{
lean_object* v_unused_624_; 
v_unused_624_ = lean_ctor_get(v_b_593_, 0);
lean_dec(v_unused_624_);
v___x_603_ = v_b_593_;
v_isShared_604_ = v_isSharedCheck_623_;
goto v_resetjp_602_;
}
else
{
lean_inc(v_snd_601_);
lean_dec(v_b_593_);
v___x_603_ = lean_box(0);
v_isShared_604_ = v_isSharedCheck_623_;
goto v_resetjp_602_;
}
v_resetjp_602_:
{
lean_object* v___x_605_; lean_object* v_a_606_; lean_object* v___y_607_; uint8_t v___y_608_; 
v___x_605_ = lean_box(0);
v_a_606_ = lean_array_uget_borrowed(v_as_590_, v_i_592_);
lean_inc(v_snd_601_);
lean_inc_ref(v_goal_589_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2(v_init_588_, v_goal_589_, v_a_606_, v_snd_601_, v___y_594_, v___y_595_, v___y_596_, v___y_597_);
v___y_607_ = _res.v0;
v___y_608_ = _res.v1;
}
if (v___y_608_ == 0)
{
if (lean_obj_tag(v___y_607_) == 0)
{
lean_object* v___x_609_; lean_object* v___x_611_; 
lean_dec_ref(v_goal_589_);
v___x_609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_609_, 0, v___y_607_);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 0, v___x_609_);
v___x_611_ = v___x_603_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_613_; 
v_reuseFailAlloc_613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_613_, 0, v___x_609_);
lean_ctor_set(v_reuseFailAlloc_613_, 1, v_snd_601_);
v___x_611_ = v_reuseFailAlloc_613_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
uint8_t v_tag_612_; 
v_tag_612_ = 0;
struct lean_results_1 _res = {v___x_611_, v_tag_612_};
return _res;
}
}
else
{
lean_object* v_a_614_; lean_object* v___x_616_; 
lean_dec(v_snd_601_);
v_a_614_ = lean_ctor_get(v___y_607_, 0);
lean_inc(v_a_614_);
lean_dec_ref_known(v___y_607_, 1);
if (v_isShared_604_ == 0)
{
lean_ctor_set(v___x_603_, 1, v_a_614_);
lean_ctor_set(v___x_603_, 0, v___x_605_);
v___x_616_ = v___x_603_;
goto v_reusejp_615_;
}
else
{
lean_object* v_reuseFailAlloc_621_; 
v_reuseFailAlloc_621_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_621_, 0, v___x_605_);
lean_ctor_set(v_reuseFailAlloc_621_, 1, v_a_614_);
v___x_616_ = v_reuseFailAlloc_621_;
goto v_reusejp_615_;
}
v_reusejp_615_:
{
size_t v___x_617_; size_t v___x_618_; 
v___x_617_ = ((size_t)1ULL);
v___x_618_ = lean_usize_add(v_i_592_, v___x_617_);
v_i_592_ = v___x_618_;
v_b_593_ = v___x_616_;
goto _start;
}
}
}
else
{
uint8_t v_tag_622_; 
lean_del_object(v___x_603_);
lean_dec(v_snd_601_);
lean_dec_ref(v_goal_589_);
v_tag_622_ = 1;
struct lean_results_1 _res = {v___y_607_, v_tag_622_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__3___boxed(lean_object* v_init_625_, lean_object* v_goal_626_, lean_object* v_as_627_, lean_object* v_sz_628_, lean_object* v_i_629_, lean_object* v_b_630_, lean_object* v___y_631_, lean_object* v___y_632_, lean_object* v___y_633_, lean_object* v___y_634_, lean_object* v___y_635_){
_start:
{
size_t v_sz_boxed_636_; size_t v_i_boxed_637_; lean_object* v_res_638_; 
v_sz_boxed_636_ = lean_unbox_usize(v_sz_628_);
lean_dec(v_sz_628_);
v_i_boxed_637_ = lean_unbox_usize(v_i_629_);
lean_dec(v_i_629_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2_spec__3(v_init_625_, v_goal_626_, v_as_627_, v_sz_boxed_636_, v_i_boxed_637_, v_b_630_, v___y_631_, v___y_632_, v___y_633_, v___y_634_);
v_res_638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_638_, 0, _res.v0);
}
lean_dec(v___y_634_);
lean_dec_ref(v___y_633_);
lean_dec(v___y_632_);
lean_dec_ref(v___y_631_);
lean_dec_ref(v_as_627_);
lean_dec_ref(v_init_625_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2___boxed(lean_object* v_init_639_, lean_object* v_goal_640_, lean_object* v_n_641_, lean_object* v_b_642_, lean_object* v___y_643_, lean_object* v___y_644_, lean_object* v___y_645_, lean_object* v___y_646_, lean_object* v___y_647_){
_start:
{
lean_object* v_res_648_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2(v_init_639_, v_goal_640_, v_n_641_, v_b_642_, v___y_643_, v___y_644_, v___y_645_, v___y_646_);
v_res_648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_648_, 0, _res.v0);
}
lean_dec(v___y_646_);
lean_dec_ref(v___y_645_);
lean_dec(v___y_644_);
lean_dec_ref(v___y_643_);
lean_dec_ref(v_n_641_);
lean_dec_ref(v_init_639_);
return v_res_648_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__3_spec__6(lean_object* v_goal_649_, lean_object* v_as_650_, size_t v_sz_651_, size_t v_i_652_, lean_object* v_b_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_){
_start:
{
uint8_t v___x_659_; 
v___x_659_ = lean_usize_dec_lt(v_i_652_, v_sz_651_);
if (v___x_659_ == 0)
{
uint8_t v_tag_660_; 
lean_dec_ref(v_goal_649_);
v_tag_660_ = 0;
struct lean_results_1 _res = {v_b_653_, v_tag_660_};
return _res;
}
else
{
lean_object* v_snd_661_; lean_object* v___x_663_; uint8_t v_isShared_664_; uint8_t v_isSharedCheck_690_; 
v_snd_661_ = lean_ctor_get(v_b_653_, 1);
v_isSharedCheck_690_ = !lean_is_exclusive(v_b_653_);
if (v_isSharedCheck_690_ == 0)
{
lean_object* v_unused_691_; 
v_unused_691_ = lean_ctor_get(v_b_653_, 0);
lean_dec(v_unused_691_);
v___x_663_ = v_b_653_;
v_isShared_664_ = v_isSharedCheck_690_;
goto v_resetjp_662_;
}
else
{
lean_inc(v_snd_661_);
lean_dec(v_b_653_);
v___x_663_ = lean_box(0);
v_isShared_664_ = v_isSharedCheck_690_;
goto v_resetjp_662_;
}
v_resetjp_662_:
{
lean_object* v___x_665_; lean_object* v_a_667_; lean_object* v_a_675_; lean_object* v___y_676_; uint8_t v___y_677_; 
v___x_665_ = lean_box(0);
v_a_675_ = lean_array_uget_borrowed(v_as_650_, v_i_652_);
lean_inc(v_a_675_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_649_, v_a_675_, v___y_654_, v___y_655_, v___y_656_, v___y_657_);
v___y_676_ = _res.v0;
v___y_677_ = _res.v1;
}
if (v___y_677_ == 0)
{
uint8_t v___x_678_; 
v___x_678_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_676_);
if (v___x_678_ == 0)
{
lean_dec(v___y_676_);
v_a_667_ = v_snd_661_;
goto v___jp_666_;
}
else
{
lean_object* v___y_679_; uint8_t v___y_680_; 
lean_inc(v___y_676_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode(v___y_676_, v___y_654_, v___y_655_, v___y_656_, v___y_657_);
v___y_679_ = _res.v0;
v___y_680_ = _res.v1;
}
if (v___y_680_ == 0)
{
uint8_t v___x_681_; 
v___x_681_ = lean_unbox(v___y_679_);
lean_dec(v___y_679_);
if (v___x_681_ == 0)
{
lean_dec(v___y_676_);
v_a_667_ = v_snd_661_;
goto v___jp_666_;
}
else
{
lean_object* v_self_682_; lean_object* v___y_683_; uint8_t v___y_684_; 
v_self_682_ = lean_ctor_get(v___y_676_, 0);
lean_inc_ref_n(v_self_682_, 2);
lean_dec(v___y_676_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getAssignment_x3f(v_goal_649_, v_self_682_, v___y_654_, v___y_655_, v___y_656_, v___y_657_);
v___y_683_ = _res.v0;
v___y_684_ = _res.v1;
}
if (v___y_684_ == 0)
{
if (lean_obj_tag(v___y_683_) == 1)
{
lean_object* v_val_685_; lean_object* v___x_686_; 
v_val_685_ = lean_ctor_get(v___y_683_, 0);
lean_inc(v_val_685_);
lean_dec_ref_known(v___y_683_, 1);
lean_inc_ref(v_goal_649_);
v___x_686_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_649_, v_self_682_, v_val_685_, v_snd_661_);
v_a_667_ = v___x_686_;
goto v___jp_666_;
}
else
{
lean_dec(v___y_683_);
lean_dec_ref(v_self_682_);
v_a_667_ = v_snd_661_;
goto v___jp_666_;
}
}
else
{
uint8_t v_tag_687_; 
lean_dec_ref(v_self_682_);
lean_del_object(v___x_663_);
lean_dec(v_snd_661_);
lean_dec_ref(v_goal_649_);
v_tag_687_ = 1;
struct lean_results_1 _res = {v___y_683_, v_tag_687_};
return _res;
}
}
}
else
{
uint8_t v_tag_688_; 
lean_dec(v___y_676_);
lean_del_object(v___x_663_);
lean_dec(v_snd_661_);
lean_dec_ref(v_goal_649_);
v_tag_688_ = 1;
struct lean_results_1 _res = {v___y_679_, v_tag_688_};
return _res;
}
}
}
else
{
uint8_t v_tag_689_; 
lean_del_object(v___x_663_);
lean_dec(v_snd_661_);
lean_dec_ref(v_goal_649_);
v_tag_689_ = 1;
struct lean_results_1 _res = {v___y_676_, v_tag_689_};
return _res;
}
v___jp_666_:
{
lean_object* v___x_669_; 
if (v_isShared_664_ == 0)
{
lean_ctor_set(v___x_663_, 1, v_a_667_);
lean_ctor_set(v___x_663_, 0, v___x_665_);
v___x_669_ = v___x_663_;
goto v_reusejp_668_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v___x_665_);
lean_ctor_set(v_reuseFailAlloc_674_, 1, v_a_667_);
v___x_669_ = v_reuseFailAlloc_674_;
goto v_reusejp_668_;
}
v_reusejp_668_:
{
size_t v___x_670_; size_t v___x_671_; 
v___x_670_ = ((size_t)1ULL);
v___x_671_ = lean_usize_add(v_i_652_, v___x_670_);
v_i_652_ = v___x_671_;
v_b_653_ = v___x_669_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__3_spec__6___boxed(lean_object* v_goal_692_, lean_object* v_as_693_, lean_object* v_sz_694_, lean_object* v_i_695_, lean_object* v_b_696_, lean_object* v___y_697_, lean_object* v___y_698_, lean_object* v___y_699_, lean_object* v___y_700_, lean_object* v___y_701_){
_start:
{
size_t v_sz_boxed_702_; size_t v_i_boxed_703_; lean_object* v_res_704_; 
v_sz_boxed_702_ = lean_unbox_usize(v_sz_694_);
lean_dec(v_sz_694_);
v_i_boxed_703_ = lean_unbox_usize(v_i_695_);
lean_dec(v_i_695_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__3_spec__6(v_goal_692_, v_as_693_, v_sz_boxed_702_, v_i_boxed_703_, v_b_696_, v___y_697_, v___y_698_, v___y_699_, v___y_700_);
v_res_704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_704_, 0, _res.v0);
}
lean_dec(v___y_700_);
lean_dec_ref(v___y_699_);
lean_dec(v___y_698_);
lean_dec_ref(v___y_697_);
lean_dec_ref(v_as_693_);
return v_res_704_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__3(lean_object* v_goal_705_, lean_object* v_as_706_, size_t v_sz_707_, size_t v_i_708_, lean_object* v_b_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_){
_start:
{
uint8_t v___x_715_; 
v___x_715_ = lean_usize_dec_lt(v_i_708_, v_sz_707_);
if (v___x_715_ == 0)
{
uint8_t v_tag_716_; 
lean_dec_ref(v_goal_705_);
v_tag_716_ = 0;
struct lean_results_1 _res = {v_b_709_, v_tag_716_};
return _res;
}
else
{
lean_object* v_snd_717_; lean_object* v___x_719_; uint8_t v_isShared_720_; uint8_t v_isSharedCheck_746_; 
v_snd_717_ = lean_ctor_get(v_b_709_, 1);
v_isSharedCheck_746_ = !lean_is_exclusive(v_b_709_);
if (v_isSharedCheck_746_ == 0)
{
lean_object* v_unused_747_; 
v_unused_747_ = lean_ctor_get(v_b_709_, 0);
lean_dec(v_unused_747_);
v___x_719_ = v_b_709_;
v_isShared_720_ = v_isSharedCheck_746_;
goto v_resetjp_718_;
}
else
{
lean_inc(v_snd_717_);
lean_dec(v_b_709_);
v___x_719_ = lean_box(0);
v_isShared_720_ = v_isSharedCheck_746_;
goto v_resetjp_718_;
}
v_resetjp_718_:
{
lean_object* v___x_721_; lean_object* v_a_723_; lean_object* v_a_731_; lean_object* v___y_732_; uint8_t v___y_733_; 
v___x_721_ = lean_box(0);
v_a_731_ = lean_array_uget_borrowed(v_as_706_, v_i_708_);
lean_inc(v_a_731_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_705_, v_a_731_, v___y_710_, v___y_711_, v___y_712_, v___y_713_);
v___y_732_ = _res.v0;
v___y_733_ = _res.v1;
}
if (v___y_733_ == 0)
{
uint8_t v___x_734_; 
v___x_734_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_732_);
if (v___x_734_ == 0)
{
lean_dec(v___y_732_);
v_a_723_ = v_snd_717_;
goto v___jp_722_;
}
else
{
lean_object* v___y_735_; uint8_t v___y_736_; 
lean_inc(v___y_732_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_isIntNatENode(v___y_732_, v___y_710_, v___y_711_, v___y_712_, v___y_713_);
v___y_735_ = _res.v0;
v___y_736_ = _res.v1;
}
if (v___y_736_ == 0)
{
uint8_t v___x_737_; 
v___x_737_ = lean_unbox(v___y_735_);
lean_dec(v___y_735_);
if (v___x_737_ == 0)
{
lean_dec(v___y_732_);
v_a_723_ = v_snd_717_;
goto v___jp_722_;
}
else
{
lean_object* v_self_738_; lean_object* v___y_739_; uint8_t v___y_740_; 
v_self_738_ = lean_ctor_get(v___y_732_, 0);
lean_inc_ref_n(v_self_738_, 2);
lean_dec(v___y_732_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getAssignment_x3f(v_goal_705_, v_self_738_, v___y_710_, v___y_711_, v___y_712_, v___y_713_);
v___y_739_ = _res.v0;
v___y_740_ = _res.v1;
}
if (v___y_740_ == 0)
{
if (lean_obj_tag(v___y_739_) == 1)
{
lean_object* v_val_741_; lean_object* v___x_742_; 
v_val_741_ = lean_ctor_get(v___y_739_, 0);
lean_inc(v_val_741_);
lean_dec_ref_known(v___y_739_, 1);
lean_inc_ref(v_goal_705_);
v___x_742_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_705_, v_self_738_, v_val_741_, v_snd_717_);
v_a_723_ = v___x_742_;
goto v___jp_722_;
}
else
{
lean_dec(v___y_739_);
lean_dec_ref(v_self_738_);
v_a_723_ = v_snd_717_;
goto v___jp_722_;
}
}
else
{
uint8_t v_tag_743_; 
lean_dec_ref(v_self_738_);
lean_del_object(v___x_719_);
lean_dec(v_snd_717_);
lean_dec_ref(v_goal_705_);
v_tag_743_ = 1;
struct lean_results_1 _res = {v___y_739_, v_tag_743_};
return _res;
}
}
}
else
{
uint8_t v_tag_744_; 
lean_dec(v___y_732_);
lean_del_object(v___x_719_);
lean_dec(v_snd_717_);
lean_dec_ref(v_goal_705_);
v_tag_744_ = 1;
struct lean_results_1 _res = {v___y_735_, v_tag_744_};
return _res;
}
}
}
else
{
uint8_t v_tag_745_; 
lean_del_object(v___x_719_);
lean_dec(v_snd_717_);
lean_dec_ref(v_goal_705_);
v_tag_745_ = 1;
struct lean_results_1 _res = {v___y_732_, v_tag_745_};
return _res;
}
v___jp_722_:
{
lean_object* v___x_725_; 
if (v_isShared_720_ == 0)
{
lean_ctor_set(v___x_719_, 1, v_a_723_);
lean_ctor_set(v___x_719_, 0, v___x_721_);
v___x_725_ = v___x_719_;
goto v_reusejp_724_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v___x_721_);
lean_ctor_set(v_reuseFailAlloc_730_, 1, v_a_723_);
v___x_725_ = v_reuseFailAlloc_730_;
goto v_reusejp_724_;
}
v_reusejp_724_:
{
size_t v___x_726_; size_t v___x_727_; 
v___x_726_ = ((size_t)1ULL);
v___x_727_ = lean_usize_add(v_i_708_, v___x_726_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__3_spec__6(v_goal_705_, v_as_706_, v_sz_707_, v___x_727_, v___x_725_, v___y_710_, v___y_711_, v___y_712_, v___y_713_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__3___boxed(lean_object* v_goal_748_, lean_object* v_as_749_, lean_object* v_sz_750_, lean_object* v_i_751_, lean_object* v_b_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_){
_start:
{
size_t v_sz_boxed_758_; size_t v_i_boxed_759_; lean_object* v_res_760_; 
v_sz_boxed_758_ = lean_unbox_usize(v_sz_750_);
lean_dec(v_sz_750_);
v_i_boxed_759_ = lean_unbox_usize(v_i_751_);
lean_dec(v_i_751_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__3(v_goal_748_, v_as_749_, v_sz_boxed_758_, v_i_boxed_759_, v_b_752_, v___y_753_, v___y_754_, v___y_755_, v___y_756_);
v_res_760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_760_, 0, _res.v0);
}
lean_dec(v___y_756_);
lean_dec_ref(v___y_755_);
lean_dec(v___y_754_);
lean_dec_ref(v___y_753_);
lean_dec_ref(v_as_749_);
return v_res_760_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1(lean_object* v_goal_761_, lean_object* v_t_762_, lean_object* v_init_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_){
_start:
{
lean_object* v_root_769_; lean_object* v_tail_770_; lean_object* v___y_771_; uint8_t v___y_772_; 
v_root_769_ = lean_ctor_get(v_t_762_, 0);
v_tail_770_ = lean_ctor_get(v_t_762_, 1);
lean_inc_ref(v_goal_761_);
lean_inc_ref(v_init_763_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__2(v_init_763_, v_goal_761_, v_root_769_, v_init_763_, v___y_764_, v___y_765_, v___y_766_, v___y_767_);
v___y_771_ = _res.v0;
v___y_772_ = _res.v1;
}
lean_dec_ref(v_init_763_);
if (v___y_772_ == 0)
{
if (lean_obj_tag(v___y_771_) == 0)
{
lean_object* v_a_773_; uint8_t v_tag_774_; 
lean_dec_ref(v_goal_761_);
v_a_773_ = lean_ctor_get(v___y_771_, 0);
lean_inc(v_a_773_);
lean_dec_ref_known(v___y_771_, 1);
v_tag_774_ = 0;
struct lean_results_1 _res = {v_a_773_, v_tag_774_};
return _res;
}
else
{
lean_object* v_a_775_; lean_object* v___x_776_; lean_object* v___x_777_; size_t v_sz_778_; size_t v___x_779_; lean_object* v___y_780_; uint8_t v___y_781_; 
v_a_775_ = lean_ctor_get(v___y_771_, 0);
lean_inc(v_a_775_);
lean_dec_ref_known(v___y_771_, 1);
v___x_776_ = lean_box(0);
v___x_777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_777_, 0, v___x_776_);
lean_ctor_set(v___x_777_, 1, v_a_775_);
v_sz_778_ = lean_array_size(v_tail_770_);
v___x_779_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1_spec__3(v_goal_761_, v_tail_770_, v_sz_778_, v___x_779_, v___x_777_, v___y_764_, v___y_765_, v___y_766_, v___y_767_);
v___y_780_ = _res.v0;
v___y_781_ = _res.v1;
}
if (v___y_781_ == 0)
{
lean_object* v_fst_782_; 
v_fst_782_ = lean_ctor_get(v___y_780_, 0);
if (!lean_is_scalar(v_fst_782_))
{
lean_object* v_val_785_; uint8_t v_tag_786_; 
lean_inc_ref(v_fst_782_);
lean_dec(v___y_780_);
v_val_785_ = lean_ctor_get(v_fst_782_, 0);
lean_inc(v_val_785_);
lean_dec_ref_known(v_fst_782_, 1);
v_tag_786_ = 0;
struct lean_results_1 _res = {v_val_785_, v_tag_786_};
return _res;
}
else
{
lean_object* v_snd_783_; uint8_t v_tag_784_; 
v_snd_783_ = lean_ctor_get(v___y_780_, 1);
lean_inc(v_snd_783_);
lean_dec(v___y_780_);
v_tag_784_ = 0;
struct lean_results_1 _res = {v_snd_783_, v_tag_784_};
return _res;
}
}
else
{
uint8_t v_tag_787_; 
v_tag_787_ = 1;
struct lean_results_1 _res = {v___y_780_, v_tag_787_};
return _res;
}
}
}
else
{
uint8_t v_tag_788_; 
lean_dec_ref(v_goal_761_);
v_tag_788_ = 1;
struct lean_results_1 _res = {v___y_771_, v_tag_788_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1___boxed(lean_object* v_goal_789_, lean_object* v_t_790_, lean_object* v_init_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_){
_start:
{
lean_object* v_res_797_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1(v_goal_789_, v_t_790_, v_init_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_);
v_res_797_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_797_, 0, _res.v0);
}
lean_dec(v___y_795_);
lean_dec_ref(v___y_794_);
lean_dec(v___y_793_);
lean_dec_ref(v___y_792_);
lean_dec_ref(v_t_790_);
return v_res_797_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0_spec__0___redArg(lean_object* v_a_798_, lean_object* v_x_799_){
_start:
{
if (!lean_is_scalar(v_x_799_))
{
lean_object* v_key_801_; lean_object* v_value_802_; lean_object* v_tail_803_; uint8_t v___x_804_; 
v_key_801_ = lean_ctor_get(v_x_799_, 0);
v_value_802_ = lean_ctor_get(v_x_799_, 1);
v_tail_803_ = lean_ctor_get(v_x_799_, 2);
v___x_804_ = lean_expr_eqv(v_key_801_, v_a_798_);
if (v___x_804_ == 0)
{
v_x_799_ = v_tail_803_;
goto _start;
}
else
{
lean_object* v___x_806_; 
lean_inc(v_value_802_);
v___x_806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_806_, 0, v_value_802_);
return v___x_806_;
}
}
else
{
lean_object* v___x_800_; 
v___x_800_ = lean_box(0);
return v___x_800_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0_spec__0___redArg___boxed(lean_object* v_a_807_, lean_object* v_x_808_){
_start:
{
lean_object* v_res_809_; 
v_res_809_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0_spec__0___redArg(v_a_807_, v_x_808_);
lean_dec(v_x_808_);
lean_dec_ref(v_a_807_);
return v_res_809_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0___redArg(lean_object* v_m_810_, lean_object* v_a_811_){
_start:
{
lean_object* v_buckets_812_; lean_object* v___x_813_; uint64_t v___x_814_; uint64_t v___x_815_; uint64_t v___x_816_; uint64_t v_fold_817_; uint64_t v___x_818_; uint64_t v___x_819_; uint64_t v___x_820_; size_t v___x_821_; size_t v___x_822_; size_t v___x_823_; size_t v___x_824_; size_t v___x_825_; lean_object* v___x_826_; lean_object* v___x_827_; 
v_buckets_812_ = lean_ctor_get(v_m_810_, 1);
v___x_813_ = lean_array_get_size(v_buckets_812_);
v___x_814_ = l_Lean_Expr_hash(v_a_811_);
v___x_815_ = 32ULL;
v___x_816_ = lean_uint64_shift_right(v___x_814_, v___x_815_);
v_fold_817_ = lean_uint64_xor(v___x_814_, v___x_816_);
v___x_818_ = 16ULL;
v___x_819_ = lean_uint64_shift_right(v_fold_817_, v___x_818_);
v___x_820_ = lean_uint64_xor(v_fold_817_, v___x_819_);
v___x_821_ = lean_uint64_to_usize(v___x_820_);
v___x_822_ = lean_usize_of_nat(v___x_813_);
v___x_823_ = ((size_t)1ULL);
v___x_824_ = lean_usize_sub(v___x_822_, v___x_823_);
v___x_825_ = lean_usize_land(v___x_821_, v___x_824_);
v___x_826_ = lean_array_uget_borrowed(v_buckets_812_, v___x_825_);
v___x_827_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0_spec__0___redArg(v_a_811_, v___x_826_);
return v___x_827_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0___redArg___boxed(lean_object* v_m_828_, lean_object* v_a_829_){
_start:
{
lean_object* v_res_830_; 
v_res_830_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0___redArg(v_m_828_, v_a_829_);
lean_dec_ref(v_a_829_);
lean_dec_ref(v_m_828_);
return v_res_830_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__2(lean_object* v_goal_831_, lean_object* v_as_832_, size_t v_sz_833_, size_t v_i_834_, lean_object* v_b_835_, lean_object* v___y_836_, lean_object* v___y_837_, lean_object* v___y_838_, lean_object* v___y_839_){
_start:
{
lean_object* v_a_842_; uint8_t v___x_847_; 
v___x_847_ = lean_usize_dec_lt(v_i_834_, v_sz_833_);
if (v___x_847_ == 0)
{
uint8_t v_tag_848_; 
lean_dec_ref(v_goal_831_);
v_tag_848_ = 0;
struct lean_results_1 _res = {v_b_835_, v_tag_848_};
return _res;
}
else
{
lean_object* v_a_849_; lean_object* v___y_850_; uint8_t v___y_851_; 
v_a_849_ = lean_array_uget_borrowed(v_as_832_, v_i_834_);
lean_inc(v_a_849_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_831_, v_a_849_, v___y_836_, v___y_837_, v___y_838_, v___y_839_);
v___y_850_ = _res.v0;
v___y_851_ = _res.v1;
}
if (v___y_851_ == 0)
{
lean_object* v_self_852_; lean_object* v___x_853_; 
v_self_852_ = lean_ctor_get(v___y_850_, 0);
lean_inc_ref(v_self_852_);
lean_dec(v___y_850_);
v___x_853_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model_0__Lean_Meta_Grind_Arith_Cutsat_natCastToInt_x3f(v_self_852_);
if (lean_obj_tag(v___x_853_) == 1)
{
lean_object* v_val_854_; lean_object* v___x_855_; 
v_val_854_ = lean_ctor_get(v___x_853_, 0);
lean_inc(v_val_854_);
lean_dec_ref_known(v___x_853_, 1);
v___x_855_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0___redArg(v_b_835_, v_val_854_);
if (!lean_is_scalar(v___x_855_))
{
lean_dec_ref_known(v___x_855_, 1);
lean_dec(v_val_854_);
lean_dec_ref(v_self_852_);
v_a_842_ = v_b_835_;
goto v___jp_841_;
}
else
{
lean_object* v___x_856_; 
v___x_856_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0___redArg(v_b_835_, v_self_852_);
lean_dec_ref(v_self_852_);
if (lean_obj_tag(v___x_856_) == 1)
{
lean_object* v_val_857_; lean_object* v___x_858_; 
v_val_857_ = lean_ctor_get(v___x_856_, 0);
lean_inc(v_val_857_);
lean_dec_ref_known(v___x_856_, 1);
lean_inc_ref(v_goal_831_);
v___x_858_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_831_, v_val_854_, v_val_857_, v_b_835_);
v_a_842_ = v___x_858_;
goto v___jp_841_;
}
else
{
lean_dec(v___x_856_);
lean_dec(v_val_854_);
v_a_842_ = v_b_835_;
goto v___jp_841_;
}
}
}
else
{
lean_dec(v___x_853_);
lean_dec_ref(v_self_852_);
v_a_842_ = v_b_835_;
goto v___jp_841_;
}
}
else
{
uint8_t v_tag_859_; 
lean_dec_ref(v_b_835_);
lean_dec_ref(v_goal_831_);
v_tag_859_ = 1;
struct lean_results_1 _res = {v___y_850_, v_tag_859_};
return _res;
}
}
v___jp_841_:
{
size_t v___x_843_; size_t v___x_844_; 
v___x_843_ = ((size_t)1ULL);
v___x_844_ = lean_usize_add(v_i_834_, v___x_843_);
v_i_834_ = v___x_844_;
v_b_835_ = v_a_842_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__2___boxed(lean_object* v_goal_860_, lean_object* v_as_861_, lean_object* v_sz_862_, lean_object* v_i_863_, lean_object* v_b_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_){
_start:
{
size_t v_sz_boxed_870_; size_t v_i_boxed_871_; lean_object* v_res_872_; 
v_sz_boxed_870_ = lean_unbox_usize(v_sz_862_);
lean_dec(v_sz_862_);
v_i_boxed_871_ = lean_unbox_usize(v_i_863_);
lean_dec(v_i_863_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__2(v_goal_860_, v_as_861_, v_sz_boxed_870_, v_i_boxed_871_, v_b_864_, v___y_865_, v___y_866_, v___y_867_, v___y_868_);
v_res_872_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_872_, 0, _res.v0);
}
lean_dec(v___y_868_);
lean_dec_ref(v___y_867_);
lean_dec(v___y_866_);
lean_dec_ref(v___y_865_);
lean_dec_ref(v_as_861_);
return v_res_872_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__0(void){
_start:
{
lean_object* v___x_873_; lean_object* v___x_874_; lean_object* v___x_875_; 
v___x_873_ = lean_box(0);
v___x_874_ = lean_unsigned_to_nat(16u);
v___x_875_ = lean_mk_array(v___x_874_, v___x_873_);
return v___x_875_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__1(void){
_start:
{
lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v_model_878_; 
v___x_876_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__0);
v___x_877_ = lean_unsigned_to_nat(0u);
v_model_878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_model_878_, 0, v___x_877_);
lean_ctor_set(v_model_878_, 1, v___x_876_);
return v_model_878_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_mkModel(lean_object* v_goal_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_, lean_object* v_a_891_){
_start:
{
lean_object* v_toGoalState_893_; lean_object* v_exprs_894_; lean_object* v_model_895_; lean_object* v___y_896_; uint8_t v___y_897_; 
v_toGoalState_893_ = lean_ctor_get(v_goal_887_, 0);
v_exprs_894_ = lean_ctor_get(v_toGoalState_893_, 2);
v_model_895_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__1);
lean_inc_ref(v_goal_887_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__1(v_goal_887_, v_exprs_894_, v_model_895_, v_a_888_, v_a_889_, v_a_890_, v_a_891_);
v___y_896_ = _res.v0;
v___y_897_ = _res.v1;
}
if (v___y_897_ == 0)
{
lean_object* v___x_898_; lean_object* v___x_899_; size_t v_sz_900_; size_t v___x_901_; lean_object* v___y_902_; uint8_t v___y_903_; 
v___x_898_ = l_Lean_PersistentArray_toArray___redArg(v_exprs_894_);
v___x_899_ = l_Array_reverse___redArg(v___x_898_);
v_sz_900_ = lean_array_size(v___x_899_);
v___x_901_ = ((size_t)0ULL);
lean_inc_ref(v_goal_887_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__2(v_goal_887_, v___x_899_, v_sz_900_, v___x_901_, v___y_896_, v_a_888_, v_a_889_, v_a_890_, v_a_891_);
v___y_902_ = _res.v0;
v___y_903_ = _res.v1;
}
lean_dec_ref(v___x_899_);
if (v___y_903_ == 0)
{
lean_object* v___x_904_; lean_object* v___y_905_; uint8_t v___y_906_; 
v___x_904_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__2));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_finalizeModel(v_goal_887_, v___x_904_, v___y_902_, v_a_888_, v_a_889_, v_a_890_, v_a_891_);
v___y_905_ = _res.v0;
v___y_906_ = _res.v1;
}
if (v___y_906_ == 0)
{
lean_object* v___x_907_; lean_object* v___y_908_; uint8_t v___y_909_; 
v___x_907_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_mkModel___closed__6));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_traceModel(v___x_907_, v___y_905_, v_a_888_, v_a_889_, v_a_890_, v_a_891_);
v___y_908_ = _res.v0;
v___y_909_ = _res.v1;
}
if (v___y_909_ == 0)
{
uint8_t v_tag_910_; 
lean_dec(v___y_908_);
v_tag_910_ = 0;
struct lean_results_1 _res = {v___y_905_, v_tag_910_};
return _res;
}
else
{
uint8_t v_tag_911_; 
lean_dec(v___y_905_);
v_tag_911_ = 1;
struct lean_results_1 _res = {v___y_908_, v_tag_911_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_905_, v___y_906_};
return _res;
}
}
else
{
uint8_t v_tag_912_; 
lean_dec_ref(v_goal_887_);
v_tag_912_ = 1;
struct lean_results_1 _res = {v___y_902_, v_tag_912_};
return _res;
}
}
else
{
uint8_t v_tag_913_; 
lean_dec_ref(v_goal_887_);
v_tag_913_ = 1;
struct lean_results_1 _res = {v___y_896_, v_tag_913_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkModel___boxed(lean_object* v_goal_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_){
_start:
{
lean_object* v_res_920_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_mkModel(v_goal_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_);
v_res_920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_920_, 0, _res.v0);
}
lean_dec(v_a_918_);
lean_dec_ref(v_a_917_);
lean_dec(v_a_916_);
lean_dec_ref(v_a_915_);
return v_res_920_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0(lean_object* v_00_u03b2_921_, lean_object* v_m_922_, lean_object* v_a_923_){
_start:
{
lean_object* v___x_924_; 
v___x_924_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0___redArg(v_m_922_, v_a_923_);
return v___x_924_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0___boxed(lean_object* v_00_u03b2_925_, lean_object* v_m_926_, lean_object* v_a_927_){
_start:
{
lean_object* v_res_928_; 
v_res_928_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0(v_00_u03b2_925_, v_m_926_, v_a_927_);
lean_dec_ref(v_a_927_);
lean_dec_ref(v_m_926_);
return v_res_928_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0_spec__0(lean_object* v_00_u03b2_929_, lean_object* v_a_930_, lean_object* v_x_931_){
_start:
{
lean_object* v___x_932_; 
v___x_932_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0_spec__0___redArg(v_a_930_, v_x_931_);
return v___x_932_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0_spec__0___boxed(lean_object* v_00_u03b2_933_, lean_object* v_a_934_, lean_object* v_x_935_){
_start:
{
lean_object* v_res_936_; 
v_res_936_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_mkModel_spec__0_spec__0(v_00_u03b2_933_, v_a_934_, v_x_935_);
lean_dec(v_x_935_);
lean_dec_ref(v_a_934_);
return v_res_936_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_ModelUtil(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_ModelUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_ModelUtil(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_ModelUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Model(builtin);
}
#ifdef __cplusplus
}
#endif
