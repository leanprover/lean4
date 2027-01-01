// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Linear.Model
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Linear.Types import Lean.Meta.Tactic.Grind.Arith.Linear.Reify import Lean.Meta.Tactic.Grind.Arith.ModelUtil import Init.Grind.Module.Envelope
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
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_Linear_isAddInst(lean_object*, lean_object*);
lean_object* l_Rat_add(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_Linear_isSubInst(lean_object*, lean_object*);
lean_object* l_Rat_sub(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_Linear_isHomoMulInst(lean_object*, lean_object*);
lean_object* l_Rat_mul(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_Linear_isSMulIntInst(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_Linear_isSMulNatInst(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Rat_ofInt(lean_object*);
struct lean_results_1 l_Lean_Meta_getIntValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_Linear_isNegInst(lean_object*, lean_object*);
lean_object* l_Rat_neg(lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_Linear_isZeroInst(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_assignEqc(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Goal_getENode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_ENode_isRoot(lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_instInhabitedRat;
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Linear_instInhabitedStruct_default;
extern lean_object* l_Lean_Meta_Grind_Arith_Linear_linearExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_getStateCoreImpl___redArg(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_finalizeModel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_traceModel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getAssignment_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getAssignment_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "IntModule"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "OfNatModule"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "toQ"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(74, 53, 51, 211, 82, 161, 6, 157)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__5_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(100, 80, 29, 215, 2, 174, 123, 91)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__5_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Zero"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zero"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(192, 171, 244, 106, 217, 72, 118, 253)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__1_value),LEAN_SCALAR_PTR_LITERAL(172, 37, 33, 120, 251, 36, 203, 36)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__3_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__6_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__7_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "HSMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "hSMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__9_value),LEAN_SCALAR_PTR_LITERAL(226, 107, 25, 48, 80, 144, 236, 217)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__10_value),LEAN_SCALAR_PTR_LITERAL(23, 127, 6, 115, 121, 139, 223, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__12_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__13_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__15_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__16_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__15_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__16_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__17_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__18_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__19_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__18_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__20_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__19_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__20_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__21;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__22;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go_spec__0_spec__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_evalTerm_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_evalTerm_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__4_spec__10(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__8_spec__10(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__8(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__7(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__1;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "linarith"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "model"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__2_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__3_value),LEAN_SCALAR_PTR_LITERAL(152, 135, 131, 0, 162, 156, 15, 149)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__4_value),LEAN_SCALAR_PTR_LITERAL(44, 255, 209, 221, 117, 20, 143, 66)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_mkModel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_mkModel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_1_, lean_object* v_vals_2_, lean_object* v_k_3_, lean_object* v_miss_4_, size_t v_i_5_){
_start:
{
size_t v___x_6_; uint8_t v___x_7_; 
v___x_6_ = lean_array_size(v_keys_1_);
v___x_7_ = lean_usize_dec_lt(v_i_5_, v___x_6_);
if (v___x_7_ == 0)
{
lean_inc(v_miss_4_);
return v_miss_4_;
}
else
{
lean_object* v_key_8_; size_t v___x_9_; size_t v___x_10_; uint8_t v___x_11_; 
v_key_8_ = lean_array_uget_borrowed(v_keys_1_, v_i_5_);
v___x_9_ = lean_ptr_addr(v_k_3_);
v___x_10_ = lean_ptr_addr(v_key_8_);
v___x_11_ = lean_usize_dec_eq(v___x_9_, v___x_10_);
if (v___x_11_ == 0)
{
size_t v___x_12_; size_t v___x_13_; 
v___x_12_ = ((size_t)1ULL);
v___x_13_ = lean_usize_add(v_i_5_, v___x_12_);
v_i_5_ = v___x_13_;
goto _start;
}
else
{
lean_object* v___x_15_; lean_object* v___x_16_; 
v___x_15_ = lean_array_uget_borrowed(v_vals_2_, v_i_5_);
lean_inc(v___x_15_);
v___x_16_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_16_, 0, v___x_15_);
return v___x_16_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_17_, lean_object* v_vals_18_, lean_object* v_k_19_, lean_object* v_miss_20_, lean_object* v_i_21_){
_start:
{
size_t v_i_boxed_22_; lean_object* v_res_23_; 
v_i_boxed_22_ = lean_unbox_usize(v_i_21_);
lean_dec(v_i_21_);
v_res_23_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0_spec__1___redArg(v_keys_17_, v_vals_18_, v_k_19_, v_miss_20_, v_i_boxed_22_);
lean_dec(v_miss_20_);
lean_dec_ref(v_k_19_);
lean_dec_ref(v_vals_18_);
lean_dec_ref(v_keys_17_);
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0___redArg(lean_object* v_x_24_, size_t v_x_25_, lean_object* v_x_26_){
_start:
{
if (lean_ptr_tag(v_x_24_) == 0)
{
lean_object* v_es_27_; lean_object* v___x_28_; size_t v___x_29_; size_t v___x_30_; lean_object* v_j_31_; lean_object* v___x_32_; 
v_es_27_ = lean_ctor_get(v_x_24_, 0);
v___x_28_ = lean_box(2);
v___x_29_ = ((size_t)31ULL);
v___x_30_ = lean_usize_land(v_x_25_, v___x_29_);
v_j_31_ = lean_usize_to_nat(v___x_30_);
v___x_32_ = lean_array_get_borrowed(v___x_28_, v_es_27_, v_j_31_);
lean_dec(v_j_31_);
switch(lean_obj_tag(v___x_32_))
{
case 0:
{
lean_object* v_key_33_; lean_object* v_val_34_; size_t v___x_35_; size_t v___x_36_; uint8_t v___x_37_; 
v_key_33_ = lean_ctor_get(v___x_32_, 0);
v_val_34_ = lean_ctor_get(v___x_32_, 1);
v___x_35_ = lean_ptr_addr(v_x_26_);
v___x_36_ = lean_ptr_addr(v_key_33_);
v___x_37_ = lean_usize_dec_eq(v___x_35_, v___x_36_);
if (v___x_37_ == 0)
{
lean_object* v___x_38_; 
v___x_38_ = lean_box(0);
return v___x_38_;
}
else
{
lean_object* v___x_39_; 
lean_inc(v_val_34_);
v___x_39_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_39_, 0, v_val_34_);
return v___x_39_;
}
}
case 1:
{
lean_object* v_node_40_; size_t v___x_41_; size_t v___x_42_; 
v_node_40_ = lean_ctor_get(v___x_32_, 0);
v___x_41_ = ((size_t)5ULL);
v___x_42_ = lean_usize_shift_right(v_x_25_, v___x_41_);
v_x_24_ = v_node_40_;
v_x_25_ = v___x_42_;
goto _start;
}
case 2:
{
lean_object* v___x_44_; 
v___x_44_ = lean_box(0);
return v___x_44_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_45_; lean_object* v_vs_46_; lean_object* v___x_47_; size_t v_i_48_; lean_object* v___x_49_; 
v_ks_45_ = lean_ctor_get(v_x_24_, 0);
v_vs_46_ = lean_ctor_get(v_x_24_, 1);
v___x_47_ = lean_box(0);
v_i_48_ = ((size_t)0ULL);
v___x_49_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0_spec__1___redArg(v_ks_45_, v_vs_46_, v_x_26_, v___x_47_, v_i_48_);
return v___x_49_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_50_, lean_object* v_x_51_, lean_object* v_x_52_){
_start:
{
size_t v_x_282__boxed_53_; lean_object* v_res_54_; 
v_x_282__boxed_53_ = lean_unbox_usize(v_x_51_);
lean_dec(v_x_51_);
v_res_54_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0___redArg(v_x_50_, v_x_282__boxed_53_, v_x_52_);
lean_dec_ref(v_x_52_);
lean_dec_ref(v_x_50_);
return v_res_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0___redArg(lean_object* v_x_55_, lean_object* v_x_56_){
_start:
{
size_t v___x_57_; size_t v___x_58_; size_t v___x_59_; uint64_t v___x_60_; size_t v___x_61_; lean_object* v___x_62_; 
v___x_57_ = lean_ptr_addr(v_x_56_);
v___x_58_ = ((size_t)3ULL);
v___x_59_ = lean_usize_shift_right(v___x_57_, v___x_58_);
v___x_60_ = lean_usize_to_uint64(v___x_59_);
v___x_61_ = lean_uint64_to_usize(v___x_60_);
v___x_62_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0___redArg(v_x_55_, v___x_61_, v_x_56_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0___redArg___boxed(lean_object* v_x_63_, lean_object* v_x_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0___redArg(v_x_63_, v_x_64_);
lean_dec_ref(v_x_64_);
lean_dec_ref(v_x_63_);
return v_res_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getAssignment_x3f(lean_object* v_s_66_, lean_object* v_e_67_){
_start:
{
lean_object* v_varMap_68_; lean_object* v_assignment_69_; lean_object* v___x_70_; 
v_varMap_68_ = lean_ctor_get(v_s_66_, 31);
v_assignment_69_ = lean_ctor_get(v_s_66_, 35);
v___x_70_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0___redArg(v_varMap_68_, v_e_67_);
if (lean_obj_tag(v___x_70_) == 1)
{
lean_object* v_val_71_; lean_object* v___x_73_; uint8_t v_isShared_74_; uint8_t v_isSharedCheck_83_; 
v_val_71_ = lean_ctor_get(v___x_70_, 0);
v_isSharedCheck_83_ = !lean_is_exclusive(v___x_70_);
if (v_isSharedCheck_83_ == 0)
{
v___x_73_ = v___x_70_;
v_isShared_74_ = v_isSharedCheck_83_;
goto v_resetjp_72_;
}
else
{
lean_inc(v_val_71_);
lean_dec(v___x_70_);
v___x_73_ = lean_box(0);
v_isShared_74_ = v_isSharedCheck_83_;
goto v_resetjp_72_;
}
v_resetjp_72_:
{
lean_object* v_size_75_; uint8_t v___x_76_; 
v_size_75_ = lean_ctor_get(v_assignment_69_, 2);
v___x_76_ = lean_nat_dec_lt(v_val_71_, v_size_75_);
if (v___x_76_ == 0)
{
lean_object* v___x_77_; 
lean_del_object(v___x_73_);
lean_dec(v_val_71_);
v___x_77_ = lean_box(0);
return v___x_77_;
}
else
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_81_; 
v___x_78_ = l_instInhabitedRat;
v___x_79_ = l_Lean_PersistentArray_get_x21___redArg(v___x_78_, v_assignment_69_, v_val_71_);
lean_dec(v_val_71_);
if (v_isShared_74_ == 0)
{
lean_ctor_set(v___x_73_, 0, v___x_79_);
v___x_81_ = v___x_73_;
goto v_reusejp_80_;
}
else
{
lean_object* v_reuseFailAlloc_82_; 
v_reuseFailAlloc_82_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_82_, 0, v___x_79_);
v___x_81_ = v_reuseFailAlloc_82_;
goto v_reusejp_80_;
}
v_reusejp_80_:
{
return v___x_81_;
}
}
}
}
else
{
lean_object* v___x_84_; 
lean_dec(v___x_70_);
v___x_84_ = lean_box(0);
return v___x_84_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getAssignment_x3f___boxed(lean_object* v_s_85_, lean_object* v_e_86_){
_start:
{
lean_object* v_res_87_; 
v_res_87_ = l_Lean_Meta_Grind_Arith_Linear_getAssignment_x3f(v_s_85_, v_e_86_);
lean_dec_ref(v_e_86_);
lean_dec_ref(v_s_85_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0(lean_object* v_00_u03b2_88_, lean_object* v_x_89_, lean_object* v_x_90_){
_start:
{
lean_object* v___x_91_; 
v___x_91_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0___redArg(v_x_89_, v_x_90_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0___boxed(lean_object* v_00_u03b2_92_, lean_object* v_x_93_, lean_object* v_x_94_){
_start:
{
lean_object* v_res_95_; 
v_res_95_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0(v_00_u03b2_92_, v_x_93_, v_x_94_);
lean_dec_ref(v_x_94_);
lean_dec_ref(v_x_93_);
return v_res_95_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0(lean_object* v_00_u03b2_96_, lean_object* v_x_97_, size_t v_x_98_, lean_object* v_x_99_){
_start:
{
lean_object* v___x_100_; 
v___x_100_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0___redArg(v_x_97_, v_x_98_, v_x_99_);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_101_, lean_object* v_x_102_, lean_object* v_x_103_, lean_object* v_x_104_){
_start:
{
size_t v_x_387__boxed_105_; lean_object* v_res_106_; 
v_x_387__boxed_105_ = lean_unbox_usize(v_x_103_);
lean_dec(v_x_103_);
v_res_106_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0(v_00_u03b2_101_, v_x_102_, v_x_387__boxed_105_, v_x_104_);
lean_dec_ref(v_x_104_);
lean_dec_ref(v_x_102_);
return v_res_106_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_107_, lean_object* v_keys_108_, lean_object* v_vals_109_, lean_object* v_heq_110_, lean_object* v_k_111_, lean_object* v_miss_112_, size_t v_i_113_){
_start:
{
lean_object* v___x_114_; 
v___x_114_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0_spec__1___redArg(v_keys_108_, v_vals_109_, v_k_111_, v_miss_112_, v_i_113_);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_115_, lean_object* v_keys_116_, lean_object* v_vals_117_, lean_object* v_heq_118_, lean_object* v_k_119_, lean_object* v_miss_120_, lean_object* v_i_121_){
_start:
{
size_t v_i_boxed_122_; lean_object* v_res_123_; 
v_i_boxed_122_ = lean_unbox_usize(v_i_121_);
lean_dec(v_i_121_);
v_res_123_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getAssignment_x3f_spec__0_spec__0_spec__1(v_00_u03b2_115_, v_keys_116_, v_vals_117_, v_heq_118_, v_k_119_, v_miss_120_, v_i_boxed_122_);
lean_dec(v_miss_120_);
lean_dec_ref(v_k_119_);
lean_dec_ref(v_vals_117_);
lean_dec_ref(v_keys_116_);
return v_res_123_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType___lam__0(lean_object* v_self_124_, lean_object* v_type_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_){
_start:
{
lean_object* v___x_131_; 
v___x_131_ = lean_infer_type(v_self_124_, v___y_126_, v___y_127_, v___y_128_, v___y_129_);
if (lean_ptr_tag(v___x_131_) == 0)
{
lean_object* v_a_132_; 
v_a_132_ = lean_ctor_get(v___x_131_, 0);
lean_inc(v_a_132_);
lean_dec_ref_known(v___x_131_, 1);
return l_Lean_Meta_isExprDefEq(v_a_132_, v_type_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_);
}
else
{
lean_object* v_a_135_; uint8_t v_tag_136_; 
lean_dec_ref(v_type_125_);
v_a_135_ = lean_ctor_get(v___x_131_, 0);
lean_inc(v_a_135_);
lean_dec_ref_known(v___x_131_, 1);
v_tag_136_ = 1;
struct lean_results_1 _res = {v_a_135_, v_tag_136_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType___lam__0___boxed(lean_object* v_self_137_, lean_object* v_type_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_){
_start:
{
lean_object* v_res_144_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType___lam__0(v_self_137_, v_type_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_);
v_res_144_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_144_, 0, _res.v0);
}
lean_dec(v___y_142_);
lean_dec_ref(v___y_141_);
lean_dec(v___y_140_);
lean_dec_ref(v___y_139_);
return v_res_144_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType(lean_object* v_type_145_, lean_object* v_n_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_){
_start:
{
lean_object* v___y_153_; lean_object* v_self_158_; lean_object* v___x_159_; uint8_t v_transparency_160_; uint8_t v___x_161_; uint8_t v___x_162_; 
v_self_158_ = lean_ctor_get(v_n_146_, 0);
lean_inc_ref(v_self_158_);
lean_dec_ref(v_n_146_);
v___x_159_ = l_Lean_Meta_Context_config(v_a_147_);
v_transparency_160_ = lean_ctor_get_uint8(v___x_159_, 9);
lean_dec_ref(v___x_159_);
v___x_161_ = 1;
v___x_162_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_160_, v___x_161_);
if (v___x_162_ == 0)
{
lean_object* v_keyedConfig_163_; uint8_t v_trackZetaDelta_164_; lean_object* v_zetaDeltaSet_165_; lean_object* v_lctx_166_; lean_object* v_localInstances_167_; lean_object* v_defEqCtx_x3f_168_; lean_object* v_synthPendingDepth_169_; lean_object* v_customCanUnfoldPredicate_x3f_170_; uint8_t v_univApprox_171_; uint8_t v_inTypeClassResolution_172_; uint8_t v_cacheInferType_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
v_keyedConfig_163_ = lean_ctor_get(v_a_147_, 0);
v_trackZetaDelta_164_ = lean_ctor_get_uint8(v_a_147_, sizeof(void*)*7);
v_zetaDeltaSet_165_ = lean_ctor_get(v_a_147_, 1);
v_lctx_166_ = lean_ctor_get(v_a_147_, 2);
v_localInstances_167_ = lean_ctor_get(v_a_147_, 3);
v_defEqCtx_x3f_168_ = lean_ctor_get(v_a_147_, 4);
v_synthPendingDepth_169_ = lean_ctor_get(v_a_147_, 5);
v_customCanUnfoldPredicate_x3f_170_ = lean_ctor_get(v_a_147_, 6);
v_univApprox_171_ = lean_ctor_get_uint8(v_a_147_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_172_ = lean_ctor_get_uint8(v_a_147_, sizeof(void*)*7 + 2);
v_cacheInferType_173_ = lean_ctor_get_uint8(v_a_147_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_163_);
v___x_174_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_161_, v_keyedConfig_163_);
lean_inc(v_customCanUnfoldPredicate_x3f_170_);
lean_inc(v_synthPendingDepth_169_);
lean_inc(v_defEqCtx_x3f_168_);
lean_inc_ref(v_localInstances_167_);
lean_inc_ref(v_lctx_166_);
lean_inc(v_zetaDeltaSet_165_);
v___x_175_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_175_, 0, v___x_174_);
lean_ctor_set(v___x_175_, 1, v_zetaDeltaSet_165_);
lean_ctor_set(v___x_175_, 2, v_lctx_166_);
lean_ctor_set(v___x_175_, 3, v_localInstances_167_);
lean_ctor_set(v___x_175_, 4, v_defEqCtx_x3f_168_);
lean_ctor_set(v___x_175_, 5, v_synthPendingDepth_169_);
lean_ctor_set(v___x_175_, 6, v_customCanUnfoldPredicate_x3f_170_);
lean_ctor_set_uint8(v___x_175_, sizeof(void*)*7, v_trackZetaDelta_164_);
lean_ctor_set_uint8(v___x_175_, sizeof(void*)*7 + 1, v_univApprox_171_);
lean_ctor_set_uint8(v___x_175_, sizeof(void*)*7 + 2, v_inTypeClassResolution_172_);
lean_ctor_set_uint8(v___x_175_, sizeof(void*)*7 + 3, v_cacheInferType_173_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType___lam__0(v_self_158_, v_type_145_, v___x_175_, v_a_148_, v_a_149_, v_a_150_);
v___x_176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_176_, 0, _res.v0);
}
lean_dec_ref_known(v___x_175_, 7);
v___y_153_ = v___x_176_;
goto v___jp_152_;
}
else
{
lean_object* v___x_177_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType___lam__0(v_self_158_, v_type_145_, v_a_147_, v_a_148_, v_a_149_, v_a_150_);
v___x_177_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_177_, 0, _res.v0);
}
v___y_153_ = v___x_177_;
goto v___jp_152_;
}
v___jp_152_:
{
if (lean_ptr_tag(v___y_153_) == 0)
{
lean_object* v_a_154_; uint8_t v_tag_155_; 
v_a_154_ = lean_ctor_get(v___y_153_, 0);
lean_inc(v_a_154_);
lean_dec_ref_known(v___y_153_, 1);
v_tag_155_ = 0;
struct lean_results_1 _res = {v_a_154_, v_tag_155_};
return _res;
}
else
{
lean_object* v_a_156_; uint8_t v_tag_157_; 
v_a_156_ = lean_ctor_get(v___y_153_, 0);
lean_inc(v_a_156_);
lean_dec_ref_known(v___y_153_, 1);
v_tag_157_ = 1;
struct lean_results_1 _res = {v_a_156_, v_tag_157_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType___boxed(lean_object* v_type_178_, lean_object* v_n_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_){
_start:
{
lean_object* v_res_185_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType(v_type_178_, v_n_179_, v_a_180_, v_a_181_, v_a_182_, v_a_183_);
v_res_185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_185_, 0, _res.v0);
}
lean_dec(v_a_183_);
lean_dec_ref(v_a_182_);
lean_dec(v_a_181_);
lean_dec_ref(v_a_180_);
return v_res_185_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f(lean_object* v_e_197_){
_start:
{
lean_object* v___x_198_; uint8_t v___x_199_; 
v___x_198_ = l_Lean_Expr_cleanupAnnotations(v_e_197_);
v___x_199_ = l_Lean_Expr_isApp(v___x_198_);
if (v___x_199_ == 0)
{
lean_object* v___x_200_; 
lean_dec_ref(v___x_198_);
v___x_200_ = lean_box(0);
return v___x_200_;
}
else
{
lean_object* v___x_201_; uint8_t v___x_202_; 
v___x_201_ = l_Lean_Expr_appFnCleanup___redArg(v___x_198_);
v___x_202_ = l_Lean_Expr_isApp(v___x_201_);
if (v___x_202_ == 0)
{
lean_object* v___x_203_; 
lean_dec_ref(v___x_201_);
lean_dec_ref(v___x_198_);
v___x_203_ = lean_box(0);
return v___x_203_;
}
else
{
lean_object* v___x_204_; uint8_t v___x_205_; 
v___x_204_ = l_Lean_Expr_appFnCleanup___redArg(v___x_201_);
lean_dec_ref(v___x_201_);
v___x_205_ = l_Lean_Expr_isApp(v___x_204_);
if (v___x_205_ == 0)
{
lean_object* v___x_206_; 
lean_dec_ref(v___x_204_);
lean_dec_ref(v___x_198_);
v___x_206_ = lean_box(0);
return v___x_206_;
}
else
{
lean_object* v___x_207_; lean_object* v___x_208_; uint8_t v___x_209_; 
v___x_207_ = l_Lean_Expr_appFnCleanup___redArg(v___x_204_);
lean_dec_ref(v___x_204_);
v___x_208_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___closed__5));
v___x_209_ = l_Lean_Expr_isConstOf(v___x_207_, v___x_208_);
lean_dec_ref(v___x_207_);
if (v___x_209_ == 0)
{
lean_object* v___x_210_; 
lean_dec_ref(v___x_198_);
v___x_210_ = lean_box(0);
return v___x_210_;
}
else
{
lean_object* v_arg_211_; lean_object* v___x_212_; 
v_arg_211_ = lean_ctor_get(v___x_198_, 1);
lean_inc_ref(v_arg_211_);
lean_dec_ref(v___x_198_);
v___x_212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_212_, 0, v_arg_211_);
return v___x_212_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f___boxed(lean_object* v_e_213_){
_start:
{
lean_object* v_res_214_; 
v_res_214_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f(v_e_213_);
lean_dec_ref(v_e_213_);
return v_res_214_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go_spec__1(lean_object* v_a_215_){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = l_Rat_ofInt(v_a_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go_spec__0(lean_object* v_a_217_){
_start:
{
lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_218_ = lean_nat_to_int(v_a_217_);
v___x_219_ = l_Rat_ofInt(v___x_218_);
return v___x_219_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__21(void){
_start:
{
lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_255_ = lean_unsigned_to_nat(0u);
v___x_256_ = l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go_spec__0(v___x_255_);
return v___x_256_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__22(void){
_start:
{
lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_257_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__21, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__21_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__21);
v___x_258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_258_, 0, v___x_257_);
return v___x_258_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go(lean_object* v_s_259_, lean_object* v_val_x3f_260_, lean_object* v_e_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_){
_start:
{
lean_object* v___x_270_; 
lean_inc_ref(v_val_x3f_260_);
lean_inc_ref(v_e_261_);
v___x_270_ = lean_apply_1(v_val_x3f_260_, v_e_261_);
if (lean_obj_tag(v___x_270_) == 1)
{
uint8_t v_tag_271_; 
lean_dec_ref(v_e_261_);
lean_dec_ref(v_val_x3f_260_);
v_tag_271_ = 0;
struct lean_results_1 _res = {v___x_270_, v_tag_271_};
return _res;
}
else
{
lean_object* v___y_272_; uint8_t v___y_273_; 
lean_dec(v___x_270_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_261_, v_a_263_);
v___y_272_ = _res.v0;
v___y_273_ = _res.v1;
}
if (v___y_273_ == 0)
{
lean_object* v___x_274_; uint8_t v___x_275_; 
v___x_274_ = l_Lean_Expr_cleanupAnnotations(v___y_272_);
lean_dec(v___y_272_);
v___x_275_ = l_Lean_Expr_isApp(v___x_274_);
if (v___x_275_ == 0)
{
lean_dec_ref(v___x_274_);
lean_dec_ref(v_val_x3f_260_);
goto v___jp_267_;
}
else
{
lean_object* v___x_276_; uint8_t v___x_277_; 
v___x_276_ = l_Lean_Expr_appFnCleanup___redArg(v___x_274_);
v___x_277_ = l_Lean_Expr_isApp(v___x_276_);
if (v___x_277_ == 0)
{
lean_dec_ref(v___x_276_);
lean_dec_ref(v___x_274_);
lean_dec_ref(v_val_x3f_260_);
goto v___jp_267_;
}
else
{
lean_object* v_arg_278_; lean_object* v___x_279_; lean_object* v___x_280_; uint8_t v___x_281_; 
v_arg_278_ = lean_ctor_get(v___x_274_, 1);
lean_inc_ref(v_arg_278_);
lean_dec_ref(v___x_274_);
v___x_279_ = l_Lean_Expr_appFnCleanup___redArg(v___x_276_);
v___x_280_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__2));
v___x_281_ = l_Lean_Expr_isConstOf(v___x_279_, v___x_280_);
if (v___x_281_ == 0)
{
uint8_t v___x_282_; 
v___x_282_ = l_Lean_Expr_isApp(v___x_279_);
if (v___x_282_ == 0)
{
lean_dec_ref(v___x_279_);
lean_dec_ref(v_arg_278_);
lean_dec_ref(v___x_276_);
lean_dec_ref(v_val_x3f_260_);
goto v___jp_267_;
}
else
{
lean_object* v_arg_283_; lean_object* v___x_284_; lean_object* v___x_285_; uint8_t v___x_286_; 
v_arg_283_ = lean_ctor_get(v___x_276_, 1);
lean_inc_ref(v_arg_283_);
lean_dec_ref(v___x_276_);
v___x_284_ = l_Lean_Expr_appFnCleanup___redArg(v___x_279_);
v___x_285_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__5));
v___x_286_ = l_Lean_Expr_isConstOf(v___x_284_, v___x_285_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; uint8_t v___x_288_; 
v___x_287_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__8));
v___x_288_ = l_Lean_Expr_isConstOf(v___x_284_, v___x_287_);
if (v___x_288_ == 0)
{
uint8_t v___x_289_; 
v___x_289_ = l_Lean_Expr_isApp(v___x_284_);
if (v___x_289_ == 0)
{
lean_dec_ref(v___x_284_);
lean_dec_ref(v_arg_283_);
lean_dec_ref(v___x_279_);
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
goto v___jp_267_;
}
else
{
lean_object* v___x_290_; uint8_t v___x_291_; 
v___x_290_ = l_Lean_Expr_appFnCleanup___redArg(v___x_284_);
lean_dec_ref(v___x_284_);
v___x_291_ = l_Lean_Expr_isApp(v___x_290_);
if (v___x_291_ == 0)
{
lean_dec_ref(v___x_290_);
lean_dec_ref(v_arg_283_);
lean_dec_ref(v___x_279_);
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
goto v___jp_267_;
}
else
{
lean_object* v___x_292_; uint8_t v___x_293_; 
v___x_292_ = l_Lean_Expr_appFnCleanup___redArg(v___x_290_);
lean_dec_ref(v___x_290_);
v___x_293_ = l_Lean_Expr_isApp(v___x_292_);
if (v___x_293_ == 0)
{
lean_dec_ref(v___x_292_);
lean_dec_ref(v_arg_283_);
lean_dec_ref(v___x_279_);
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
goto v___jp_267_;
}
else
{
lean_object* v_arg_294_; lean_object* v___x_295_; lean_object* v___x_296_; uint8_t v___x_297_; 
v_arg_294_ = lean_ctor_get(v___x_279_, 1);
lean_inc_ref(v_arg_294_);
lean_dec_ref(v___x_279_);
v___x_295_ = l_Lean_Expr_appFnCleanup___redArg(v___x_292_);
lean_dec_ref(v___x_292_);
v___x_296_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__11));
v___x_297_ = l_Lean_Expr_isConstOf(v___x_295_, v___x_296_);
if (v___x_297_ == 0)
{
lean_object* v___x_298_; uint8_t v___x_299_; 
v___x_298_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__14));
v___x_299_ = l_Lean_Expr_isConstOf(v___x_295_, v___x_298_);
if (v___x_299_ == 0)
{
lean_object* v___x_300_; uint8_t v___x_301_; 
v___x_300_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__17));
v___x_301_ = l_Lean_Expr_isConstOf(v___x_295_, v___x_300_);
if (v___x_301_ == 0)
{
lean_object* v___x_302_; uint8_t v___x_303_; 
v___x_302_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__20));
v___x_303_ = l_Lean_Expr_isConstOf(v___x_295_, v___x_302_);
lean_dec_ref(v___x_295_);
if (v___x_303_ == 0)
{
lean_dec_ref(v_arg_294_);
lean_dec_ref(v_arg_283_);
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
goto v___jp_267_;
}
else
{
uint8_t v___x_304_; 
v___x_304_ = l_Lean_Meta_Grind_Arith_Linear_isAddInst(v_s_259_, v_arg_294_);
lean_dec_ref(v_arg_294_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; uint8_t v_tag_306_; 
lean_dec_ref(v_arg_283_);
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
v___x_305_ = lean_box(0);
v_tag_306_ = 0;
struct lean_results_1 _res = {v___x_305_, v_tag_306_};
return _res;
}
else
{
lean_object* v___y_307_; uint8_t v___y_308_; 
lean_inc_ref(v_val_x3f_260_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go(v_s_259_, v_val_x3f_260_, v_arg_283_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v___y_307_ = _res.v0;
v___y_308_ = _res.v1;
}
if (v___y_308_ == 0)
{
if (!lean_is_scalar(v___y_307_))
{
lean_object* v_val_309_; lean_object* v___y_310_; uint8_t v___y_311_; 
v_val_309_ = lean_ctor_get(v___y_307_, 0);
lean_inc(v_val_309_);
lean_dec_ref_known(v___y_307_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go(v_s_259_, v_val_x3f_260_, v_arg_278_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v___y_310_ = _res.v0;
v___y_311_ = _res.v1;
}
if (v___y_311_ == 0)
{
if (!lean_is_scalar(v___y_310_))
{
lean_object* v_val_312_; lean_object* v___x_314_; uint8_t v_isShared_315_; uint8_t v_isSharedCheck_321_; 
v_val_312_ = lean_ctor_get(v___y_310_, 0);
v_isSharedCheck_321_ = !lean_is_exclusive(v___y_310_);
if (v_isSharedCheck_321_ == 0)
{
v___x_314_ = v___y_310_;
v_isShared_315_ = v_isSharedCheck_321_;
goto v_resetjp_313_;
}
else
{
lean_inc(v_val_312_);
lean_dec(v___y_310_);
v___x_314_ = lean_box(0);
v_isShared_315_ = v_isSharedCheck_321_;
goto v_resetjp_313_;
}
v_resetjp_313_:
{
lean_object* v___x_316_; lean_object* v___x_318_; 
v___x_316_ = l_Rat_add(v_val_309_, v_val_312_);
if (v_isShared_315_ == 0)
{
lean_ctor_set(v___x_314_, 0, v___x_316_);
v___x_318_ = v___x_314_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_320_; 
v_reuseFailAlloc_320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_320_, 0, v___x_316_);
v___x_318_ = v_reuseFailAlloc_320_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
uint8_t v_tag_319_; 
v_tag_319_ = 0;
struct lean_results_1 _res = {v___x_318_, v_tag_319_};
return _res;
}
}
}
else
{
lean_dec(v_val_309_);
struct lean_results_1 _res = {v___y_310_, v___y_311_};
return _res;
}
}
else
{
lean_dec(v_val_309_);
struct lean_results_1 _res = {v___y_310_, v___y_311_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
struct lean_results_1 _res = {v___y_307_, v___y_308_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
struct lean_results_1 _res = {v___y_307_, v___y_308_};
return _res;
}
}
}
}
else
{
uint8_t v___x_322_; 
lean_dec_ref(v___x_295_);
v___x_322_ = l_Lean_Meta_Grind_Arith_Linear_isSubInst(v_s_259_, v_arg_294_);
lean_dec_ref(v_arg_294_);
if (v___x_322_ == 0)
{
lean_object* v___x_323_; uint8_t v_tag_324_; 
lean_dec_ref(v_arg_283_);
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
v___x_323_ = lean_box(0);
v_tag_324_ = 0;
struct lean_results_1 _res = {v___x_323_, v_tag_324_};
return _res;
}
else
{
lean_object* v___y_325_; uint8_t v___y_326_; 
lean_inc_ref(v_val_x3f_260_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go(v_s_259_, v_val_x3f_260_, v_arg_283_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v___y_325_ = _res.v0;
v___y_326_ = _res.v1;
}
if (v___y_326_ == 0)
{
if (!lean_is_scalar(v___y_325_))
{
lean_object* v_val_327_; lean_object* v___y_328_; uint8_t v___y_329_; 
v_val_327_ = lean_ctor_get(v___y_325_, 0);
lean_inc(v_val_327_);
lean_dec_ref_known(v___y_325_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go(v_s_259_, v_val_x3f_260_, v_arg_278_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v___y_328_ = _res.v0;
v___y_329_ = _res.v1;
}
if (v___y_329_ == 0)
{
if (!lean_is_scalar(v___y_328_))
{
lean_object* v_val_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_339_; 
v_val_330_ = lean_ctor_get(v___y_328_, 0);
v_isSharedCheck_339_ = !lean_is_exclusive(v___y_328_);
if (v_isSharedCheck_339_ == 0)
{
v___x_332_ = v___y_328_;
v_isShared_333_ = v_isSharedCheck_339_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_val_330_);
lean_dec(v___y_328_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_339_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v___x_334_; lean_object* v___x_336_; 
v___x_334_ = l_Rat_sub(v_val_327_, v_val_330_);
if (v_isShared_333_ == 0)
{
lean_ctor_set(v___x_332_, 0, v___x_334_);
v___x_336_ = v___x_332_;
goto v_reusejp_335_;
}
else
{
lean_object* v_reuseFailAlloc_338_; 
v_reuseFailAlloc_338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_338_, 0, v___x_334_);
v___x_336_ = v_reuseFailAlloc_338_;
goto v_reusejp_335_;
}
v_reusejp_335_:
{
uint8_t v_tag_337_; 
v_tag_337_ = 0;
struct lean_results_1 _res = {v___x_336_, v_tag_337_};
return _res;
}
}
}
else
{
lean_dec(v_val_327_);
struct lean_results_1 _res = {v___y_328_, v___y_329_};
return _res;
}
}
else
{
lean_dec(v_val_327_);
struct lean_results_1 _res = {v___y_328_, v___y_329_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
struct lean_results_1 _res = {v___y_325_, v___y_326_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
struct lean_results_1 _res = {v___y_325_, v___y_326_};
return _res;
}
}
}
}
else
{
uint8_t v___x_340_; 
lean_dec_ref(v___x_295_);
v___x_340_ = l_Lean_Meta_Grind_Arith_Linear_isHomoMulInst(v_s_259_, v_arg_294_);
lean_dec_ref(v_arg_294_);
if (v___x_340_ == 0)
{
lean_object* v___x_341_; uint8_t v_tag_342_; 
lean_dec_ref(v_arg_283_);
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
v___x_341_ = lean_box(0);
v_tag_342_ = 0;
struct lean_results_1 _res = {v___x_341_, v_tag_342_};
return _res;
}
else
{
lean_object* v___y_343_; uint8_t v___y_344_; 
lean_inc_ref(v_val_x3f_260_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go(v_s_259_, v_val_x3f_260_, v_arg_283_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v___y_343_ = _res.v0;
v___y_344_ = _res.v1;
}
if (v___y_344_ == 0)
{
if (!lean_is_scalar(v___y_343_))
{
lean_object* v_val_345_; lean_object* v___y_346_; uint8_t v___y_347_; 
v_val_345_ = lean_ctor_get(v___y_343_, 0);
lean_inc(v_val_345_);
lean_dec_ref_known(v___y_343_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go(v_s_259_, v_val_x3f_260_, v_arg_278_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v___y_346_ = _res.v0;
v___y_347_ = _res.v1;
}
if (v___y_347_ == 0)
{
if (!lean_is_scalar(v___y_346_))
{
lean_object* v_val_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_357_; 
v_val_348_ = lean_ctor_get(v___y_346_, 0);
v_isSharedCheck_357_ = !lean_is_exclusive(v___y_346_);
if (v_isSharedCheck_357_ == 0)
{
v___x_350_ = v___y_346_;
v_isShared_351_ = v_isSharedCheck_357_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_val_348_);
lean_dec(v___y_346_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_357_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___x_352_; lean_object* v___x_354_; 
v___x_352_ = l_Rat_mul(v_val_345_, v_val_348_);
lean_dec(v_val_345_);
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 0, v___x_352_);
v___x_354_ = v___x_350_;
goto v_reusejp_353_;
}
else
{
lean_object* v_reuseFailAlloc_356_; 
v_reuseFailAlloc_356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_356_, 0, v___x_352_);
v___x_354_ = v_reuseFailAlloc_356_;
goto v_reusejp_353_;
}
v_reusejp_353_:
{
uint8_t v_tag_355_; 
v_tag_355_ = 0;
struct lean_results_1 _res = {v___x_354_, v_tag_355_};
return _res;
}
}
}
else
{
lean_dec(v_val_345_);
struct lean_results_1 _res = {v___y_346_, v___y_347_};
return _res;
}
}
else
{
lean_dec(v_val_345_);
struct lean_results_1 _res = {v___y_346_, v___y_347_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
struct lean_results_1 _res = {v___y_343_, v___y_344_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
struct lean_results_1 _res = {v___y_343_, v___y_344_};
return _res;
}
}
}
}
else
{
uint8_t v___x_358_; 
lean_dec_ref(v___x_295_);
v___x_358_ = l_Lean_Meta_Grind_Arith_Linear_isSMulIntInst(v_s_259_, v_arg_294_);
if (v___x_358_ == 0)
{
uint8_t v___x_359_; 
v___x_359_ = l_Lean_Meta_Grind_Arith_Linear_isSMulNatInst(v_s_259_, v_arg_294_);
lean_dec_ref(v_arg_294_);
if (v___x_359_ == 0)
{
lean_object* v___x_360_; uint8_t v_tag_361_; 
lean_dec_ref(v_arg_283_);
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
v___x_360_ = lean_box(0);
v_tag_361_ = 0;
struct lean_results_1 _res = {v___x_360_, v_tag_361_};
return _res;
}
else
{
lean_object* v___y_362_; uint8_t v___y_363_; 
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_283_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v___y_362_ = _res.v0;
v___y_363_ = _res.v1;
}
lean_dec_ref(v_arg_283_);
if (v___y_363_ == 0)
{
if (!lean_is_scalar(v___y_362_))
{
lean_object* v_val_366_; lean_object* v___y_367_; uint8_t v___y_368_; 
v_val_366_ = lean_ctor_get(v___y_362_, 0);
lean_inc(v_val_366_);
lean_dec_ref_known(v___y_362_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go(v_s_259_, v_val_x3f_260_, v_arg_278_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v___y_367_ = _res.v0;
v___y_368_ = _res.v1;
}
if (v___y_368_ == 0)
{
if (!lean_is_scalar(v___y_367_))
{
lean_object* v_val_369_; lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_379_; 
v_val_369_ = lean_ctor_get(v___y_367_, 0);
v_isSharedCheck_379_ = !lean_is_exclusive(v___y_367_);
if (v_isSharedCheck_379_ == 0)
{
v___x_371_ = v___y_367_;
v_isShared_372_ = v_isSharedCheck_379_;
goto v_resetjp_370_;
}
else
{
lean_inc(v_val_369_);
lean_dec(v___y_367_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_379_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_376_; 
v___x_373_ = l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go_spec__0(v_val_366_);
v___x_374_ = l_Rat_mul(v___x_373_, v_val_369_);
lean_dec_ref(v___x_373_);
if (v_isShared_372_ == 0)
{
lean_ctor_set(v___x_371_, 0, v___x_374_);
v___x_376_ = v___x_371_;
goto v_reusejp_375_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v___x_374_);
v___x_376_ = v_reuseFailAlloc_378_;
goto v_reusejp_375_;
}
v_reusejp_375_:
{
uint8_t v_tag_377_; 
v_tag_377_ = 0;
struct lean_results_1 _res = {v___x_376_, v_tag_377_};
return _res;
}
}
}
else
{
lean_dec(v_val_366_);
struct lean_results_1 _res = {v___y_367_, v___y_368_};
return _res;
}
}
else
{
lean_dec(v_val_366_);
struct lean_results_1 _res = {v___y_367_, v___y_368_};
return _res;
}
}
else
{
lean_object* v___x_364_; uint8_t v_tag_365_; 
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
v___x_364_ = lean_box(0);
v_tag_365_ = 0;
struct lean_results_1 _res = {v___x_364_, v_tag_365_};
return _res;
}
}
else
{
uint8_t v_tag_380_; 
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
v_tag_380_ = 1;
struct lean_results_1 _res = {v___y_362_, v_tag_380_};
return _res;
}
}
}
else
{
lean_object* v___y_381_; uint8_t v___y_382_; 
lean_dec_ref(v_arg_294_);
{
struct lean_results_1 _res = l_Lean_Meta_getIntValue_x3f(v_arg_283_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v___y_381_ = _res.v0;
v___y_382_ = _res.v1;
}
if (v___y_382_ == 0)
{
if (!lean_is_scalar(v___y_381_))
{
lean_object* v_val_385_; lean_object* v___y_386_; uint8_t v___y_387_; 
v_val_385_ = lean_ctor_get(v___y_381_, 0);
lean_inc(v_val_385_);
lean_dec_ref_known(v___y_381_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go(v_s_259_, v_val_x3f_260_, v_arg_278_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v___y_386_ = _res.v0;
v___y_387_ = _res.v1;
}
if (v___y_387_ == 0)
{
if (!lean_is_scalar(v___y_386_))
{
lean_object* v_val_388_; lean_object* v___x_390_; uint8_t v_isShared_391_; uint8_t v_isSharedCheck_398_; 
v_val_388_ = lean_ctor_get(v___y_386_, 0);
v_isSharedCheck_398_ = !lean_is_exclusive(v___y_386_);
if (v_isSharedCheck_398_ == 0)
{
v___x_390_ = v___y_386_;
v_isShared_391_ = v_isSharedCheck_398_;
goto v_resetjp_389_;
}
else
{
lean_inc(v_val_388_);
lean_dec(v___y_386_);
v___x_390_ = lean_box(0);
v_isShared_391_ = v_isSharedCheck_398_;
goto v_resetjp_389_;
}
v_resetjp_389_:
{
lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_395_; 
v___x_392_ = l_Rat_ofInt(v_val_385_);
v___x_393_ = l_Rat_mul(v___x_392_, v_val_388_);
lean_dec_ref(v___x_392_);
if (v_isShared_391_ == 0)
{
lean_ctor_set(v___x_390_, 0, v___x_393_);
v___x_395_ = v___x_390_;
goto v_reusejp_394_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v___x_393_);
v___x_395_ = v_reuseFailAlloc_397_;
goto v_reusejp_394_;
}
v_reusejp_394_:
{
uint8_t v_tag_396_; 
v_tag_396_ = 0;
struct lean_results_1 _res = {v___x_395_, v_tag_396_};
return _res;
}
}
}
else
{
lean_dec(v_val_385_);
struct lean_results_1 _res = {v___y_386_, v___y_387_};
return _res;
}
}
else
{
lean_dec(v_val_385_);
struct lean_results_1 _res = {v___y_386_, v___y_387_};
return _res;
}
}
else
{
lean_object* v___x_383_; uint8_t v_tag_384_; 
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
v___x_383_ = lean_box(0);
v_tag_384_ = 0;
struct lean_results_1 _res = {v___x_383_, v_tag_384_};
return _res;
}
}
else
{
uint8_t v_tag_399_; 
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
v_tag_399_ = 1;
struct lean_results_1 _res = {v___y_381_, v_tag_399_};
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
uint8_t v___x_400_; 
lean_dec_ref(v___x_284_);
lean_dec_ref(v___x_279_);
v___x_400_ = l_Lean_Meta_Grind_Arith_Linear_isNegInst(v_s_259_, v_arg_283_);
lean_dec_ref(v_arg_283_);
if (v___x_400_ == 0)
{
lean_object* v___x_401_; uint8_t v_tag_402_; 
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
v___x_401_ = lean_box(0);
v_tag_402_ = 0;
struct lean_results_1 _res = {v___x_401_, v_tag_402_};
return _res;
}
else
{
lean_object* v___y_403_; uint8_t v___y_404_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go(v_s_259_, v_val_x3f_260_, v_arg_278_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v___y_403_ = _res.v0;
v___y_404_ = _res.v1;
}
if (v___y_404_ == 0)
{
if (!lean_is_scalar(v___y_403_))
{
lean_object* v_val_405_; lean_object* v___x_407_; uint8_t v_isShared_408_; uint8_t v_isSharedCheck_414_; 
v_val_405_ = lean_ctor_get(v___y_403_, 0);
v_isSharedCheck_414_ = !lean_is_exclusive(v___y_403_);
if (v_isSharedCheck_414_ == 0)
{
v___x_407_ = v___y_403_;
v_isShared_408_ = v_isSharedCheck_414_;
goto v_resetjp_406_;
}
else
{
lean_inc(v_val_405_);
lean_dec(v___y_403_);
v___x_407_ = lean_box(0);
v_isShared_408_ = v_isSharedCheck_414_;
goto v_resetjp_406_;
}
v_resetjp_406_:
{
lean_object* v___x_409_; lean_object* v___x_411_; 
v___x_409_ = l_Rat_neg(v_val_405_);
if (v_isShared_408_ == 0)
{
lean_ctor_set(v___x_407_, 0, v___x_409_);
v___x_411_ = v___x_407_;
goto v_reusejp_410_;
}
else
{
lean_object* v_reuseFailAlloc_413_; 
v_reuseFailAlloc_413_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_413_, 0, v___x_409_);
v___x_411_ = v_reuseFailAlloc_413_;
goto v_reusejp_410_;
}
v_reusejp_410_:
{
uint8_t v_tag_412_; 
v_tag_412_ = 0;
struct lean_results_1 _res = {v___x_411_, v_tag_412_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_403_, v___y_404_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_403_, v___y_404_};
return _res;
}
}
}
}
else
{
lean_object* v___y_415_; uint8_t v___y_416_; 
lean_dec_ref(v___x_284_);
lean_dec_ref(v___x_279_);
lean_dec_ref(v_arg_278_);
lean_dec_ref(v_val_x3f_260_);
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_283_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
lean_dec_ref(v_arg_283_);
if (v___y_416_ == 0)
{
if (!lean_is_scalar(v___y_415_))
{
lean_object* v_val_419_; lean_object* v___x_421_; uint8_t v_isShared_422_; uint8_t v_isSharedCheck_428_; 
v_val_419_ = lean_ctor_get(v___y_415_, 0);
v_isSharedCheck_428_ = !lean_is_exclusive(v___y_415_);
if (v_isSharedCheck_428_ == 0)
{
v___x_421_ = v___y_415_;
v_isShared_422_ = v_isSharedCheck_428_;
goto v_resetjp_420_;
}
else
{
lean_inc(v_val_419_);
lean_dec(v___y_415_);
v___x_421_ = lean_box(0);
v_isShared_422_ = v_isSharedCheck_428_;
goto v_resetjp_420_;
}
v_resetjp_420_:
{
lean_object* v___x_423_; lean_object* v___x_425_; 
v___x_423_ = l_Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go_spec__0(v_val_419_);
if (v_isShared_422_ == 0)
{
lean_ctor_set(v___x_421_, 0, v___x_423_);
v___x_425_ = v___x_421_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_427_; 
v_reuseFailAlloc_427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_427_, 0, v___x_423_);
v___x_425_ = v_reuseFailAlloc_427_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
uint8_t v_tag_426_; 
v_tag_426_ = 0;
struct lean_results_1 _res = {v___x_425_, v_tag_426_};
return _res;
}
}
}
else
{
lean_object* v___x_417_; uint8_t v_tag_418_; 
v___x_417_ = lean_box(0);
v_tag_418_ = 0;
struct lean_results_1 _res = {v___x_417_, v_tag_418_};
return _res;
}
}
else
{
uint8_t v_tag_429_; 
v_tag_429_ = 1;
struct lean_results_1 _res = {v___y_415_, v_tag_429_};
return _res;
}
}
}
}
else
{
uint8_t v___x_430_; 
lean_dec_ref(v___x_279_);
lean_dec_ref(v___x_276_);
lean_dec_ref(v_val_x3f_260_);
v___x_430_ = l_Lean_Meta_Grind_Arith_Linear_isZeroInst(v_s_259_, v_arg_278_);
lean_dec_ref(v_arg_278_);
if (v___x_430_ == 0)
{
lean_object* v___x_431_; uint8_t v_tag_432_; 
v___x_431_ = lean_box(0);
v_tag_432_ = 0;
struct lean_results_1 _res = {v___x_431_, v_tag_432_};
return _res;
}
else
{
lean_object* v___x_433_; uint8_t v_tag_434_; 
v___x_433_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__22, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__22_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___closed__22);
v_tag_434_ = 0;
struct lean_results_1 _res = {v___x_433_, v_tag_434_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_435_; 
lean_dec_ref(v_val_x3f_260_);
v_tag_435_ = 1;
struct lean_results_1 _res = {v___y_272_, v_tag_435_};
return _res;
}
}
v___jp_267_:
{
lean_object* v___x_268_; uint8_t v_tag_269_; 
v___x_268_ = lean_box(0);
v_tag_269_ = 0;
struct lean_results_1 _res = {v___x_268_, v_tag_269_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go___boxed(lean_object* v_s_436_, lean_object* v_val_x3f_437_, lean_object* v_e_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_){
_start:
{
lean_object* v_res_444_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go(v_s_436_, v_val_x3f_437_, v_e_438_, v_a_439_, v_a_440_, v_a_441_, v_a_442_);
v_res_444_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_444_, 0, _res.v0);
}
lean_dec(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v_a_440_);
lean_dec_ref(v_a_439_);
lean_dec_ref(v_s_436_);
return v_res_444_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Nat_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go_spec__0_spec__0(lean_object* v_a_445_){
_start:
{
lean_object* v___x_446_; 
v___x_446_ = lean_nat_to_int(v_a_445_);
return v___x_446_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f(lean_object* v_e_447_, lean_object* v_s_448_, lean_object* v_val_x3f_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go(v_s_448_, v_val_x3f_449_, v_e_447_, v_a_450_, v_a_451_, v_a_452_, v_a_453_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f___boxed(lean_object* v_e_457_, lean_object* v_s_458_, lean_object* v_val_x3f_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_){
_start:
{
lean_object* v_res_465_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f(v_e_457_, v_s_458_, v_val_x3f_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_);
v_res_465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_465_, 0, _res.v0);
}
lean_dec(v_a_463_);
lean_dec_ref(v_a_462_);
lean_dec(v_a_461_);
lean_dec_ref(v_a_460_);
lean_dec_ref(v_s_458_);
return v_res_465_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0_spec__0___redArg(lean_object* v_a_466_, lean_object* v_x_467_){
_start:
{
if (!lean_is_scalar(v_x_467_))
{
lean_object* v_key_469_; lean_object* v_value_470_; lean_object* v_tail_471_; uint8_t v___x_472_; 
v_key_469_ = lean_ctor_get(v_x_467_, 0);
v_value_470_ = lean_ctor_get(v_x_467_, 1);
v_tail_471_ = lean_ctor_get(v_x_467_, 2);
v___x_472_ = lean_expr_eqv(v_key_469_, v_a_466_);
if (v___x_472_ == 0)
{
v_x_467_ = v_tail_471_;
goto _start;
}
else
{
lean_object* v___x_474_; 
lean_inc(v_value_470_);
v___x_474_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_474_, 0, v_value_470_);
return v___x_474_;
}
}
else
{
lean_object* v___x_468_; 
v___x_468_ = lean_box(0);
return v___x_468_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_a_475_, lean_object* v_x_476_){
_start:
{
lean_object* v_res_477_; 
v_res_477_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0_spec__0___redArg(v_a_475_, v_x_476_);
lean_dec(v_x_476_);
lean_dec_ref(v_a_475_);
return v_res_477_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___redArg(lean_object* v_m_478_, lean_object* v_a_479_){
_start:
{
lean_object* v_buckets_480_; lean_object* v___x_481_; uint64_t v___x_482_; uint64_t v___x_483_; uint64_t v___x_484_; uint64_t v_fold_485_; uint64_t v___x_486_; uint64_t v___x_487_; uint64_t v___x_488_; size_t v___x_489_; size_t v___x_490_; size_t v___x_491_; size_t v___x_492_; size_t v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; 
v_buckets_480_ = lean_ctor_get(v_m_478_, 1);
v___x_481_ = lean_array_get_size(v_buckets_480_);
v___x_482_ = l_Lean_Expr_hash(v_a_479_);
v___x_483_ = 32ULL;
v___x_484_ = lean_uint64_shift_right(v___x_482_, v___x_483_);
v_fold_485_ = lean_uint64_xor(v___x_482_, v___x_484_);
v___x_486_ = 16ULL;
v___x_487_ = lean_uint64_shift_right(v_fold_485_, v___x_486_);
v___x_488_ = lean_uint64_xor(v_fold_485_, v___x_487_);
v___x_489_ = lean_uint64_to_usize(v___x_488_);
v___x_490_ = lean_usize_of_nat(v___x_481_);
v___x_491_ = ((size_t)1ULL);
v___x_492_ = lean_usize_sub(v___x_490_, v___x_491_);
v___x_493_ = lean_usize_land(v___x_489_, v___x_492_);
v___x_494_ = lean_array_uget_borrowed(v_buckets_480_, v___x_493_);
v___x_495_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0_spec__0___redArg(v_a_479_, v___x_494_);
return v___x_495_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___redArg___boxed(lean_object* v_m_496_, lean_object* v_a_497_){
_start:
{
lean_object* v_res_498_; 
v_res_498_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___redArg(v_m_496_, v_a_497_);
lean_dec_ref(v_a_497_);
lean_dec_ref(v_m_496_);
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f___lam__0(lean_object* v_model_499_, lean_object* v___y_500_){
_start:
{
lean_object* v___x_501_; 
v___x_501_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___redArg(v_model_499_, v___y_500_);
return v___x_501_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f___lam__0___boxed(lean_object* v_model_502_, lean_object* v___y_503_){
_start:
{
lean_object* v_res_504_; 
v_res_504_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f___lam__0(v_model_502_, v___y_503_);
lean_dec_ref(v___y_503_);
lean_dec_ref(v_model_502_);
return v_res_504_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f(lean_object* v_e_505_, lean_object* v_s_506_, lean_object* v_model_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_){
_start:
{
lean_object* v___f_513_; 
v___f_513_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f___lam__0___boxed), 2, 1);
lean_closure_set(v___f_513_, 0, v_model_507_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go(v_s_506_, v___f_513_, v_e_505_, v_a_508_, v_a_509_, v_a_510_, v_a_511_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f___boxed(lean_object* v_e_516_, lean_object* v_s_517_, lean_object* v_model_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_){
_start:
{
lean_object* v_res_524_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f(v_e_516_, v_s_517_, v_model_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_);
v_res_524_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_524_, 0, _res.v0);
}
lean_dec(v_a_522_);
lean_dec_ref(v_a_521_);
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
lean_dec_ref(v_s_517_);
return v_res_524_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0(lean_object* v_00_u03b2_525_, lean_object* v_m_526_, lean_object* v_a_527_){
_start:
{
lean_object* v___x_528_; 
v___x_528_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___redArg(v_m_526_, v_a_527_);
return v___x_528_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___boxed(lean_object* v_00_u03b2_529_, lean_object* v_m_530_, lean_object* v_a_531_){
_start:
{
lean_object* v_res_532_; 
v_res_532_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0(v_00_u03b2_529_, v_m_530_, v_a_531_);
lean_dec_ref(v_a_531_);
lean_dec_ref(v_m_530_);
return v_res_532_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0_spec__0(lean_object* v_00_u03b2_533_, lean_object* v_a_534_, lean_object* v_x_535_){
_start:
{
lean_object* v___x_536_; 
v___x_536_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0_spec__0___redArg(v_a_534_, v_x_535_);
return v___x_536_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_537_, lean_object* v_a_538_, lean_object* v_x_539_){
_start:
{
lean_object* v_res_540_; 
v_res_540_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0_spec__0(v_00_u03b2_537_, v_a_538_, v_x_539_);
lean_dec(v_x_539_);
lean_dec_ref(v_a_538_);
return v_res_540_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_evalTerm_x3f(lean_object* v_s_541_, lean_object* v_e_542_, lean_object* v_a_543_, lean_object* v_a_544_, lean_object* v_a_545_, lean_object* v_a_546_){
_start:
{
lean_object* v___x_548_; lean_object* v___y_549_; uint8_t v___y_550_; 
lean_inc_ref(v_s_541_);
v___x_548_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_getAssignment_x3f___boxed), 2, 1);
lean_closure_set(v___x_548_, 0, v_s_541_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermWith_x3f_go(v_s_541_, v___x_548_, v_e_542_, v_a_543_, v_a_544_, v_a_545_, v_a_546_);
v___y_549_ = _res.v0;
v___y_550_ = _res.v1;
}
lean_dec_ref(v_s_541_);
struct lean_results_1 _res = {v___y_549_, v___y_550_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_evalTerm_x3f___boxed(lean_object* v_s_551_, lean_object* v_e_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_){
_start:
{
lean_object* v_res_558_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_evalTerm_x3f(v_s_551_, v_e_552_, v_a_553_, v_a_554_, v_a_555_, v_a_556_);
v_res_558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_558_, 0, _res.v0);
}
lean_dec(v_a_556_);
lean_dec_ref(v_a_555_);
lean_dec(v_a_554_);
lean_dec_ref(v_a_553_);
return v_res_558_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0_spec__0___redArg(lean_object* v_a_559_, lean_object* v_x_560_){
_start:
{
if (!lean_is_scalar(v_x_560_))
{
lean_object* v_key_562_; lean_object* v_tail_563_; uint8_t v___x_564_; 
v_key_562_ = lean_ctor_get(v_x_560_, 0);
v_tail_563_ = lean_ctor_get(v_x_560_, 2);
v___x_564_ = lean_expr_eqv(v_key_562_, v_a_559_);
if (v___x_564_ == 0)
{
v_x_560_ = v_tail_563_;
goto _start;
}
else
{
return v___x_564_;
}
}
else
{
uint8_t v___x_561_; 
v___x_561_ = 0;
return v___x_561_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0_spec__0___redArg___boxed(lean_object* v_a_566_, lean_object* v_x_567_){
_start:
{
uint8_t v_res_568_; lean_object* v_r_569_; 
v_res_568_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0_spec__0___redArg(v_a_566_, v_x_567_);
lean_dec(v_x_567_);
lean_dec_ref(v_a_566_);
v_r_569_ = lean_box(v_res_568_);
return v_r_569_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0___redArg(lean_object* v_m_570_, lean_object* v_a_571_){
_start:
{
lean_object* v_buckets_572_; lean_object* v___x_573_; uint64_t v___x_574_; uint64_t v___x_575_; uint64_t v___x_576_; uint64_t v_fold_577_; uint64_t v___x_578_; uint64_t v___x_579_; uint64_t v___x_580_; size_t v___x_581_; size_t v___x_582_; size_t v___x_583_; size_t v___x_584_; size_t v___x_585_; lean_object* v___x_586_; uint8_t v___x_587_; 
v_buckets_572_ = lean_ctor_get(v_m_570_, 1);
v___x_573_ = lean_array_get_size(v_buckets_572_);
v___x_574_ = l_Lean_Expr_hash(v_a_571_);
v___x_575_ = 32ULL;
v___x_576_ = lean_uint64_shift_right(v___x_574_, v___x_575_);
v_fold_577_ = lean_uint64_xor(v___x_574_, v___x_576_);
v___x_578_ = 16ULL;
v___x_579_ = lean_uint64_shift_right(v_fold_577_, v___x_578_);
v___x_580_ = lean_uint64_xor(v_fold_577_, v___x_579_);
v___x_581_ = lean_uint64_to_usize(v___x_580_);
v___x_582_ = lean_usize_of_nat(v___x_573_);
v___x_583_ = ((size_t)1ULL);
v___x_584_ = lean_usize_sub(v___x_582_, v___x_583_);
v___x_585_ = lean_usize_land(v___x_581_, v___x_584_);
v___x_586_ = lean_array_uget_borrowed(v_buckets_572_, v___x_585_);
v___x_587_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0_spec__0___redArg(v_a_571_, v___x_586_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0___redArg___boxed(lean_object* v_m_588_, lean_object* v_a_589_){
_start:
{
uint8_t v_res_590_; lean_object* v_r_591_; 
v_res_590_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0___redArg(v_m_588_, v_a_589_);
lean_dec_ref(v_a_589_);
lean_dec_ref(v_m_588_);
v_r_591_ = lean_box(v_res_590_);
return v_r_591_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__4_spec__5(lean_object* v_structId_592_, lean_object* v___x_593_, lean_object* v_goal_594_, lean_object* v_as_595_, size_t v_sz_596_, size_t v_i_597_, lean_object* v_b_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
uint8_t v___x_604_; 
v___x_604_ = lean_usize_dec_lt(v_i_597_, v_sz_596_);
if (v___x_604_ == 0)
{
uint8_t v_tag_605_; 
lean_dec_ref(v_goal_594_);
v_tag_605_ = 0;
struct lean_results_1 _res = {v_b_598_, v_tag_605_};
return _res;
}
else
{
lean_object* v_snd_606_; lean_object* v_a_607_; lean_object* v_fst_608_; lean_object* v_snd_609_; lean_object* v___x_611_; uint8_t v_isShared_612_; uint8_t v_isSharedCheck_630_; 
v_snd_606_ = lean_ctor_get(v_b_598_, 1);
lean_inc(v_snd_606_);
lean_dec_ref(v_b_598_);
v_a_607_ = lean_array_uget(v_as_595_, v_i_597_);
v_fst_608_ = lean_ctor_get(v_a_607_, 0);
v_snd_609_ = lean_ctor_get(v_a_607_, 1);
v_isSharedCheck_630_ = !lean_is_exclusive(v_a_607_);
if (v_isSharedCheck_630_ == 0)
{
v___x_611_ = v_a_607_;
v_isShared_612_ = v_isSharedCheck_630_;
goto v_resetjp_610_;
}
else
{
lean_inc(v_snd_609_);
lean_inc(v_fst_608_);
lean_dec(v_a_607_);
v___x_611_ = lean_box(0);
v_isShared_612_ = v_isSharedCheck_630_;
goto v_resetjp_610_;
}
v_resetjp_610_:
{
lean_object* v___x_613_; lean_object* v_a_615_; uint8_t v___x_623_; 
v___x_613_ = lean_box(0);
v___x_623_ = lean_nat_dec_eq(v_structId_592_, v_snd_609_);
lean_dec(v_snd_609_);
if (v___x_623_ == 0)
{
lean_dec(v_fst_608_);
v_a_615_ = v_snd_606_;
goto v___jp_614_;
}
else
{
uint8_t v___x_624_; 
v___x_624_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0___redArg(v_snd_606_, v_fst_608_);
if (v___x_624_ == 0)
{
lean_object* v___y_625_; uint8_t v___y_626_; 
lean_inc(v_snd_606_);
lean_inc(v_fst_608_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f(v_fst_608_, v___x_593_, v_snd_606_, v___y_599_, v___y_600_, v___y_601_, v___y_602_);
v___y_625_ = _res.v0;
v___y_626_ = _res.v1;
}
if (v___y_626_ == 0)
{
if (lean_obj_tag(v___y_625_) == 1)
{
lean_object* v_val_627_; lean_object* v___x_628_; 
v_val_627_ = lean_ctor_get(v___y_625_, 0);
lean_inc(v_val_627_);
lean_dec_ref_known(v___y_625_, 1);
lean_inc_ref(v_goal_594_);
v___x_628_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_594_, v_fst_608_, v_val_627_, v_snd_606_);
v_a_615_ = v___x_628_;
goto v___jp_614_;
}
else
{
lean_dec(v___y_625_);
lean_dec(v_fst_608_);
v_a_615_ = v_snd_606_;
goto v___jp_614_;
}
}
else
{
uint8_t v_tag_629_; 
lean_del_object(v___x_611_);
lean_dec(v_fst_608_);
lean_dec(v_snd_606_);
lean_dec_ref(v_goal_594_);
v_tag_629_ = 1;
struct lean_results_1 _res = {v___y_625_, v_tag_629_};
return _res;
}
}
else
{
lean_dec(v_fst_608_);
v_a_615_ = v_snd_606_;
goto v___jp_614_;
}
}
v___jp_614_:
{
lean_object* v___x_617_; 
if (v_isShared_612_ == 0)
{
lean_ctor_set(v___x_611_, 1, v_a_615_);
lean_ctor_set(v___x_611_, 0, v___x_613_);
v___x_617_ = v___x_611_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v___x_613_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v_a_615_);
v___x_617_ = v_reuseFailAlloc_622_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
size_t v___x_618_; size_t v___x_619_; 
v___x_618_ = ((size_t)1ULL);
v___x_619_ = lean_usize_add(v_i_597_, v___x_618_);
v_i_597_ = v___x_619_;
v_b_598_ = v___x_617_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__4_spec__5___boxed(lean_object* v_structId_631_, lean_object* v___x_632_, lean_object* v_goal_633_, lean_object* v_as_634_, lean_object* v_sz_635_, lean_object* v_i_636_, lean_object* v_b_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_){
_start:
{
size_t v_sz_boxed_643_; size_t v_i_boxed_644_; lean_object* v_res_645_; 
v_sz_boxed_643_ = lean_unbox_usize(v_sz_635_);
lean_dec(v_sz_635_);
v_i_boxed_644_ = lean_unbox_usize(v_i_636_);
lean_dec(v_i_636_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__4_spec__5(v_structId_631_, v___x_632_, v_goal_633_, v_as_634_, v_sz_boxed_643_, v_i_boxed_644_, v_b_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_);
v_res_645_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_645_, 0, _res.v0);
}
lean_dec(v___y_641_);
lean_dec_ref(v___y_640_);
lean_dec(v___y_639_);
lean_dec_ref(v___y_638_);
lean_dec_ref(v_as_634_);
lean_dec_ref(v___x_632_);
lean_dec(v_structId_631_);
return v_res_645_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__4(lean_object* v_structId_646_, lean_object* v___x_647_, lean_object* v_goal_648_, lean_object* v_as_649_, size_t v_sz_650_, size_t v_i_651_, lean_object* v_b_652_, lean_object* v___y_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_){
_start:
{
uint8_t v___x_658_; 
v___x_658_ = lean_usize_dec_lt(v_i_651_, v_sz_650_);
if (v___x_658_ == 0)
{
uint8_t v_tag_659_; 
lean_dec_ref(v_goal_648_);
v_tag_659_ = 0;
struct lean_results_1 _res = {v_b_652_, v_tag_659_};
return _res;
}
else
{
lean_object* v_snd_660_; lean_object* v_a_661_; lean_object* v_fst_662_; lean_object* v_snd_663_; lean_object* v___x_665_; uint8_t v_isShared_666_; uint8_t v_isSharedCheck_684_; 
v_snd_660_ = lean_ctor_get(v_b_652_, 1);
lean_inc(v_snd_660_);
lean_dec_ref(v_b_652_);
v_a_661_ = lean_array_uget(v_as_649_, v_i_651_);
v_fst_662_ = lean_ctor_get(v_a_661_, 0);
v_snd_663_ = lean_ctor_get(v_a_661_, 1);
v_isSharedCheck_684_ = !lean_is_exclusive(v_a_661_);
if (v_isSharedCheck_684_ == 0)
{
v___x_665_ = v_a_661_;
v_isShared_666_ = v_isSharedCheck_684_;
goto v_resetjp_664_;
}
else
{
lean_inc(v_snd_663_);
lean_inc(v_fst_662_);
lean_dec(v_a_661_);
v___x_665_ = lean_box(0);
v_isShared_666_ = v_isSharedCheck_684_;
goto v_resetjp_664_;
}
v_resetjp_664_:
{
lean_object* v___x_667_; lean_object* v_a_669_; uint8_t v___x_677_; 
v___x_667_ = lean_box(0);
v___x_677_ = lean_nat_dec_eq(v_structId_646_, v_snd_663_);
lean_dec(v_snd_663_);
if (v___x_677_ == 0)
{
lean_dec(v_fst_662_);
v_a_669_ = v_snd_660_;
goto v___jp_668_;
}
else
{
uint8_t v___x_678_; 
v___x_678_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0___redArg(v_snd_660_, v_fst_662_);
if (v___x_678_ == 0)
{
lean_object* v___y_679_; uint8_t v___y_680_; 
lean_inc(v_snd_660_);
lean_inc(v_fst_662_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f(v_fst_662_, v___x_647_, v_snd_660_, v___y_653_, v___y_654_, v___y_655_, v___y_656_);
v___y_679_ = _res.v0;
v___y_680_ = _res.v1;
}
if (v___y_680_ == 0)
{
if (lean_obj_tag(v___y_679_) == 1)
{
lean_object* v_val_681_; lean_object* v___x_682_; 
v_val_681_ = lean_ctor_get(v___y_679_, 0);
lean_inc(v_val_681_);
lean_dec_ref_known(v___y_679_, 1);
lean_inc_ref(v_goal_648_);
v___x_682_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_648_, v_fst_662_, v_val_681_, v_snd_660_);
v_a_669_ = v___x_682_;
goto v___jp_668_;
}
else
{
lean_dec(v___y_679_);
lean_dec(v_fst_662_);
v_a_669_ = v_snd_660_;
goto v___jp_668_;
}
}
else
{
uint8_t v_tag_683_; 
lean_del_object(v___x_665_);
lean_dec(v_fst_662_);
lean_dec(v_snd_660_);
lean_dec_ref(v_goal_648_);
v_tag_683_ = 1;
struct lean_results_1 _res = {v___y_679_, v_tag_683_};
return _res;
}
}
else
{
lean_dec(v_fst_662_);
v_a_669_ = v_snd_660_;
goto v___jp_668_;
}
}
v___jp_668_:
{
lean_object* v___x_671_; 
if (v_isShared_666_ == 0)
{
lean_ctor_set(v___x_665_, 1, v_a_669_);
lean_ctor_set(v___x_665_, 0, v___x_667_);
v___x_671_ = v___x_665_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v___x_667_);
lean_ctor_set(v_reuseFailAlloc_676_, 1, v_a_669_);
v___x_671_ = v_reuseFailAlloc_676_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
size_t v___x_672_; size_t v___x_673_; 
v___x_672_ = ((size_t)1ULL);
v___x_673_ = lean_usize_add(v_i_651_, v___x_672_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__4_spec__5(v_structId_646_, v___x_647_, v_goal_648_, v_as_649_, v_sz_650_, v___x_673_, v___x_671_, v___y_653_, v___y_654_, v___y_655_, v___y_656_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__4___boxed(lean_object* v_structId_685_, lean_object* v___x_686_, lean_object* v_goal_687_, lean_object* v_as_688_, lean_object* v_sz_689_, lean_object* v_i_690_, lean_object* v_b_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_){
_start:
{
size_t v_sz_boxed_697_; size_t v_i_boxed_698_; lean_object* v_res_699_; 
v_sz_boxed_697_ = lean_unbox_usize(v_sz_689_);
lean_dec(v_sz_689_);
v_i_boxed_698_ = lean_unbox_usize(v_i_690_);
lean_dec(v_i_690_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__4(v_structId_685_, v___x_686_, v_goal_687_, v_as_688_, v_sz_boxed_697_, v_i_boxed_698_, v_b_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_);
v_res_699_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_699_, 0, _res.v0);
}
lean_dec(v___y_695_);
lean_dec_ref(v___y_694_);
lean_dec(v___y_693_);
lean_dec_ref(v___y_692_);
lean_dec_ref(v_as_688_);
lean_dec_ref(v___x_686_);
lean_dec(v_structId_685_);
return v_res_699_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2(lean_object* v_init_700_, lean_object* v_structId_701_, lean_object* v___x_702_, lean_object* v_goal_703_, lean_object* v_n_704_, lean_object* v_b_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_){
_start:
{
if (lean_ptr_tag(v_n_704_) == 0)
{
lean_object* v_cs_711_; lean_object* v___x_712_; lean_object* v___x_713_; size_t v_sz_714_; size_t v___x_715_; lean_object* v___y_716_; uint8_t v___y_717_; 
v_cs_711_ = lean_ctor_get(v_n_704_, 0);
v___x_712_ = lean_box(0);
v___x_713_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_713_, 0, v___x_712_);
lean_ctor_set(v___x_713_, 1, v_b_705_);
v_sz_714_ = lean_array_size(v_cs_711_);
v___x_715_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__3(v_init_700_, v_structId_701_, v___x_702_, v_goal_703_, v_cs_711_, v_sz_714_, v___x_715_, v___x_713_, v___y_706_, v___y_707_, v___y_708_, v___y_709_);
v___y_716_ = _res.v0;
v___y_717_ = _res.v1;
}
if (v___y_717_ == 0)
{
lean_object* v_fst_718_; 
v_fst_718_ = lean_ctor_get(v___y_716_, 0);
if (!lean_is_scalar(v_fst_718_))
{
lean_object* v_val_722_; uint8_t v_tag_723_; 
lean_inc_ref(v_fst_718_);
lean_dec(v___y_716_);
v_val_722_ = lean_ctor_get(v_fst_718_, 0);
lean_inc(v_val_722_);
lean_dec_ref_known(v_fst_718_, 1);
v_tag_723_ = 0;
struct lean_results_1 _res = {v_val_722_, v_tag_723_};
return _res;
}
else
{
lean_object* v_snd_719_; lean_object* v___x_720_; uint8_t v_tag_721_; 
v_snd_719_ = lean_ctor_get(v___y_716_, 1);
lean_inc(v_snd_719_);
lean_dec(v___y_716_);
v___x_720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_720_, 0, v_snd_719_);
v_tag_721_ = 0;
struct lean_results_1 _res = {v___x_720_, v_tag_721_};
return _res;
}
}
else
{
uint8_t v_tag_724_; 
v_tag_724_ = 1;
struct lean_results_1 _res = {v___y_716_, v_tag_724_};
return _res;
}
}
else
{
lean_object* v_vs_725_; lean_object* v___x_726_; lean_object* v___x_727_; size_t v_sz_728_; size_t v___x_729_; lean_object* v___y_730_; uint8_t v___y_731_; 
v_vs_725_ = lean_ctor_get(v_n_704_, 0);
v___x_726_ = lean_box(0);
v___x_727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_727_, 0, v___x_726_);
lean_ctor_set(v___x_727_, 1, v_b_705_);
v_sz_728_ = lean_array_size(v_vs_725_);
v___x_729_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__4(v_structId_701_, v___x_702_, v_goal_703_, v_vs_725_, v_sz_728_, v___x_729_, v___x_727_, v___y_706_, v___y_707_, v___y_708_, v___y_709_);
v___y_730_ = _res.v0;
v___y_731_ = _res.v1;
}
if (v___y_731_ == 0)
{
lean_object* v_fst_732_; 
v_fst_732_ = lean_ctor_get(v___y_730_, 0);
if (!lean_is_scalar(v_fst_732_))
{
lean_object* v_val_736_; uint8_t v_tag_737_; 
lean_inc_ref(v_fst_732_);
lean_dec(v___y_730_);
v_val_736_ = lean_ctor_get(v_fst_732_, 0);
lean_inc(v_val_736_);
lean_dec_ref_known(v_fst_732_, 1);
v_tag_737_ = 0;
struct lean_results_1 _res = {v_val_736_, v_tag_737_};
return _res;
}
else
{
lean_object* v_snd_733_; lean_object* v___x_734_; uint8_t v_tag_735_; 
v_snd_733_ = lean_ctor_get(v___y_730_, 1);
lean_inc(v_snd_733_);
lean_dec(v___y_730_);
v___x_734_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_734_, 0, v_snd_733_);
v_tag_735_ = 0;
struct lean_results_1 _res = {v___x_734_, v_tag_735_};
return _res;
}
}
else
{
uint8_t v_tag_738_; 
v_tag_738_ = 1;
struct lean_results_1 _res = {v___y_730_, v_tag_738_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__3(lean_object* v_init_739_, lean_object* v_structId_740_, lean_object* v___x_741_, lean_object* v_goal_742_, lean_object* v_as_743_, size_t v_sz_744_, size_t v_i_745_, lean_object* v_b_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_){
_start:
{
uint8_t v___x_752_; 
v___x_752_ = lean_usize_dec_lt(v_i_745_, v_sz_744_);
if (v___x_752_ == 0)
{
uint8_t v_tag_753_; 
lean_dec_ref(v_goal_742_);
v_tag_753_ = 0;
struct lean_results_1 _res = {v_b_746_, v_tag_753_};
return _res;
}
else
{
lean_object* v_snd_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_776_; 
v_snd_754_ = lean_ctor_get(v_b_746_, 1);
v_isSharedCheck_776_ = !lean_is_exclusive(v_b_746_);
if (v_isSharedCheck_776_ == 0)
{
lean_object* v_unused_777_; 
v_unused_777_ = lean_ctor_get(v_b_746_, 0);
lean_dec(v_unused_777_);
v___x_756_ = v_b_746_;
v_isShared_757_ = v_isSharedCheck_776_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_snd_754_);
lean_dec(v_b_746_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_776_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v___x_758_; lean_object* v_a_759_; lean_object* v___y_760_; uint8_t v___y_761_; 
v___x_758_ = lean_box(0);
v_a_759_ = lean_array_uget_borrowed(v_as_743_, v_i_745_);
lean_inc(v_snd_754_);
lean_inc_ref(v_goal_742_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2(v_init_739_, v_structId_740_, v___x_741_, v_goal_742_, v_a_759_, v_snd_754_, v___y_747_, v___y_748_, v___y_749_, v___y_750_);
v___y_760_ = _res.v0;
v___y_761_ = _res.v1;
}
if (v___y_761_ == 0)
{
if (lean_obj_tag(v___y_760_) == 0)
{
lean_object* v___x_762_; lean_object* v___x_764_; 
lean_dec_ref(v_goal_742_);
v___x_762_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_762_, 0, v___y_760_);
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 0, v___x_762_);
v___x_764_ = v___x_756_;
goto v_reusejp_763_;
}
else
{
lean_object* v_reuseFailAlloc_766_; 
v_reuseFailAlloc_766_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_766_, 0, v___x_762_);
lean_ctor_set(v_reuseFailAlloc_766_, 1, v_snd_754_);
v___x_764_ = v_reuseFailAlloc_766_;
goto v_reusejp_763_;
}
v_reusejp_763_:
{
uint8_t v_tag_765_; 
v_tag_765_ = 0;
struct lean_results_1 _res = {v___x_764_, v_tag_765_};
return _res;
}
}
else
{
lean_object* v_a_767_; lean_object* v___x_769_; 
lean_dec(v_snd_754_);
v_a_767_ = lean_ctor_get(v___y_760_, 0);
lean_inc(v_a_767_);
lean_dec_ref_known(v___y_760_, 1);
if (v_isShared_757_ == 0)
{
lean_ctor_set(v___x_756_, 1, v_a_767_);
lean_ctor_set(v___x_756_, 0, v___x_758_);
v___x_769_ = v___x_756_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_774_; 
v_reuseFailAlloc_774_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_774_, 0, v___x_758_);
lean_ctor_set(v_reuseFailAlloc_774_, 1, v_a_767_);
v___x_769_ = v_reuseFailAlloc_774_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
size_t v___x_770_; size_t v___x_771_; 
v___x_770_ = ((size_t)1ULL);
v___x_771_ = lean_usize_add(v_i_745_, v___x_770_);
v_i_745_ = v___x_771_;
v_b_746_ = v___x_769_;
goto _start;
}
}
}
else
{
uint8_t v_tag_775_; 
lean_del_object(v___x_756_);
lean_dec(v_snd_754_);
lean_dec_ref(v_goal_742_);
v_tag_775_ = 1;
struct lean_results_1 _res = {v___y_760_, v_tag_775_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__3___boxed(lean_object* v_init_778_, lean_object* v_structId_779_, lean_object* v___x_780_, lean_object* v_goal_781_, lean_object* v_as_782_, lean_object* v_sz_783_, lean_object* v_i_784_, lean_object* v_b_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_){
_start:
{
size_t v_sz_boxed_791_; size_t v_i_boxed_792_; lean_object* v_res_793_; 
v_sz_boxed_791_ = lean_unbox_usize(v_sz_783_);
lean_dec(v_sz_783_);
v_i_boxed_792_ = lean_unbox_usize(v_i_784_);
lean_dec(v_i_784_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2_spec__3(v_init_778_, v_structId_779_, v___x_780_, v_goal_781_, v_as_782_, v_sz_boxed_791_, v_i_boxed_792_, v_b_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_);
v_res_793_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_793_, 0, _res.v0);
}
lean_dec(v___y_789_);
lean_dec_ref(v___y_788_);
lean_dec(v___y_787_);
lean_dec_ref(v___y_786_);
lean_dec_ref(v_as_782_);
lean_dec_ref(v___x_780_);
lean_dec(v_structId_779_);
lean_dec_ref(v_init_778_);
return v_res_793_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2___boxed(lean_object* v_init_794_, lean_object* v_structId_795_, lean_object* v___x_796_, lean_object* v_goal_797_, lean_object* v_n_798_, lean_object* v_b_799_, lean_object* v___y_800_, lean_object* v___y_801_, lean_object* v___y_802_, lean_object* v___y_803_, lean_object* v___y_804_){
_start:
{
lean_object* v_res_805_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2(v_init_794_, v_structId_795_, v___x_796_, v_goal_797_, v_n_798_, v_b_799_, v___y_800_, v___y_801_, v___y_802_, v___y_803_);
v_res_805_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_805_, 0, _res.v0);
}
lean_dec(v___y_803_);
lean_dec_ref(v___y_802_);
lean_dec(v___y_801_);
lean_dec_ref(v___y_800_);
lean_dec_ref(v_n_798_);
lean_dec_ref(v___x_796_);
lean_dec(v_structId_795_);
lean_dec_ref(v_init_794_);
return v_res_805_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__3_spec__6(lean_object* v_structId_806_, lean_object* v___x_807_, lean_object* v_goal_808_, lean_object* v_as_809_, size_t v_sz_810_, size_t v_i_811_, lean_object* v_b_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_){
_start:
{
uint8_t v___x_818_; 
v___x_818_ = lean_usize_dec_lt(v_i_811_, v_sz_810_);
if (v___x_818_ == 0)
{
uint8_t v_tag_819_; 
lean_dec_ref(v_goal_808_);
v_tag_819_ = 0;
struct lean_results_1 _res = {v_b_812_, v_tag_819_};
return _res;
}
else
{
lean_object* v_snd_820_; lean_object* v_a_821_; lean_object* v_fst_822_; lean_object* v_snd_823_; lean_object* v___x_825_; uint8_t v_isShared_826_; uint8_t v_isSharedCheck_844_; 
v_snd_820_ = lean_ctor_get(v_b_812_, 1);
lean_inc(v_snd_820_);
lean_dec_ref(v_b_812_);
v_a_821_ = lean_array_uget(v_as_809_, v_i_811_);
v_fst_822_ = lean_ctor_get(v_a_821_, 0);
v_snd_823_ = lean_ctor_get(v_a_821_, 1);
v_isSharedCheck_844_ = !lean_is_exclusive(v_a_821_);
if (v_isSharedCheck_844_ == 0)
{
v___x_825_ = v_a_821_;
v_isShared_826_ = v_isSharedCheck_844_;
goto v_resetjp_824_;
}
else
{
lean_inc(v_snd_823_);
lean_inc(v_fst_822_);
lean_dec(v_a_821_);
v___x_825_ = lean_box(0);
v_isShared_826_ = v_isSharedCheck_844_;
goto v_resetjp_824_;
}
v_resetjp_824_:
{
lean_object* v___x_827_; lean_object* v_a_829_; uint8_t v___x_837_; 
v___x_827_ = lean_box(0);
v___x_837_ = lean_nat_dec_eq(v_structId_806_, v_snd_823_);
lean_dec(v_snd_823_);
if (v___x_837_ == 0)
{
lean_dec(v_fst_822_);
v_a_829_ = v_snd_820_;
goto v___jp_828_;
}
else
{
uint8_t v___x_838_; 
v___x_838_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0___redArg(v_snd_820_, v_fst_822_);
if (v___x_838_ == 0)
{
lean_object* v___y_839_; uint8_t v___y_840_; 
lean_inc(v_snd_820_);
lean_inc(v_fst_822_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f(v_fst_822_, v___x_807_, v_snd_820_, v___y_813_, v___y_814_, v___y_815_, v___y_816_);
v___y_839_ = _res.v0;
v___y_840_ = _res.v1;
}
if (v___y_840_ == 0)
{
if (lean_obj_tag(v___y_839_) == 1)
{
lean_object* v_val_841_; lean_object* v___x_842_; 
v_val_841_ = lean_ctor_get(v___y_839_, 0);
lean_inc(v_val_841_);
lean_dec_ref_known(v___y_839_, 1);
lean_inc_ref(v_goal_808_);
v___x_842_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_808_, v_fst_822_, v_val_841_, v_snd_820_);
v_a_829_ = v___x_842_;
goto v___jp_828_;
}
else
{
lean_dec(v___y_839_);
lean_dec(v_fst_822_);
v_a_829_ = v_snd_820_;
goto v___jp_828_;
}
}
else
{
uint8_t v_tag_843_; 
lean_del_object(v___x_825_);
lean_dec(v_fst_822_);
lean_dec(v_snd_820_);
lean_dec_ref(v_goal_808_);
v_tag_843_ = 1;
struct lean_results_1 _res = {v___y_839_, v_tag_843_};
return _res;
}
}
else
{
lean_dec(v_fst_822_);
v_a_829_ = v_snd_820_;
goto v___jp_828_;
}
}
v___jp_828_:
{
lean_object* v___x_831_; 
if (v_isShared_826_ == 0)
{
lean_ctor_set(v___x_825_, 1, v_a_829_);
lean_ctor_set(v___x_825_, 0, v___x_827_);
v___x_831_ = v___x_825_;
goto v_reusejp_830_;
}
else
{
lean_object* v_reuseFailAlloc_836_; 
v_reuseFailAlloc_836_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_836_, 0, v___x_827_);
lean_ctor_set(v_reuseFailAlloc_836_, 1, v_a_829_);
v___x_831_ = v_reuseFailAlloc_836_;
goto v_reusejp_830_;
}
v_reusejp_830_:
{
size_t v___x_832_; size_t v___x_833_; 
v___x_832_ = ((size_t)1ULL);
v___x_833_ = lean_usize_add(v_i_811_, v___x_832_);
v_i_811_ = v___x_833_;
v_b_812_ = v___x_831_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__3_spec__6___boxed(lean_object* v_structId_845_, lean_object* v___x_846_, lean_object* v_goal_847_, lean_object* v_as_848_, lean_object* v_sz_849_, lean_object* v_i_850_, lean_object* v_b_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_){
_start:
{
size_t v_sz_boxed_857_; size_t v_i_boxed_858_; lean_object* v_res_859_; 
v_sz_boxed_857_ = lean_unbox_usize(v_sz_849_);
lean_dec(v_sz_849_);
v_i_boxed_858_ = lean_unbox_usize(v_i_850_);
lean_dec(v_i_850_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__3_spec__6(v_structId_845_, v___x_846_, v_goal_847_, v_as_848_, v_sz_boxed_857_, v_i_boxed_858_, v_b_851_, v___y_852_, v___y_853_, v___y_854_, v___y_855_);
v_res_859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_859_, 0, _res.v0);
}
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
lean_dec(v___y_853_);
lean_dec_ref(v___y_852_);
lean_dec_ref(v_as_848_);
lean_dec_ref(v___x_846_);
lean_dec(v_structId_845_);
return v_res_859_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__3(lean_object* v_structId_860_, lean_object* v___x_861_, lean_object* v_goal_862_, lean_object* v_as_863_, size_t v_sz_864_, size_t v_i_865_, lean_object* v_b_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_){
_start:
{
uint8_t v___x_872_; 
v___x_872_ = lean_usize_dec_lt(v_i_865_, v_sz_864_);
if (v___x_872_ == 0)
{
uint8_t v_tag_873_; 
lean_dec_ref(v_goal_862_);
v_tag_873_ = 0;
struct lean_results_1 _res = {v_b_866_, v_tag_873_};
return _res;
}
else
{
lean_object* v_snd_874_; lean_object* v_a_875_; lean_object* v_fst_876_; lean_object* v_snd_877_; lean_object* v___x_879_; uint8_t v_isShared_880_; uint8_t v_isSharedCheck_898_; 
v_snd_874_ = lean_ctor_get(v_b_866_, 1);
lean_inc(v_snd_874_);
lean_dec_ref(v_b_866_);
v_a_875_ = lean_array_uget(v_as_863_, v_i_865_);
v_fst_876_ = lean_ctor_get(v_a_875_, 0);
v_snd_877_ = lean_ctor_get(v_a_875_, 1);
v_isSharedCheck_898_ = !lean_is_exclusive(v_a_875_);
if (v_isSharedCheck_898_ == 0)
{
v___x_879_ = v_a_875_;
v_isShared_880_ = v_isSharedCheck_898_;
goto v_resetjp_878_;
}
else
{
lean_inc(v_snd_877_);
lean_inc(v_fst_876_);
lean_dec(v_a_875_);
v___x_879_ = lean_box(0);
v_isShared_880_ = v_isSharedCheck_898_;
goto v_resetjp_878_;
}
v_resetjp_878_:
{
lean_object* v___x_881_; lean_object* v_a_883_; uint8_t v___x_891_; 
v___x_881_ = lean_box(0);
v___x_891_ = lean_nat_dec_eq(v_structId_860_, v_snd_877_);
lean_dec(v_snd_877_);
if (v___x_891_ == 0)
{
lean_dec(v_fst_876_);
v_a_883_ = v_snd_874_;
goto v___jp_882_;
}
else
{
uint8_t v___x_892_; 
v___x_892_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0___redArg(v_snd_874_, v_fst_876_);
if (v___x_892_ == 0)
{
lean_object* v___y_893_; uint8_t v___y_894_; 
lean_inc(v_snd_874_);
lean_inc(v_fst_876_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f(v_fst_876_, v___x_861_, v_snd_874_, v___y_867_, v___y_868_, v___y_869_, v___y_870_);
v___y_893_ = _res.v0;
v___y_894_ = _res.v1;
}
if (v___y_894_ == 0)
{
if (lean_obj_tag(v___y_893_) == 1)
{
lean_object* v_val_895_; lean_object* v___x_896_; 
v_val_895_ = lean_ctor_get(v___y_893_, 0);
lean_inc(v_val_895_);
lean_dec_ref_known(v___y_893_, 1);
lean_inc_ref(v_goal_862_);
v___x_896_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_862_, v_fst_876_, v_val_895_, v_snd_874_);
v_a_883_ = v___x_896_;
goto v___jp_882_;
}
else
{
lean_dec(v___y_893_);
lean_dec(v_fst_876_);
v_a_883_ = v_snd_874_;
goto v___jp_882_;
}
}
else
{
uint8_t v_tag_897_; 
lean_del_object(v___x_879_);
lean_dec(v_fst_876_);
lean_dec(v_snd_874_);
lean_dec_ref(v_goal_862_);
v_tag_897_ = 1;
struct lean_results_1 _res = {v___y_893_, v_tag_897_};
return _res;
}
}
else
{
lean_dec(v_fst_876_);
v_a_883_ = v_snd_874_;
goto v___jp_882_;
}
}
v___jp_882_:
{
lean_object* v___x_885_; 
if (v_isShared_880_ == 0)
{
lean_ctor_set(v___x_879_, 1, v_a_883_);
lean_ctor_set(v___x_879_, 0, v___x_881_);
v___x_885_ = v___x_879_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_890_; 
v_reuseFailAlloc_890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_890_, 0, v___x_881_);
lean_ctor_set(v_reuseFailAlloc_890_, 1, v_a_883_);
v___x_885_ = v_reuseFailAlloc_890_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
size_t v___x_886_; size_t v___x_887_; 
v___x_886_ = ((size_t)1ULL);
v___x_887_ = lean_usize_add(v_i_865_, v___x_886_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__3_spec__6(v_structId_860_, v___x_861_, v_goal_862_, v_as_863_, v_sz_864_, v___x_887_, v___x_885_, v___y_867_, v___y_868_, v___y_869_, v___y_870_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__3___boxed(lean_object* v_structId_899_, lean_object* v___x_900_, lean_object* v_goal_901_, lean_object* v_as_902_, lean_object* v_sz_903_, lean_object* v_i_904_, lean_object* v_b_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_){
_start:
{
size_t v_sz_boxed_911_; size_t v_i_boxed_912_; lean_object* v_res_913_; 
v_sz_boxed_911_ = lean_unbox_usize(v_sz_903_);
lean_dec(v_sz_903_);
v_i_boxed_912_ = lean_unbox_usize(v_i_904_);
lean_dec(v_i_904_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__3(v_structId_899_, v___x_900_, v_goal_901_, v_as_902_, v_sz_boxed_911_, v_i_boxed_912_, v_b_905_, v___y_906_, v___y_907_, v___y_908_, v___y_909_);
v_res_913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_913_, 0, _res.v0);
}
lean_dec(v___y_909_);
lean_dec_ref(v___y_908_);
lean_dec(v___y_907_);
lean_dec_ref(v___y_906_);
lean_dec_ref(v_as_902_);
lean_dec_ref(v___x_900_);
lean_dec(v_structId_899_);
return v_res_913_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1(lean_object* v_structId_914_, lean_object* v___x_915_, lean_object* v_goal_916_, lean_object* v_t_917_, lean_object* v_init_918_, lean_object* v___y_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_){
_start:
{
lean_object* v_root_924_; lean_object* v_tail_925_; lean_object* v___y_926_; uint8_t v___y_927_; 
v_root_924_ = lean_ctor_get(v_t_917_, 0);
v_tail_925_ = lean_ctor_get(v_t_917_, 1);
lean_inc_ref(v_goal_916_);
lean_inc_ref(v_init_918_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__2(v_init_918_, v_structId_914_, v___x_915_, v_goal_916_, v_root_924_, v_init_918_, v___y_919_, v___y_920_, v___y_921_, v___y_922_);
v___y_926_ = _res.v0;
v___y_927_ = _res.v1;
}
lean_dec_ref(v_init_918_);
if (v___y_927_ == 0)
{
if (lean_obj_tag(v___y_926_) == 0)
{
lean_object* v_a_928_; uint8_t v_tag_929_; 
lean_dec_ref(v_goal_916_);
v_a_928_ = lean_ctor_get(v___y_926_, 0);
lean_inc(v_a_928_);
lean_dec_ref_known(v___y_926_, 1);
v_tag_929_ = 0;
struct lean_results_1 _res = {v_a_928_, v_tag_929_};
return _res;
}
else
{
lean_object* v_a_930_; lean_object* v___x_931_; lean_object* v___x_932_; size_t v_sz_933_; size_t v___x_934_; lean_object* v___y_935_; uint8_t v___y_936_; 
v_a_930_ = lean_ctor_get(v___y_926_, 0);
lean_inc(v_a_930_);
lean_dec_ref_known(v___y_926_, 1);
v___x_931_ = lean_box(0);
v___x_932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_932_, 0, v___x_931_);
lean_ctor_set(v___x_932_, 1, v_a_930_);
v_sz_933_ = lean_array_size(v_tail_925_);
v___x_934_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1_spec__3(v_structId_914_, v___x_915_, v_goal_916_, v_tail_925_, v_sz_933_, v___x_934_, v___x_932_, v___y_919_, v___y_920_, v___y_921_, v___y_922_);
v___y_935_ = _res.v0;
v___y_936_ = _res.v1;
}
if (v___y_936_ == 0)
{
lean_object* v_fst_937_; 
v_fst_937_ = lean_ctor_get(v___y_935_, 0);
if (!lean_is_scalar(v_fst_937_))
{
lean_object* v_val_940_; uint8_t v_tag_941_; 
lean_inc_ref(v_fst_937_);
lean_dec(v___y_935_);
v_val_940_ = lean_ctor_get(v_fst_937_, 0);
lean_inc(v_val_940_);
lean_dec_ref_known(v_fst_937_, 1);
v_tag_941_ = 0;
struct lean_results_1 _res = {v_val_940_, v_tag_941_};
return _res;
}
else
{
lean_object* v_snd_938_; uint8_t v_tag_939_; 
v_snd_938_ = lean_ctor_get(v___y_935_, 1);
lean_inc(v_snd_938_);
lean_dec(v___y_935_);
v_tag_939_ = 0;
struct lean_results_1 _res = {v_snd_938_, v_tag_939_};
return _res;
}
}
else
{
uint8_t v_tag_942_; 
v_tag_942_ = 1;
struct lean_results_1 _res = {v___y_935_, v_tag_942_};
return _res;
}
}
}
else
{
uint8_t v_tag_943_; 
lean_dec_ref(v_goal_916_);
v_tag_943_ = 1;
struct lean_results_1 _res = {v___y_926_, v_tag_943_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1___boxed(lean_object* v_structId_944_, lean_object* v___x_945_, lean_object* v_goal_946_, lean_object* v_t_947_, lean_object* v_init_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_){
_start:
{
lean_object* v_res_954_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1(v_structId_944_, v___x_945_, v_goal_946_, v_t_947_, v_init_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_);
v_res_954_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_954_, 0, _res.v0);
}
lean_dec(v___y_952_);
lean_dec_ref(v___y_951_);
lean_dec(v___y_950_);
lean_dec_ref(v___y_949_);
lean_dec_ref(v_t_947_);
lean_dec_ref(v___x_945_);
lean_dec(v_structId_944_);
return v_res_954_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms(lean_object* v_goal_955_, lean_object* v_structId_956_, lean_object* v_model_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_){
_start:
{
lean_object* v_ref_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___y_966_; uint8_t v___y_967_; 
v_ref_963_ = lean_ctor_get(v_a_960_, 2);
v___x_964_ = l_Lean_Meta_Grind_Arith_Linear_instInhabitedStruct_default;
v___x_965_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_getStateCoreImpl___redArg(v___x_965_, v_goal_955_);
v___y_966_ = _res.v0;
v___y_967_ = _res.v1;
}
if (v___y_967_ == 0)
{
lean_object* v_structs_968_; lean_object* v_exprToStructIdEntries_969_; lean_object* v___x_970_; lean_object* v___y_971_; uint8_t v___y_972_; 
v_structs_968_ = lean_ctor_get(v___y_966_, 0);
lean_inc_ref(v_structs_968_);
v_exprToStructIdEntries_969_ = lean_ctor_get(v___y_966_, 3);
lean_inc_ref(v_exprToStructIdEntries_969_);
lean_dec(v___y_966_);
v___x_970_ = lean_array_get(v___x_964_, v_structs_968_, v_structId_956_);
lean_dec_ref(v_structs_968_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__1(v_structId_956_, v___x_970_, v_goal_955_, v_exprToStructIdEntries_969_, v_model_957_, v_a_958_, v_a_959_, v_a_960_, v_a_961_);
v___y_971_ = _res.v0;
v___y_972_ = _res.v1;
}
lean_dec_ref(v_exprToStructIdEntries_969_);
lean_dec(v___x_970_);
struct lean_results_1 _res = {v___y_971_, v___y_972_};
return _res;
}
else
{
lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; uint8_t v_tag_977_; 
lean_dec_ref(v_model_957_);
lean_dec_ref(v_goal_955_);
v___x_973_ = lean_io_error_to_string(v___y_966_);
v___x_974_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_974_, 0, v___x_973_);
v___x_975_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_975_, 0, v___x_974_);
lean_inc(v_ref_963_);
v___x_976_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_976_, 0, v_ref_963_);
lean_ctor_set(v___x_976_, 1, v___x_975_);
v_tag_977_ = 1;
struct lean_results_1 _res = {v___x_976_, v_tag_977_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms___boxed(lean_object* v_goal_978_, lean_object* v_structId_979_, lean_object* v_model_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_){
_start:
{
lean_object* v_res_986_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms(v_goal_978_, v_structId_979_, v_model_980_, v_a_981_, v_a_982_, v_a_983_, v_a_984_);
v_res_986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_986_, 0, _res.v0);
}
lean_dec(v_a_984_);
lean_dec_ref(v_a_983_);
lean_dec(v_a_982_);
lean_dec_ref(v_a_981_);
lean_dec(v_structId_979_);
return v_res_986_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0(lean_object* v_00_u03b2_987_, lean_object* v_m_988_, lean_object* v_a_989_){
_start:
{
uint8_t v___x_990_; 
v___x_990_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0___redArg(v_m_988_, v_a_989_);
return v___x_990_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0___boxed(lean_object* v_00_u03b2_991_, lean_object* v_m_992_, lean_object* v_a_993_){
_start:
{
uint8_t v_res_994_; lean_object* v_r_995_; 
v_res_994_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0(v_00_u03b2_991_, v_m_992_, v_a_993_);
lean_dec_ref(v_a_993_);
lean_dec_ref(v_m_992_);
v_r_995_ = lean_box(v_res_994_);
return v_r_995_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0_spec__0(lean_object* v_00_u03b2_996_, lean_object* v_a_997_, lean_object* v_x_998_){
_start:
{
uint8_t v___x_999_; 
v___x_999_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0_spec__0___redArg(v_a_997_, v_x_998_);
return v___x_999_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1000_, lean_object* v_a_1001_, lean_object* v_x_1002_){
_start:
{
uint8_t v_res_1003_; lean_object* v_r_1004_; 
v_res_1003_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms_spec__0_spec__0(v_00_u03b2_1000_, v_a_1001_, v_x_1002_);
lean_dec(v_x_1002_);
lean_dec_ref(v_a_1001_);
v_r_1004_ = lean_box(v_res_1003_);
return v_r_1004_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__2_spec__4(lean_object* v_goal_1005_, lean_object* v___x_1006_, lean_object* v_as_1007_, size_t v_sz_1008_, size_t v_i_1009_, lean_object* v_b_1010_, lean_object* v___y_1011_, lean_object* v___y_1012_, lean_object* v___y_1013_, lean_object* v___y_1014_){
_start:
{
uint8_t v___x_1016_; 
v___x_1016_ = lean_usize_dec_lt(v_i_1009_, v_sz_1008_);
if (v___x_1016_ == 0)
{
uint8_t v_tag_1017_; 
lean_dec_ref(v___x_1006_);
lean_dec_ref(v_goal_1005_);
v_tag_1017_ = 0;
struct lean_results_1 _res = {v_b_1010_, v_tag_1017_};
return _res;
}
else
{
lean_object* v_snd_1018_; lean_object* v___x_1020_; uint8_t v_isShared_1021_; uint8_t v_isSharedCheck_1046_; 
v_snd_1018_ = lean_ctor_get(v_b_1010_, 1);
v_isSharedCheck_1046_ = !lean_is_exclusive(v_b_1010_);
if (v_isSharedCheck_1046_ == 0)
{
lean_object* v_unused_1047_; 
v_unused_1047_ = lean_ctor_get(v_b_1010_, 0);
lean_dec(v_unused_1047_);
v___x_1020_ = v_b_1010_;
v_isShared_1021_ = v_isSharedCheck_1046_;
goto v_resetjp_1019_;
}
else
{
lean_inc(v_snd_1018_);
lean_dec(v_b_1010_);
v___x_1020_ = lean_box(0);
v_isShared_1021_ = v_isSharedCheck_1046_;
goto v_resetjp_1019_;
}
v_resetjp_1019_:
{
lean_object* v___x_1022_; lean_object* v_a_1024_; lean_object* v_a_1032_; lean_object* v___y_1033_; uint8_t v___y_1034_; 
v___x_1022_ = lean_box(0);
v_a_1032_ = lean_array_uget_borrowed(v_as_1007_, v_i_1009_);
lean_inc(v_a_1032_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_1005_, v_a_1032_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_);
v___y_1033_ = _res.v0;
v___y_1034_ = _res.v1;
}
if (v___y_1034_ == 0)
{
uint8_t v___x_1035_; 
v___x_1035_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_1033_);
if (v___x_1035_ == 0)
{
lean_dec(v___y_1033_);
v_a_1024_ = v_snd_1018_;
goto v___jp_1023_;
}
else
{
lean_object* v_type_1036_; lean_object* v___y_1037_; uint8_t v___y_1038_; 
v_type_1036_ = lean_ctor_get(v___x_1006_, 2);
lean_inc(v___y_1033_);
lean_inc_ref(v_type_1036_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType(v_type_1036_, v___y_1033_, v___y_1011_, v___y_1012_, v___y_1013_, v___y_1014_);
v___y_1037_ = _res.v0;
v___y_1038_ = _res.v1;
}
if (v___y_1038_ == 0)
{
uint8_t v___x_1039_; 
v___x_1039_ = lean_unbox(v___y_1037_);
lean_dec(v___y_1037_);
if (v___x_1039_ == 0)
{
lean_dec(v___y_1033_);
v_a_1024_ = v_snd_1018_;
goto v___jp_1023_;
}
else
{
lean_object* v_self_1040_; lean_object* v___x_1041_; 
v_self_1040_ = lean_ctor_get(v___y_1033_, 0);
lean_inc_ref(v_self_1040_);
lean_dec(v___y_1033_);
v___x_1041_ = l_Lean_Meta_Grind_Arith_Linear_getAssignment_x3f(v___x_1006_, v_self_1040_);
if (lean_obj_tag(v___x_1041_) == 1)
{
lean_object* v_val_1042_; lean_object* v___x_1043_; 
v_val_1042_ = lean_ctor_get(v___x_1041_, 0);
lean_inc(v_val_1042_);
lean_dec_ref_known(v___x_1041_, 1);
lean_inc_ref(v_goal_1005_);
v___x_1043_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_1005_, v_self_1040_, v_val_1042_, v_snd_1018_);
v_a_1024_ = v___x_1043_;
goto v___jp_1023_;
}
else
{
lean_dec(v___x_1041_);
lean_dec_ref(v_self_1040_);
v_a_1024_ = v_snd_1018_;
goto v___jp_1023_;
}
}
}
else
{
uint8_t v_tag_1044_; 
lean_dec(v___y_1033_);
lean_del_object(v___x_1020_);
lean_dec(v_snd_1018_);
lean_dec_ref(v___x_1006_);
lean_dec_ref(v_goal_1005_);
v_tag_1044_ = 1;
struct lean_results_1 _res = {v___y_1037_, v_tag_1044_};
return _res;
}
}
}
else
{
uint8_t v_tag_1045_; 
lean_del_object(v___x_1020_);
lean_dec(v_snd_1018_);
lean_dec_ref(v___x_1006_);
lean_dec_ref(v_goal_1005_);
v_tag_1045_ = 1;
struct lean_results_1 _res = {v___y_1033_, v_tag_1045_};
return _res;
}
v___jp_1023_:
{
lean_object* v___x_1026_; 
if (v_isShared_1021_ == 0)
{
lean_ctor_set(v___x_1020_, 1, v_a_1024_);
lean_ctor_set(v___x_1020_, 0, v___x_1022_);
v___x_1026_ = v___x_1020_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v___x_1022_);
lean_ctor_set(v_reuseFailAlloc_1031_, 1, v_a_1024_);
v___x_1026_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
size_t v___x_1027_; size_t v___x_1028_; 
v___x_1027_ = ((size_t)1ULL);
v___x_1028_ = lean_usize_add(v_i_1009_, v___x_1027_);
v_i_1009_ = v___x_1028_;
v_b_1010_ = v___x_1026_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_goal_1048_, lean_object* v___x_1049_, lean_object* v_as_1050_, lean_object* v_sz_1051_, lean_object* v_i_1052_, lean_object* v_b_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_){
_start:
{
size_t v_sz_boxed_1059_; size_t v_i_boxed_1060_; lean_object* v_res_1061_; 
v_sz_boxed_1059_ = lean_unbox_usize(v_sz_1051_);
lean_dec(v_sz_1051_);
v_i_boxed_1060_ = lean_unbox_usize(v_i_1052_);
lean_dec(v_i_1052_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__2_spec__4(v_goal_1048_, v___x_1049_, v_as_1050_, v_sz_boxed_1059_, v_i_boxed_1060_, v_b_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_);
v_res_1061_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1061_, 0, _res.v0);
}
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec(v___y_1055_);
lean_dec_ref(v___y_1054_);
lean_dec_ref(v_as_1050_);
return v_res_1061_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__2(lean_object* v_goal_1062_, lean_object* v___x_1063_, lean_object* v_as_1064_, size_t v_sz_1065_, size_t v_i_1066_, lean_object* v_b_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_){
_start:
{
uint8_t v___x_1073_; 
v___x_1073_ = lean_usize_dec_lt(v_i_1066_, v_sz_1065_);
if (v___x_1073_ == 0)
{
uint8_t v_tag_1074_; 
lean_dec_ref(v___x_1063_);
lean_dec_ref(v_goal_1062_);
v_tag_1074_ = 0;
struct lean_results_1 _res = {v_b_1067_, v_tag_1074_};
return _res;
}
else
{
lean_object* v_snd_1075_; lean_object* v___x_1077_; uint8_t v_isShared_1078_; uint8_t v_isSharedCheck_1103_; 
v_snd_1075_ = lean_ctor_get(v_b_1067_, 1);
v_isSharedCheck_1103_ = !lean_is_exclusive(v_b_1067_);
if (v_isSharedCheck_1103_ == 0)
{
lean_object* v_unused_1104_; 
v_unused_1104_ = lean_ctor_get(v_b_1067_, 0);
lean_dec(v_unused_1104_);
v___x_1077_ = v_b_1067_;
v_isShared_1078_ = v_isSharedCheck_1103_;
goto v_resetjp_1076_;
}
else
{
lean_inc(v_snd_1075_);
lean_dec(v_b_1067_);
v___x_1077_ = lean_box(0);
v_isShared_1078_ = v_isSharedCheck_1103_;
goto v_resetjp_1076_;
}
v_resetjp_1076_:
{
lean_object* v___x_1079_; lean_object* v_a_1081_; lean_object* v_a_1089_; lean_object* v___y_1090_; uint8_t v___y_1091_; 
v___x_1079_ = lean_box(0);
v_a_1089_ = lean_array_uget_borrowed(v_as_1064_, v_i_1066_);
lean_inc(v_a_1089_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_1062_, v_a_1089_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_);
v___y_1090_ = _res.v0;
v___y_1091_ = _res.v1;
}
if (v___y_1091_ == 0)
{
uint8_t v___x_1092_; 
v___x_1092_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_1090_);
if (v___x_1092_ == 0)
{
lean_dec(v___y_1090_);
v_a_1081_ = v_snd_1075_;
goto v___jp_1080_;
}
else
{
lean_object* v_type_1093_; lean_object* v___y_1094_; uint8_t v___y_1095_; 
v_type_1093_ = lean_ctor_get(v___x_1063_, 2);
lean_inc(v___y_1090_);
lean_inc_ref(v_type_1093_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType(v_type_1093_, v___y_1090_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_);
v___y_1094_ = _res.v0;
v___y_1095_ = _res.v1;
}
if (v___y_1095_ == 0)
{
uint8_t v___x_1096_; 
v___x_1096_ = lean_unbox(v___y_1094_);
lean_dec(v___y_1094_);
if (v___x_1096_ == 0)
{
lean_dec(v___y_1090_);
v_a_1081_ = v_snd_1075_;
goto v___jp_1080_;
}
else
{
lean_object* v_self_1097_; lean_object* v___x_1098_; 
v_self_1097_ = lean_ctor_get(v___y_1090_, 0);
lean_inc_ref(v_self_1097_);
lean_dec(v___y_1090_);
v___x_1098_ = l_Lean_Meta_Grind_Arith_Linear_getAssignment_x3f(v___x_1063_, v_self_1097_);
if (lean_obj_tag(v___x_1098_) == 1)
{
lean_object* v_val_1099_; lean_object* v___x_1100_; 
v_val_1099_ = lean_ctor_get(v___x_1098_, 0);
lean_inc(v_val_1099_);
lean_dec_ref_known(v___x_1098_, 1);
lean_inc_ref(v_goal_1062_);
v___x_1100_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_1062_, v_self_1097_, v_val_1099_, v_snd_1075_);
v_a_1081_ = v___x_1100_;
goto v___jp_1080_;
}
else
{
lean_dec(v___x_1098_);
lean_dec_ref(v_self_1097_);
v_a_1081_ = v_snd_1075_;
goto v___jp_1080_;
}
}
}
else
{
uint8_t v_tag_1101_; 
lean_dec(v___y_1090_);
lean_del_object(v___x_1077_);
lean_dec(v_snd_1075_);
lean_dec_ref(v___x_1063_);
lean_dec_ref(v_goal_1062_);
v_tag_1101_ = 1;
struct lean_results_1 _res = {v___y_1094_, v_tag_1101_};
return _res;
}
}
}
else
{
uint8_t v_tag_1102_; 
lean_del_object(v___x_1077_);
lean_dec(v_snd_1075_);
lean_dec_ref(v___x_1063_);
lean_dec_ref(v_goal_1062_);
v_tag_1102_ = 1;
struct lean_results_1 _res = {v___y_1090_, v_tag_1102_};
return _res;
}
v___jp_1080_:
{
lean_object* v___x_1083_; 
if (v_isShared_1078_ == 0)
{
lean_ctor_set(v___x_1077_, 1, v_a_1081_);
lean_ctor_set(v___x_1077_, 0, v___x_1079_);
v___x_1083_ = v___x_1077_;
goto v_reusejp_1082_;
}
else
{
lean_object* v_reuseFailAlloc_1088_; 
v_reuseFailAlloc_1088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1088_, 0, v___x_1079_);
lean_ctor_set(v_reuseFailAlloc_1088_, 1, v_a_1081_);
v___x_1083_ = v_reuseFailAlloc_1088_;
goto v_reusejp_1082_;
}
v_reusejp_1082_:
{
size_t v___x_1084_; size_t v___x_1085_; 
v___x_1084_ = ((size_t)1ULL);
v___x_1085_ = lean_usize_add(v_i_1066_, v___x_1084_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__2_spec__4(v_goal_1062_, v___x_1063_, v_as_1064_, v_sz_1065_, v___x_1085_, v___x_1083_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__2___boxed(lean_object* v_goal_1105_, lean_object* v___x_1106_, lean_object* v_as_1107_, lean_object* v_sz_1108_, lean_object* v_i_1109_, lean_object* v_b_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_){
_start:
{
size_t v_sz_boxed_1116_; size_t v_i_boxed_1117_; lean_object* v_res_1118_; 
v_sz_boxed_1116_ = lean_unbox_usize(v_sz_1108_);
lean_dec(v_sz_1108_);
v_i_boxed_1117_ = lean_unbox_usize(v_i_1109_);
lean_dec(v_i_1109_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__2(v_goal_1105_, v___x_1106_, v_as_1107_, v_sz_boxed_1116_, v_i_boxed_1117_, v_b_1110_, v___y_1111_, v___y_1112_, v___y_1113_, v___y_1114_);
v_res_1118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1118_, 0, _res.v0);
}
lean_dec(v___y_1114_);
lean_dec_ref(v___y_1113_);
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec_ref(v_as_1107_);
return v_res_1118_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0(lean_object* v_init_1119_, lean_object* v_goal_1120_, lean_object* v___x_1121_, lean_object* v_n_1122_, lean_object* v_b_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_){
_start:
{
if (lean_ptr_tag(v_n_1122_) == 0)
{
lean_object* v_cs_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; size_t v_sz_1132_; size_t v___x_1133_; lean_object* v___y_1134_; uint8_t v___y_1135_; 
v_cs_1129_ = lean_ctor_get(v_n_1122_, 0);
v___x_1130_ = lean_box(0);
v___x_1131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1131_, 0, v___x_1130_);
lean_ctor_set(v___x_1131_, 1, v_b_1123_);
v_sz_1132_ = lean_array_size(v_cs_1129_);
v___x_1133_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__1(v_init_1119_, v_goal_1120_, v___x_1121_, v_cs_1129_, v_sz_1132_, v___x_1133_, v___x_1131_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_);
v___y_1134_ = _res.v0;
v___y_1135_ = _res.v1;
}
if (v___y_1135_ == 0)
{
lean_object* v_fst_1136_; 
v_fst_1136_ = lean_ctor_get(v___y_1134_, 0);
if (!lean_is_scalar(v_fst_1136_))
{
lean_object* v_val_1140_; uint8_t v_tag_1141_; 
lean_inc_ref(v_fst_1136_);
lean_dec(v___y_1134_);
v_val_1140_ = lean_ctor_get(v_fst_1136_, 0);
lean_inc(v_val_1140_);
lean_dec_ref_known(v_fst_1136_, 1);
v_tag_1141_ = 0;
struct lean_results_1 _res = {v_val_1140_, v_tag_1141_};
return _res;
}
else
{
lean_object* v_snd_1137_; lean_object* v___x_1138_; uint8_t v_tag_1139_; 
v_snd_1137_ = lean_ctor_get(v___y_1134_, 1);
lean_inc(v_snd_1137_);
lean_dec(v___y_1134_);
v___x_1138_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1138_, 0, v_snd_1137_);
v_tag_1139_ = 0;
struct lean_results_1 _res = {v___x_1138_, v_tag_1139_};
return _res;
}
}
else
{
uint8_t v_tag_1142_; 
v_tag_1142_ = 1;
struct lean_results_1 _res = {v___y_1134_, v_tag_1142_};
return _res;
}
}
else
{
lean_object* v_vs_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; size_t v_sz_1146_; size_t v___x_1147_; lean_object* v___y_1148_; uint8_t v___y_1149_; 
v_vs_1143_ = lean_ctor_get(v_n_1122_, 0);
v___x_1144_ = lean_box(0);
v___x_1145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1145_, 0, v___x_1144_);
lean_ctor_set(v___x_1145_, 1, v_b_1123_);
v_sz_1146_ = lean_array_size(v_vs_1143_);
v___x_1147_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__2(v_goal_1120_, v___x_1121_, v_vs_1143_, v_sz_1146_, v___x_1147_, v___x_1145_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_);
v___y_1148_ = _res.v0;
v___y_1149_ = _res.v1;
}
if (v___y_1149_ == 0)
{
lean_object* v_fst_1150_; 
v_fst_1150_ = lean_ctor_get(v___y_1148_, 0);
if (!lean_is_scalar(v_fst_1150_))
{
lean_object* v_val_1154_; uint8_t v_tag_1155_; 
lean_inc_ref(v_fst_1150_);
lean_dec(v___y_1148_);
v_val_1154_ = lean_ctor_get(v_fst_1150_, 0);
lean_inc(v_val_1154_);
lean_dec_ref_known(v_fst_1150_, 1);
v_tag_1155_ = 0;
struct lean_results_1 _res = {v_val_1154_, v_tag_1155_};
return _res;
}
else
{
lean_object* v_snd_1151_; lean_object* v___x_1152_; uint8_t v_tag_1153_; 
v_snd_1151_ = lean_ctor_get(v___y_1148_, 1);
lean_inc(v_snd_1151_);
lean_dec(v___y_1148_);
v___x_1152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1152_, 0, v_snd_1151_);
v_tag_1153_ = 0;
struct lean_results_1 _res = {v___x_1152_, v_tag_1153_};
return _res;
}
}
else
{
uint8_t v_tag_1156_; 
v_tag_1156_ = 1;
struct lean_results_1 _res = {v___y_1148_, v_tag_1156_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__1(lean_object* v_init_1157_, lean_object* v_goal_1158_, lean_object* v___x_1159_, lean_object* v_as_1160_, size_t v_sz_1161_, size_t v_i_1162_, lean_object* v_b_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_){
_start:
{
uint8_t v___x_1169_; 
v___x_1169_ = lean_usize_dec_lt(v_i_1162_, v_sz_1161_);
if (v___x_1169_ == 0)
{
uint8_t v_tag_1170_; 
lean_dec_ref(v___x_1159_);
lean_dec_ref(v_goal_1158_);
v_tag_1170_ = 0;
struct lean_results_1 _res = {v_b_1163_, v_tag_1170_};
return _res;
}
else
{
lean_object* v_snd_1171_; lean_object* v___x_1173_; uint8_t v_isShared_1174_; uint8_t v_isSharedCheck_1193_; 
v_snd_1171_ = lean_ctor_get(v_b_1163_, 1);
v_isSharedCheck_1193_ = !lean_is_exclusive(v_b_1163_);
if (v_isSharedCheck_1193_ == 0)
{
lean_object* v_unused_1194_; 
v_unused_1194_ = lean_ctor_get(v_b_1163_, 0);
lean_dec(v_unused_1194_);
v___x_1173_ = v_b_1163_;
v_isShared_1174_ = v_isSharedCheck_1193_;
goto v_resetjp_1172_;
}
else
{
lean_inc(v_snd_1171_);
lean_dec(v_b_1163_);
v___x_1173_ = lean_box(0);
v_isShared_1174_ = v_isSharedCheck_1193_;
goto v_resetjp_1172_;
}
v_resetjp_1172_:
{
lean_object* v___x_1175_; lean_object* v_a_1176_; lean_object* v___y_1177_; uint8_t v___y_1178_; 
v___x_1175_ = lean_box(0);
v_a_1176_ = lean_array_uget_borrowed(v_as_1160_, v_i_1162_);
lean_inc(v_snd_1171_);
lean_inc_ref(v___x_1159_);
lean_inc_ref(v_goal_1158_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0(v_init_1157_, v_goal_1158_, v___x_1159_, v_a_1176_, v_snd_1171_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_);
v___y_1177_ = _res.v0;
v___y_1178_ = _res.v1;
}
if (v___y_1178_ == 0)
{
if (lean_obj_tag(v___y_1177_) == 0)
{
lean_object* v___x_1179_; lean_object* v___x_1181_; 
lean_dec_ref(v___x_1159_);
lean_dec_ref(v_goal_1158_);
v___x_1179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1179_, 0, v___y_1177_);
if (v_isShared_1174_ == 0)
{
lean_ctor_set(v___x_1173_, 0, v___x_1179_);
v___x_1181_ = v___x_1173_;
goto v_reusejp_1180_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v___x_1179_);
lean_ctor_set(v_reuseFailAlloc_1183_, 1, v_snd_1171_);
v___x_1181_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1180_;
}
v_reusejp_1180_:
{
uint8_t v_tag_1182_; 
v_tag_1182_ = 0;
struct lean_results_1 _res = {v___x_1181_, v_tag_1182_};
return _res;
}
}
else
{
lean_object* v_a_1184_; lean_object* v___x_1186_; 
lean_dec(v_snd_1171_);
v_a_1184_ = lean_ctor_get(v___y_1177_, 0);
lean_inc(v_a_1184_);
lean_dec_ref_known(v___y_1177_, 1);
if (v_isShared_1174_ == 0)
{
lean_ctor_set(v___x_1173_, 1, v_a_1184_);
lean_ctor_set(v___x_1173_, 0, v___x_1175_);
v___x_1186_ = v___x_1173_;
goto v_reusejp_1185_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1191_, 0, v___x_1175_);
lean_ctor_set(v_reuseFailAlloc_1191_, 1, v_a_1184_);
v___x_1186_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1185_;
}
v_reusejp_1185_:
{
size_t v___x_1187_; size_t v___x_1188_; 
v___x_1187_ = ((size_t)1ULL);
v___x_1188_ = lean_usize_add(v_i_1162_, v___x_1187_);
v_i_1162_ = v___x_1188_;
v_b_1163_ = v___x_1186_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1192_; 
lean_del_object(v___x_1173_);
lean_dec(v_snd_1171_);
lean_dec_ref(v___x_1159_);
lean_dec_ref(v_goal_1158_);
v_tag_1192_ = 1;
struct lean_results_1 _res = {v___y_1177_, v_tag_1192_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__1___boxed(lean_object* v_init_1195_, lean_object* v_goal_1196_, lean_object* v___x_1197_, lean_object* v_as_1198_, lean_object* v_sz_1199_, lean_object* v_i_1200_, lean_object* v_b_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_){
_start:
{
size_t v_sz_boxed_1207_; size_t v_i_boxed_1208_; lean_object* v_res_1209_; 
v_sz_boxed_1207_ = lean_unbox_usize(v_sz_1199_);
lean_dec(v_sz_1199_);
v_i_boxed_1208_ = lean_unbox_usize(v_i_1200_);
lean_dec(v_i_1200_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0_spec__1(v_init_1195_, v_goal_1196_, v___x_1197_, v_as_1198_, v_sz_boxed_1207_, v_i_boxed_1208_, v_b_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_);
v_res_1209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1209_, 0, _res.v0);
}
lean_dec(v___y_1205_);
lean_dec_ref(v___y_1204_);
lean_dec(v___y_1203_);
lean_dec_ref(v___y_1202_);
lean_dec_ref(v_as_1198_);
lean_dec_ref(v_init_1195_);
return v_res_1209_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0___boxed(lean_object* v_init_1210_, lean_object* v_goal_1211_, lean_object* v___x_1212_, lean_object* v_n_1213_, lean_object* v_b_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_){
_start:
{
lean_object* v_res_1220_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0(v_init_1210_, v_goal_1211_, v___x_1212_, v_n_1213_, v_b_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_);
v_res_1220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1220_, 0, _res.v0);
}
lean_dec(v___y_1218_);
lean_dec_ref(v___y_1217_);
lean_dec(v___y_1216_);
lean_dec_ref(v___y_1215_);
lean_dec_ref(v_n_1213_);
lean_dec_ref(v_init_1210_);
return v_res_1220_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__1_spec__4(lean_object* v_goal_1221_, lean_object* v___x_1222_, lean_object* v_as_1223_, size_t v_sz_1224_, size_t v_i_1225_, lean_object* v_b_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_){
_start:
{
uint8_t v___x_1232_; 
v___x_1232_ = lean_usize_dec_lt(v_i_1225_, v_sz_1224_);
if (v___x_1232_ == 0)
{
uint8_t v_tag_1233_; 
lean_dec_ref(v___x_1222_);
lean_dec_ref(v_goal_1221_);
v_tag_1233_ = 0;
struct lean_results_1 _res = {v_b_1226_, v_tag_1233_};
return _res;
}
else
{
lean_object* v_snd_1234_; lean_object* v___x_1236_; uint8_t v_isShared_1237_; uint8_t v_isSharedCheck_1262_; 
v_snd_1234_ = lean_ctor_get(v_b_1226_, 1);
v_isSharedCheck_1262_ = !lean_is_exclusive(v_b_1226_);
if (v_isSharedCheck_1262_ == 0)
{
lean_object* v_unused_1263_; 
v_unused_1263_ = lean_ctor_get(v_b_1226_, 0);
lean_dec(v_unused_1263_);
v___x_1236_ = v_b_1226_;
v_isShared_1237_ = v_isSharedCheck_1262_;
goto v_resetjp_1235_;
}
else
{
lean_inc(v_snd_1234_);
lean_dec(v_b_1226_);
v___x_1236_ = lean_box(0);
v_isShared_1237_ = v_isSharedCheck_1262_;
goto v_resetjp_1235_;
}
v_resetjp_1235_:
{
lean_object* v___x_1238_; lean_object* v_a_1240_; lean_object* v_a_1248_; lean_object* v___y_1249_; uint8_t v___y_1250_; 
v___x_1238_ = lean_box(0);
v_a_1248_ = lean_array_uget_borrowed(v_as_1223_, v_i_1225_);
lean_inc(v_a_1248_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_1221_, v_a_1248_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_);
v___y_1249_ = _res.v0;
v___y_1250_ = _res.v1;
}
if (v___y_1250_ == 0)
{
uint8_t v___x_1251_; 
v___x_1251_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_1249_);
if (v___x_1251_ == 0)
{
lean_dec(v___y_1249_);
v_a_1240_ = v_snd_1234_;
goto v___jp_1239_;
}
else
{
lean_object* v_type_1252_; lean_object* v___y_1253_; uint8_t v___y_1254_; 
v_type_1252_ = lean_ctor_get(v___x_1222_, 2);
lean_inc(v___y_1249_);
lean_inc_ref(v_type_1252_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType(v_type_1252_, v___y_1249_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_);
v___y_1253_ = _res.v0;
v___y_1254_ = _res.v1;
}
if (v___y_1254_ == 0)
{
uint8_t v___x_1255_; 
v___x_1255_ = lean_unbox(v___y_1253_);
lean_dec(v___y_1253_);
if (v___x_1255_ == 0)
{
lean_dec(v___y_1249_);
v_a_1240_ = v_snd_1234_;
goto v___jp_1239_;
}
else
{
lean_object* v_self_1256_; lean_object* v___x_1257_; 
v_self_1256_ = lean_ctor_get(v___y_1249_, 0);
lean_inc_ref(v_self_1256_);
lean_dec(v___y_1249_);
v___x_1257_ = l_Lean_Meta_Grind_Arith_Linear_getAssignment_x3f(v___x_1222_, v_self_1256_);
if (lean_obj_tag(v___x_1257_) == 1)
{
lean_object* v_val_1258_; lean_object* v___x_1259_; 
v_val_1258_ = lean_ctor_get(v___x_1257_, 0);
lean_inc(v_val_1258_);
lean_dec_ref_known(v___x_1257_, 1);
lean_inc_ref(v_goal_1221_);
v___x_1259_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_1221_, v_self_1256_, v_val_1258_, v_snd_1234_);
v_a_1240_ = v___x_1259_;
goto v___jp_1239_;
}
else
{
lean_dec(v___x_1257_);
lean_dec_ref(v_self_1256_);
v_a_1240_ = v_snd_1234_;
goto v___jp_1239_;
}
}
}
else
{
uint8_t v_tag_1260_; 
lean_dec(v___y_1249_);
lean_del_object(v___x_1236_);
lean_dec(v_snd_1234_);
lean_dec_ref(v___x_1222_);
lean_dec_ref(v_goal_1221_);
v_tag_1260_ = 1;
struct lean_results_1 _res = {v___y_1253_, v_tag_1260_};
return _res;
}
}
}
else
{
uint8_t v_tag_1261_; 
lean_del_object(v___x_1236_);
lean_dec(v_snd_1234_);
lean_dec_ref(v___x_1222_);
lean_dec_ref(v_goal_1221_);
v_tag_1261_ = 1;
struct lean_results_1 _res = {v___y_1249_, v_tag_1261_};
return _res;
}
v___jp_1239_:
{
lean_object* v___x_1242_; 
if (v_isShared_1237_ == 0)
{
lean_ctor_set(v___x_1236_, 1, v_a_1240_);
lean_ctor_set(v___x_1236_, 0, v___x_1238_);
v___x_1242_ = v___x_1236_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1247_; 
v_reuseFailAlloc_1247_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1247_, 0, v___x_1238_);
lean_ctor_set(v_reuseFailAlloc_1247_, 1, v_a_1240_);
v___x_1242_ = v_reuseFailAlloc_1247_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
size_t v___x_1243_; size_t v___x_1244_; 
v___x_1243_ = ((size_t)1ULL);
v___x_1244_ = lean_usize_add(v_i_1225_, v___x_1243_);
v_i_1225_ = v___x_1244_;
v_b_1226_ = v___x_1242_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__1_spec__4___boxed(lean_object* v_goal_1264_, lean_object* v___x_1265_, lean_object* v_as_1266_, lean_object* v_sz_1267_, lean_object* v_i_1268_, lean_object* v_b_1269_, lean_object* v___y_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_){
_start:
{
size_t v_sz_boxed_1275_; size_t v_i_boxed_1276_; lean_object* v_res_1277_; 
v_sz_boxed_1275_ = lean_unbox_usize(v_sz_1267_);
lean_dec(v_sz_1267_);
v_i_boxed_1276_ = lean_unbox_usize(v_i_1268_);
lean_dec(v_i_1268_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__1_spec__4(v_goal_1264_, v___x_1265_, v_as_1266_, v_sz_boxed_1275_, v_i_boxed_1276_, v_b_1269_, v___y_1270_, v___y_1271_, v___y_1272_, v___y_1273_);
v_res_1277_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1277_, 0, _res.v0);
}
lean_dec(v___y_1273_);
lean_dec_ref(v___y_1272_);
lean_dec(v___y_1271_);
lean_dec_ref(v___y_1270_);
lean_dec_ref(v_as_1266_);
return v_res_1277_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__1(lean_object* v_goal_1278_, lean_object* v___x_1279_, lean_object* v_as_1280_, size_t v_sz_1281_, size_t v_i_1282_, lean_object* v_b_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_){
_start:
{
uint8_t v___x_1289_; 
v___x_1289_ = lean_usize_dec_lt(v_i_1282_, v_sz_1281_);
if (v___x_1289_ == 0)
{
uint8_t v_tag_1290_; 
lean_dec_ref(v___x_1279_);
lean_dec_ref(v_goal_1278_);
v_tag_1290_ = 0;
struct lean_results_1 _res = {v_b_1283_, v_tag_1290_};
return _res;
}
else
{
lean_object* v_snd_1291_; lean_object* v___x_1293_; uint8_t v_isShared_1294_; uint8_t v_isSharedCheck_1319_; 
v_snd_1291_ = lean_ctor_get(v_b_1283_, 1);
v_isSharedCheck_1319_ = !lean_is_exclusive(v_b_1283_);
if (v_isSharedCheck_1319_ == 0)
{
lean_object* v_unused_1320_; 
v_unused_1320_ = lean_ctor_get(v_b_1283_, 0);
lean_dec(v_unused_1320_);
v___x_1293_ = v_b_1283_;
v_isShared_1294_ = v_isSharedCheck_1319_;
goto v_resetjp_1292_;
}
else
{
lean_inc(v_snd_1291_);
lean_dec(v_b_1283_);
v___x_1293_ = lean_box(0);
v_isShared_1294_ = v_isSharedCheck_1319_;
goto v_resetjp_1292_;
}
v_resetjp_1292_:
{
lean_object* v___x_1295_; lean_object* v_a_1297_; lean_object* v_a_1305_; lean_object* v___y_1306_; uint8_t v___y_1307_; 
v___x_1295_ = lean_box(0);
v_a_1305_ = lean_array_uget_borrowed(v_as_1280_, v_i_1282_);
lean_inc(v_a_1305_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_1278_, v_a_1305_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_);
v___y_1306_ = _res.v0;
v___y_1307_ = _res.v1;
}
if (v___y_1307_ == 0)
{
uint8_t v___x_1308_; 
v___x_1308_ = l_Lean_Meta_Grind_ENode_isRoot(v___y_1306_);
if (v___x_1308_ == 0)
{
lean_dec(v___y_1306_);
v_a_1297_ = v_snd_1291_;
goto v___jp_1296_;
}
else
{
lean_object* v_type_1309_; lean_object* v___y_1310_; uint8_t v___y_1311_; 
v_type_1309_ = lean_ctor_get(v___x_1279_, 2);
lean_inc(v___y_1306_);
lean_inc_ref(v_type_1309_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType(v_type_1309_, v___y_1306_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_);
v___y_1310_ = _res.v0;
v___y_1311_ = _res.v1;
}
if (v___y_1311_ == 0)
{
uint8_t v___x_1312_; 
v___x_1312_ = lean_unbox(v___y_1310_);
lean_dec(v___y_1310_);
if (v___x_1312_ == 0)
{
lean_dec(v___y_1306_);
v_a_1297_ = v_snd_1291_;
goto v___jp_1296_;
}
else
{
lean_object* v_self_1313_; lean_object* v___x_1314_; 
v_self_1313_ = lean_ctor_get(v___y_1306_, 0);
lean_inc_ref(v_self_1313_);
lean_dec(v___y_1306_);
v___x_1314_ = l_Lean_Meta_Grind_Arith_Linear_getAssignment_x3f(v___x_1279_, v_self_1313_);
if (lean_obj_tag(v___x_1314_) == 1)
{
lean_object* v_val_1315_; lean_object* v___x_1316_; 
v_val_1315_ = lean_ctor_get(v___x_1314_, 0);
lean_inc(v_val_1315_);
lean_dec_ref_known(v___x_1314_, 1);
lean_inc_ref(v_goal_1278_);
v___x_1316_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_1278_, v_self_1313_, v_val_1315_, v_snd_1291_);
v_a_1297_ = v___x_1316_;
goto v___jp_1296_;
}
else
{
lean_dec(v___x_1314_);
lean_dec_ref(v_self_1313_);
v_a_1297_ = v_snd_1291_;
goto v___jp_1296_;
}
}
}
else
{
uint8_t v_tag_1317_; 
lean_dec(v___y_1306_);
lean_del_object(v___x_1293_);
lean_dec(v_snd_1291_);
lean_dec_ref(v___x_1279_);
lean_dec_ref(v_goal_1278_);
v_tag_1317_ = 1;
struct lean_results_1 _res = {v___y_1310_, v_tag_1317_};
return _res;
}
}
}
else
{
uint8_t v_tag_1318_; 
lean_del_object(v___x_1293_);
lean_dec(v_snd_1291_);
lean_dec_ref(v___x_1279_);
lean_dec_ref(v_goal_1278_);
v_tag_1318_ = 1;
struct lean_results_1 _res = {v___y_1306_, v_tag_1318_};
return _res;
}
v___jp_1296_:
{
lean_object* v___x_1299_; 
if (v_isShared_1294_ == 0)
{
lean_ctor_set(v___x_1293_, 1, v_a_1297_);
lean_ctor_set(v___x_1293_, 0, v___x_1295_);
v___x_1299_ = v___x_1293_;
goto v_reusejp_1298_;
}
else
{
lean_object* v_reuseFailAlloc_1304_; 
v_reuseFailAlloc_1304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1304_, 0, v___x_1295_);
lean_ctor_set(v_reuseFailAlloc_1304_, 1, v_a_1297_);
v___x_1299_ = v_reuseFailAlloc_1304_;
goto v_reusejp_1298_;
}
v_reusejp_1298_:
{
size_t v___x_1300_; size_t v___x_1301_; 
v___x_1300_ = ((size_t)1ULL);
v___x_1301_ = lean_usize_add(v_i_1282_, v___x_1300_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__1_spec__4(v_goal_1278_, v___x_1279_, v_as_1280_, v_sz_1281_, v___x_1301_, v___x_1299_, v___y_1284_, v___y_1285_, v___y_1286_, v___y_1287_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__1___boxed(lean_object* v_goal_1321_, lean_object* v___x_1322_, lean_object* v_as_1323_, lean_object* v_sz_1324_, lean_object* v_i_1325_, lean_object* v_b_1326_, lean_object* v___y_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_){
_start:
{
size_t v_sz_boxed_1332_; size_t v_i_boxed_1333_; lean_object* v_res_1334_; 
v_sz_boxed_1332_ = lean_unbox_usize(v_sz_1324_);
lean_dec(v_sz_1324_);
v_i_boxed_1333_ = lean_unbox_usize(v_i_1325_);
lean_dec(v_i_1325_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__1(v_goal_1321_, v___x_1322_, v_as_1323_, v_sz_boxed_1332_, v_i_boxed_1333_, v_b_1326_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_);
v_res_1334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1334_, 0, _res.v0);
}
lean_dec(v___y_1330_);
lean_dec_ref(v___y_1329_);
lean_dec(v___y_1328_);
lean_dec_ref(v___y_1327_);
lean_dec_ref(v_as_1323_);
return v_res_1334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0(lean_object* v_goal_1335_, lean_object* v___x_1336_, lean_object* v_t_1337_, lean_object* v_init_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_){
_start:
{
lean_object* v_root_1344_; lean_object* v_tail_1345_; lean_object* v___y_1346_; uint8_t v___y_1347_; 
v_root_1344_ = lean_ctor_get(v_t_1337_, 0);
v_tail_1345_ = lean_ctor_get(v_t_1337_, 1);
lean_inc_ref(v___x_1336_);
lean_inc_ref(v_goal_1335_);
lean_inc_ref(v_init_1338_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__0(v_init_1338_, v_goal_1335_, v___x_1336_, v_root_1344_, v_init_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_);
v___y_1346_ = _res.v0;
v___y_1347_ = _res.v1;
}
lean_dec_ref(v_init_1338_);
if (v___y_1347_ == 0)
{
if (lean_obj_tag(v___y_1346_) == 0)
{
lean_object* v_a_1348_; uint8_t v_tag_1349_; 
lean_dec_ref(v___x_1336_);
lean_dec_ref(v_goal_1335_);
v_a_1348_ = lean_ctor_get(v___y_1346_, 0);
lean_inc(v_a_1348_);
lean_dec_ref_known(v___y_1346_, 1);
v_tag_1349_ = 0;
struct lean_results_1 _res = {v_a_1348_, v_tag_1349_};
return _res;
}
else
{
lean_object* v_a_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; size_t v_sz_1353_; size_t v___x_1354_; lean_object* v___y_1355_; uint8_t v___y_1356_; 
v_a_1350_ = lean_ctor_get(v___y_1346_, 0);
lean_inc(v_a_1350_);
lean_dec_ref_known(v___y_1346_, 1);
v___x_1351_ = lean_box(0);
v___x_1352_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1352_, 0, v___x_1351_);
lean_ctor_set(v___x_1352_, 1, v_a_1350_);
v_sz_1353_ = lean_array_size(v_tail_1345_);
v___x_1354_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0_spec__1(v_goal_1335_, v___x_1336_, v_tail_1345_, v_sz_1353_, v___x_1354_, v___x_1352_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_);
v___y_1355_ = _res.v0;
v___y_1356_ = _res.v1;
}
if (v___y_1356_ == 0)
{
lean_object* v_fst_1357_; 
v_fst_1357_ = lean_ctor_get(v___y_1355_, 0);
if (!lean_is_scalar(v_fst_1357_))
{
lean_object* v_val_1360_; uint8_t v_tag_1361_; 
lean_inc_ref(v_fst_1357_);
lean_dec(v___y_1355_);
v_val_1360_ = lean_ctor_get(v_fst_1357_, 0);
lean_inc(v_val_1360_);
lean_dec_ref_known(v_fst_1357_, 1);
v_tag_1361_ = 0;
struct lean_results_1 _res = {v_val_1360_, v_tag_1361_};
return _res;
}
else
{
lean_object* v_snd_1358_; uint8_t v_tag_1359_; 
v_snd_1358_ = lean_ctor_get(v___y_1355_, 1);
lean_inc(v_snd_1358_);
lean_dec(v___y_1355_);
v_tag_1359_ = 0;
struct lean_results_1 _res = {v_snd_1358_, v_tag_1359_};
return _res;
}
}
else
{
uint8_t v_tag_1362_; 
v_tag_1362_ = 1;
struct lean_results_1 _res = {v___y_1355_, v_tag_1362_};
return _res;
}
}
}
else
{
uint8_t v_tag_1363_; 
lean_dec_ref(v___x_1336_);
lean_dec_ref(v_goal_1335_);
v_tag_1363_ = 1;
struct lean_results_1 _res = {v___y_1346_, v_tag_1363_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0___boxed(lean_object* v_goal_1364_, lean_object* v___x_1365_, lean_object* v_t_1366_, lean_object* v_init_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_){
_start:
{
lean_object* v_res_1373_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0(v_goal_1364_, v___x_1365_, v_t_1366_, v_init_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_);
v_res_1373_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1373_, 0, _res.v0);
}
lean_dec(v___y_1371_);
lean_dec_ref(v___y_1370_);
lean_dec(v___y_1369_);
lean_dec_ref(v___y_1368_);
lean_dec_ref(v_t_1366_);
return v_res_1373_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__4_spec__10(lean_object* v_goal_1374_, lean_object* v_as_1375_, size_t v_sz_1376_, size_t v_i_1377_, lean_object* v_b_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_){
_start:
{
uint8_t v___x_1384_; 
v___x_1384_ = lean_usize_dec_lt(v_i_1377_, v_sz_1376_);
if (v___x_1384_ == 0)
{
uint8_t v_tag_1385_; 
lean_dec_ref(v_goal_1374_);
v_tag_1385_ = 0;
struct lean_results_1 _res = {v_b_1378_, v_tag_1385_};
return _res;
}
else
{
lean_object* v_snd_1386_; lean_object* v___x_1388_; uint8_t v_isShared_1389_; uint8_t v_isSharedCheck_1411_; 
v_snd_1386_ = lean_ctor_get(v_b_1378_, 1);
v_isSharedCheck_1411_ = !lean_is_exclusive(v_b_1378_);
if (v_isSharedCheck_1411_ == 0)
{
lean_object* v_unused_1412_; 
v_unused_1412_ = lean_ctor_get(v_b_1378_, 0);
lean_dec(v_unused_1412_);
v___x_1388_ = v_b_1378_;
v_isShared_1389_ = v_isSharedCheck_1411_;
goto v_resetjp_1387_;
}
else
{
lean_inc(v_snd_1386_);
lean_dec(v_b_1378_);
v___x_1388_ = lean_box(0);
v_isShared_1389_ = v_isSharedCheck_1411_;
goto v_resetjp_1387_;
}
v_resetjp_1387_:
{
lean_object* v___x_1390_; lean_object* v_a_1392_; lean_object* v_a_1400_; lean_object* v___y_1401_; uint8_t v___y_1402_; 
v___x_1390_ = lean_box(0);
v_a_1400_ = lean_array_uget_borrowed(v_as_1375_, v_i_1377_);
lean_inc(v_a_1400_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_1374_, v_a_1400_, v___y_1379_, v___y_1380_, v___y_1381_, v___y_1382_);
v___y_1401_ = _res.v0;
v___y_1402_ = _res.v1;
}
if (v___y_1402_ == 0)
{
lean_object* v_self_1403_; lean_object* v___x_1404_; 
v_self_1403_ = lean_ctor_get(v___y_1401_, 0);
lean_inc_ref(v_self_1403_);
lean_dec(v___y_1401_);
v___x_1404_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f(v_self_1403_);
if (lean_obj_tag(v___x_1404_) == 1)
{
lean_object* v_val_1405_; lean_object* v___x_1406_; 
v_val_1405_ = lean_ctor_get(v___x_1404_, 0);
lean_inc(v_val_1405_);
lean_dec_ref_known(v___x_1404_, 1);
v___x_1406_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___redArg(v_snd_1386_, v_val_1405_);
if (!lean_is_scalar(v___x_1406_))
{
lean_dec_ref_known(v___x_1406_, 1);
lean_dec(v_val_1405_);
lean_dec_ref(v_self_1403_);
v_a_1392_ = v_snd_1386_;
goto v___jp_1391_;
}
else
{
lean_object* v___x_1407_; 
v___x_1407_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___redArg(v_snd_1386_, v_self_1403_);
lean_dec_ref(v_self_1403_);
if (lean_obj_tag(v___x_1407_) == 1)
{
lean_object* v_val_1408_; lean_object* v___x_1409_; 
v_val_1408_ = lean_ctor_get(v___x_1407_, 0);
lean_inc(v_val_1408_);
lean_dec_ref_known(v___x_1407_, 1);
lean_inc_ref(v_goal_1374_);
v___x_1409_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_1374_, v_val_1405_, v_val_1408_, v_snd_1386_);
v_a_1392_ = v___x_1409_;
goto v___jp_1391_;
}
else
{
lean_dec(v___x_1407_);
lean_dec(v_val_1405_);
v_a_1392_ = v_snd_1386_;
goto v___jp_1391_;
}
}
}
else
{
lean_dec(v___x_1404_);
lean_dec_ref(v_self_1403_);
v_a_1392_ = v_snd_1386_;
goto v___jp_1391_;
}
}
else
{
uint8_t v_tag_1410_; 
lean_del_object(v___x_1388_);
lean_dec(v_snd_1386_);
lean_dec_ref(v_goal_1374_);
v_tag_1410_ = 1;
struct lean_results_1 _res = {v___y_1401_, v_tag_1410_};
return _res;
}
v___jp_1391_:
{
lean_object* v___x_1394_; 
if (v_isShared_1389_ == 0)
{
lean_ctor_set(v___x_1388_, 1, v_a_1392_);
lean_ctor_set(v___x_1388_, 0, v___x_1390_);
v___x_1394_ = v___x_1388_;
goto v_reusejp_1393_;
}
else
{
lean_object* v_reuseFailAlloc_1399_; 
v_reuseFailAlloc_1399_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1399_, 0, v___x_1390_);
lean_ctor_set(v_reuseFailAlloc_1399_, 1, v_a_1392_);
v___x_1394_ = v_reuseFailAlloc_1399_;
goto v_reusejp_1393_;
}
v_reusejp_1393_:
{
size_t v___x_1395_; size_t v___x_1396_; 
v___x_1395_ = ((size_t)1ULL);
v___x_1396_ = lean_usize_add(v_i_1377_, v___x_1395_);
v_i_1377_ = v___x_1396_;
v_b_1378_ = v___x_1394_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__4_spec__10___boxed(lean_object* v_goal_1413_, lean_object* v_as_1414_, lean_object* v_sz_1415_, lean_object* v_i_1416_, lean_object* v_b_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_){
_start:
{
size_t v_sz_boxed_1423_; size_t v_i_boxed_1424_; lean_object* v_res_1425_; 
v_sz_boxed_1423_ = lean_unbox_usize(v_sz_1415_);
lean_dec(v_sz_1415_);
v_i_boxed_1424_ = lean_unbox_usize(v_i_1416_);
lean_dec(v_i_1416_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__4_spec__10(v_goal_1413_, v_as_1414_, v_sz_boxed_1423_, v_i_boxed_1424_, v_b_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_);
v_res_1425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1425_, 0, _res.v0);
}
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
lean_dec(v___y_1419_);
lean_dec_ref(v___y_1418_);
lean_dec_ref(v_as_1414_);
return v_res_1425_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__4(lean_object* v_goal_1426_, lean_object* v_as_1427_, size_t v_sz_1428_, size_t v_i_1429_, lean_object* v_b_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_){
_start:
{
uint8_t v___x_1436_; 
v___x_1436_ = lean_usize_dec_lt(v_i_1429_, v_sz_1428_);
if (v___x_1436_ == 0)
{
uint8_t v_tag_1437_; 
lean_dec_ref(v_goal_1426_);
v_tag_1437_ = 0;
struct lean_results_1 _res = {v_b_1430_, v_tag_1437_};
return _res;
}
else
{
lean_object* v_snd_1438_; lean_object* v___x_1440_; uint8_t v_isShared_1441_; uint8_t v_isSharedCheck_1463_; 
v_snd_1438_ = lean_ctor_get(v_b_1430_, 1);
v_isSharedCheck_1463_ = !lean_is_exclusive(v_b_1430_);
if (v_isSharedCheck_1463_ == 0)
{
lean_object* v_unused_1464_; 
v_unused_1464_ = lean_ctor_get(v_b_1430_, 0);
lean_dec(v_unused_1464_);
v___x_1440_ = v_b_1430_;
v_isShared_1441_ = v_isSharedCheck_1463_;
goto v_resetjp_1439_;
}
else
{
lean_inc(v_snd_1438_);
lean_dec(v_b_1430_);
v___x_1440_ = lean_box(0);
v_isShared_1441_ = v_isSharedCheck_1463_;
goto v_resetjp_1439_;
}
v_resetjp_1439_:
{
lean_object* v___x_1442_; lean_object* v_a_1444_; lean_object* v_a_1452_; lean_object* v___y_1453_; uint8_t v___y_1454_; 
v___x_1442_ = lean_box(0);
v_a_1452_ = lean_array_uget_borrowed(v_as_1427_, v_i_1429_);
lean_inc(v_a_1452_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_1426_, v_a_1452_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_);
v___y_1453_ = _res.v0;
v___y_1454_ = _res.v1;
}
if (v___y_1454_ == 0)
{
lean_object* v_self_1455_; lean_object* v___x_1456_; 
v_self_1455_ = lean_ctor_get(v___y_1453_, 0);
lean_inc_ref(v_self_1455_);
lean_dec(v___y_1453_);
v___x_1456_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f(v_self_1455_);
if (lean_obj_tag(v___x_1456_) == 1)
{
lean_object* v_val_1457_; lean_object* v___x_1458_; 
v_val_1457_ = lean_ctor_get(v___x_1456_, 0);
lean_inc(v_val_1457_);
lean_dec_ref_known(v___x_1456_, 1);
v___x_1458_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___redArg(v_snd_1438_, v_val_1457_);
if (!lean_is_scalar(v___x_1458_))
{
lean_dec_ref_known(v___x_1458_, 1);
lean_dec(v_val_1457_);
lean_dec_ref(v_self_1455_);
v_a_1444_ = v_snd_1438_;
goto v___jp_1443_;
}
else
{
lean_object* v___x_1459_; 
v___x_1459_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___redArg(v_snd_1438_, v_self_1455_);
lean_dec_ref(v_self_1455_);
if (lean_obj_tag(v___x_1459_) == 1)
{
lean_object* v_val_1460_; lean_object* v___x_1461_; 
v_val_1460_ = lean_ctor_get(v___x_1459_, 0);
lean_inc(v_val_1460_);
lean_dec_ref_known(v___x_1459_, 1);
lean_inc_ref(v_goal_1426_);
v___x_1461_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_1426_, v_val_1457_, v_val_1460_, v_snd_1438_);
v_a_1444_ = v___x_1461_;
goto v___jp_1443_;
}
else
{
lean_dec(v___x_1459_);
lean_dec(v_val_1457_);
v_a_1444_ = v_snd_1438_;
goto v___jp_1443_;
}
}
}
else
{
lean_dec(v___x_1456_);
lean_dec_ref(v_self_1455_);
v_a_1444_ = v_snd_1438_;
goto v___jp_1443_;
}
}
else
{
uint8_t v_tag_1462_; 
lean_del_object(v___x_1440_);
lean_dec(v_snd_1438_);
lean_dec_ref(v_goal_1426_);
v_tag_1462_ = 1;
struct lean_results_1 _res = {v___y_1453_, v_tag_1462_};
return _res;
}
v___jp_1443_:
{
lean_object* v___x_1446_; 
if (v_isShared_1441_ == 0)
{
lean_ctor_set(v___x_1440_, 1, v_a_1444_);
lean_ctor_set(v___x_1440_, 0, v___x_1442_);
v___x_1446_ = v___x_1440_;
goto v_reusejp_1445_;
}
else
{
lean_object* v_reuseFailAlloc_1451_; 
v_reuseFailAlloc_1451_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1451_, 0, v___x_1442_);
lean_ctor_set(v_reuseFailAlloc_1451_, 1, v_a_1444_);
v___x_1446_ = v_reuseFailAlloc_1451_;
goto v_reusejp_1445_;
}
v_reusejp_1445_:
{
size_t v___x_1447_; size_t v___x_1448_; 
v___x_1447_ = ((size_t)1ULL);
v___x_1448_ = lean_usize_add(v_i_1429_, v___x_1447_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__4_spec__10(v_goal_1426_, v_as_1427_, v_sz_1428_, v___x_1448_, v___x_1446_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__4___boxed(lean_object* v_goal_1465_, lean_object* v_as_1466_, lean_object* v_sz_1467_, lean_object* v_i_1468_, lean_object* v_b_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_){
_start:
{
size_t v_sz_boxed_1475_; size_t v_i_boxed_1476_; lean_object* v_res_1477_; 
v_sz_boxed_1475_ = lean_unbox_usize(v_sz_1467_);
lean_dec(v_sz_1467_);
v_i_boxed_1476_ = lean_unbox_usize(v_i_1468_);
lean_dec(v_i_1468_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__4(v_goal_1465_, v_as_1466_, v_sz_boxed_1475_, v_i_boxed_1476_, v_b_1469_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_);
v_res_1477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1477_, 0, _res.v0);
}
lean_dec(v___y_1473_);
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1471_);
lean_dec_ref(v___y_1470_);
lean_dec_ref(v_as_1466_);
return v_res_1477_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__8_spec__10(lean_object* v_goal_1478_, lean_object* v_as_1479_, size_t v_sz_1480_, size_t v_i_1481_, lean_object* v_b_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_){
_start:
{
uint8_t v___x_1488_; 
v___x_1488_ = lean_usize_dec_lt(v_i_1481_, v_sz_1480_);
if (v___x_1488_ == 0)
{
uint8_t v_tag_1489_; 
lean_dec_ref(v_goal_1478_);
v_tag_1489_ = 0;
struct lean_results_1 _res = {v_b_1482_, v_tag_1489_};
return _res;
}
else
{
lean_object* v_snd_1490_; lean_object* v___x_1492_; uint8_t v_isShared_1493_; uint8_t v_isSharedCheck_1515_; 
v_snd_1490_ = lean_ctor_get(v_b_1482_, 1);
v_isSharedCheck_1515_ = !lean_is_exclusive(v_b_1482_);
if (v_isSharedCheck_1515_ == 0)
{
lean_object* v_unused_1516_; 
v_unused_1516_ = lean_ctor_get(v_b_1482_, 0);
lean_dec(v_unused_1516_);
v___x_1492_ = v_b_1482_;
v_isShared_1493_ = v_isSharedCheck_1515_;
goto v_resetjp_1491_;
}
else
{
lean_inc(v_snd_1490_);
lean_dec(v_b_1482_);
v___x_1492_ = lean_box(0);
v_isShared_1493_ = v_isSharedCheck_1515_;
goto v_resetjp_1491_;
}
v_resetjp_1491_:
{
lean_object* v___x_1494_; lean_object* v_a_1496_; lean_object* v_a_1504_; lean_object* v___y_1505_; uint8_t v___y_1506_; 
v___x_1494_ = lean_box(0);
v_a_1504_ = lean_array_uget_borrowed(v_as_1479_, v_i_1481_);
lean_inc(v_a_1504_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_1478_, v_a_1504_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_);
v___y_1505_ = _res.v0;
v___y_1506_ = _res.v1;
}
if (v___y_1506_ == 0)
{
lean_object* v_self_1507_; lean_object* v___x_1508_; 
v_self_1507_ = lean_ctor_get(v___y_1505_, 0);
lean_inc_ref(v_self_1507_);
lean_dec(v___y_1505_);
v___x_1508_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f(v_self_1507_);
if (lean_obj_tag(v___x_1508_) == 1)
{
lean_object* v_val_1509_; lean_object* v___x_1510_; 
v_val_1509_ = lean_ctor_get(v___x_1508_, 0);
lean_inc(v_val_1509_);
lean_dec_ref_known(v___x_1508_, 1);
v___x_1510_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___redArg(v_snd_1490_, v_val_1509_);
if (!lean_is_scalar(v___x_1510_))
{
lean_dec_ref_known(v___x_1510_, 1);
lean_dec(v_val_1509_);
lean_dec_ref(v_self_1507_);
v_a_1496_ = v_snd_1490_;
goto v___jp_1495_;
}
else
{
lean_object* v___x_1511_; 
v___x_1511_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___redArg(v_snd_1490_, v_self_1507_);
lean_dec_ref(v_self_1507_);
if (lean_obj_tag(v___x_1511_) == 1)
{
lean_object* v_val_1512_; lean_object* v___x_1513_; 
v_val_1512_ = lean_ctor_get(v___x_1511_, 0);
lean_inc(v_val_1512_);
lean_dec_ref_known(v___x_1511_, 1);
lean_inc_ref(v_goal_1478_);
v___x_1513_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_1478_, v_val_1509_, v_val_1512_, v_snd_1490_);
v_a_1496_ = v___x_1513_;
goto v___jp_1495_;
}
else
{
lean_dec(v___x_1511_);
lean_dec(v_val_1509_);
v_a_1496_ = v_snd_1490_;
goto v___jp_1495_;
}
}
}
else
{
lean_dec(v___x_1508_);
lean_dec_ref(v_self_1507_);
v_a_1496_ = v_snd_1490_;
goto v___jp_1495_;
}
}
else
{
uint8_t v_tag_1514_; 
lean_del_object(v___x_1492_);
lean_dec(v_snd_1490_);
lean_dec_ref(v_goal_1478_);
v_tag_1514_ = 1;
struct lean_results_1 _res = {v___y_1505_, v_tag_1514_};
return _res;
}
v___jp_1495_:
{
lean_object* v___x_1498_; 
if (v_isShared_1493_ == 0)
{
lean_ctor_set(v___x_1492_, 1, v_a_1496_);
lean_ctor_set(v___x_1492_, 0, v___x_1494_);
v___x_1498_ = v___x_1492_;
goto v_reusejp_1497_;
}
else
{
lean_object* v_reuseFailAlloc_1503_; 
v_reuseFailAlloc_1503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1503_, 0, v___x_1494_);
lean_ctor_set(v_reuseFailAlloc_1503_, 1, v_a_1496_);
v___x_1498_ = v_reuseFailAlloc_1503_;
goto v_reusejp_1497_;
}
v_reusejp_1497_:
{
size_t v___x_1499_; size_t v___x_1500_; 
v___x_1499_ = ((size_t)1ULL);
v___x_1500_ = lean_usize_add(v_i_1481_, v___x_1499_);
v_i_1481_ = v___x_1500_;
v_b_1482_ = v___x_1498_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__8_spec__10___boxed(lean_object* v_goal_1517_, lean_object* v_as_1518_, lean_object* v_sz_1519_, lean_object* v_i_1520_, lean_object* v_b_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_){
_start:
{
size_t v_sz_boxed_1527_; size_t v_i_boxed_1528_; lean_object* v_res_1529_; 
v_sz_boxed_1527_ = lean_unbox_usize(v_sz_1519_);
lean_dec(v_sz_1519_);
v_i_boxed_1528_ = lean_unbox_usize(v_i_1520_);
lean_dec(v_i_1520_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__8_spec__10(v_goal_1517_, v_as_1518_, v_sz_boxed_1527_, v_i_boxed_1528_, v_b_1521_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_);
v_res_1529_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1529_, 0, _res.v0);
}
lean_dec(v___y_1525_);
lean_dec_ref(v___y_1524_);
lean_dec(v___y_1523_);
lean_dec_ref(v___y_1522_);
lean_dec_ref(v_as_1518_);
return v_res_1529_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__8(lean_object* v_goal_1530_, lean_object* v_as_1531_, size_t v_sz_1532_, size_t v_i_1533_, lean_object* v_b_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_){
_start:
{
uint8_t v___x_1540_; 
v___x_1540_ = lean_usize_dec_lt(v_i_1533_, v_sz_1532_);
if (v___x_1540_ == 0)
{
uint8_t v_tag_1541_; 
lean_dec_ref(v_goal_1530_);
v_tag_1541_ = 0;
struct lean_results_1 _res = {v_b_1534_, v_tag_1541_};
return _res;
}
else
{
lean_object* v_snd_1542_; lean_object* v___x_1544_; uint8_t v_isShared_1545_; uint8_t v_isSharedCheck_1567_; 
v_snd_1542_ = lean_ctor_get(v_b_1534_, 1);
v_isSharedCheck_1567_ = !lean_is_exclusive(v_b_1534_);
if (v_isSharedCheck_1567_ == 0)
{
lean_object* v_unused_1568_; 
v_unused_1568_ = lean_ctor_get(v_b_1534_, 0);
lean_dec(v_unused_1568_);
v___x_1544_ = v_b_1534_;
v_isShared_1545_ = v_isSharedCheck_1567_;
goto v_resetjp_1543_;
}
else
{
lean_inc(v_snd_1542_);
lean_dec(v_b_1534_);
v___x_1544_ = lean_box(0);
v_isShared_1545_ = v_isSharedCheck_1567_;
goto v_resetjp_1543_;
}
v_resetjp_1543_:
{
lean_object* v___x_1546_; lean_object* v_a_1548_; lean_object* v_a_1556_; lean_object* v___y_1557_; uint8_t v___y_1558_; 
v___x_1546_ = lean_box(0);
v_a_1556_ = lean_array_uget_borrowed(v_as_1531_, v_i_1533_);
lean_inc(v_a_1556_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v_goal_1530_, v_a_1556_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_);
v___y_1557_ = _res.v0;
v___y_1558_ = _res.v1;
}
if (v___y_1558_ == 0)
{
lean_object* v_self_1559_; lean_object* v___x_1560_; 
v_self_1559_ = lean_ctor_get(v___y_1557_, 0);
lean_inc_ref(v_self_1559_);
lean_dec(v___y_1557_);
v___x_1560_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_toQ_x3f(v_self_1559_);
if (lean_obj_tag(v___x_1560_) == 1)
{
lean_object* v_val_1561_; lean_object* v___x_1562_; 
v_val_1561_ = lean_ctor_get(v___x_1560_, 0);
lean_inc(v_val_1561_);
lean_dec_ref_known(v___x_1560_, 1);
v___x_1562_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___redArg(v_snd_1542_, v_val_1561_);
if (!lean_is_scalar(v___x_1562_))
{
lean_dec_ref_known(v___x_1562_, 1);
lean_dec(v_val_1561_);
lean_dec_ref(v_self_1559_);
v_a_1548_ = v_snd_1542_;
goto v___jp_1547_;
}
else
{
lean_object* v___x_1563_; 
v___x_1563_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_evalTermAt_x3f_spec__0___redArg(v_snd_1542_, v_self_1559_);
lean_dec_ref(v_self_1559_);
if (lean_obj_tag(v___x_1563_) == 1)
{
lean_object* v_val_1564_; lean_object* v___x_1565_; 
v_val_1564_ = lean_ctor_get(v___x_1563_, 0);
lean_inc(v_val_1564_);
lean_dec_ref_known(v___x_1563_, 1);
lean_inc_ref(v_goal_1530_);
v___x_1565_ = l_Lean_Meta_Grind_Arith_assignEqc(v_goal_1530_, v_val_1561_, v_val_1564_, v_snd_1542_);
v_a_1548_ = v___x_1565_;
goto v___jp_1547_;
}
else
{
lean_dec(v___x_1563_);
lean_dec(v_val_1561_);
v_a_1548_ = v_snd_1542_;
goto v___jp_1547_;
}
}
}
else
{
lean_dec(v___x_1560_);
lean_dec_ref(v_self_1559_);
v_a_1548_ = v_snd_1542_;
goto v___jp_1547_;
}
}
else
{
uint8_t v_tag_1566_; 
lean_del_object(v___x_1544_);
lean_dec(v_snd_1542_);
lean_dec_ref(v_goal_1530_);
v_tag_1566_ = 1;
struct lean_results_1 _res = {v___y_1557_, v_tag_1566_};
return _res;
}
v___jp_1547_:
{
lean_object* v___x_1550_; 
if (v_isShared_1545_ == 0)
{
lean_ctor_set(v___x_1544_, 1, v_a_1548_);
lean_ctor_set(v___x_1544_, 0, v___x_1546_);
v___x_1550_ = v___x_1544_;
goto v_reusejp_1549_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v___x_1546_);
lean_ctor_set(v_reuseFailAlloc_1555_, 1, v_a_1548_);
v___x_1550_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1549_;
}
v_reusejp_1549_:
{
size_t v___x_1551_; size_t v___x_1552_; 
v___x_1551_ = ((size_t)1ULL);
v___x_1552_ = lean_usize_add(v_i_1533_, v___x_1551_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__8_spec__10(v_goal_1530_, v_as_1531_, v_sz_1532_, v___x_1552_, v___x_1550_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__8___boxed(lean_object* v_goal_1569_, lean_object* v_as_1570_, lean_object* v_sz_1571_, lean_object* v_i_1572_, lean_object* v_b_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_){
_start:
{
size_t v_sz_boxed_1579_; size_t v_i_boxed_1580_; lean_object* v_res_1581_; 
v_sz_boxed_1579_ = lean_unbox_usize(v_sz_1571_);
lean_dec(v_sz_1571_);
v_i_boxed_1580_ = lean_unbox_usize(v_i_1572_);
lean_dec(v_i_1572_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__8(v_goal_1569_, v_as_1570_, v_sz_boxed_1579_, v_i_boxed_1580_, v_b_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_);
v_res_1581_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1581_, 0, _res.v0);
}
lean_dec(v___y_1577_);
lean_dec_ref(v___y_1576_);
lean_dec(v___y_1575_);
lean_dec_ref(v___y_1574_);
lean_dec_ref(v_as_1570_);
return v_res_1581_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3(lean_object* v_init_1582_, lean_object* v_goal_1583_, lean_object* v_n_1584_, lean_object* v_b_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_){
_start:
{
if (lean_ptr_tag(v_n_1584_) == 0)
{
lean_object* v_cs_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; size_t v_sz_1594_; size_t v___x_1595_; lean_object* v___y_1596_; uint8_t v___y_1597_; 
v_cs_1591_ = lean_ctor_get(v_n_1584_, 0);
v___x_1592_ = lean_box(0);
v___x_1593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1593_, 0, v___x_1592_);
lean_ctor_set(v___x_1593_, 1, v_b_1585_);
v_sz_1594_ = lean_array_size(v_cs_1591_);
v___x_1595_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__7(v_init_1582_, v_goal_1583_, v_cs_1591_, v_sz_1594_, v___x_1595_, v___x_1593_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_);
v___y_1596_ = _res.v0;
v___y_1597_ = _res.v1;
}
if (v___y_1597_ == 0)
{
lean_object* v_fst_1598_; 
v_fst_1598_ = lean_ctor_get(v___y_1596_, 0);
if (!lean_is_scalar(v_fst_1598_))
{
lean_object* v_val_1602_; uint8_t v_tag_1603_; 
lean_inc_ref(v_fst_1598_);
lean_dec(v___y_1596_);
v_val_1602_ = lean_ctor_get(v_fst_1598_, 0);
lean_inc(v_val_1602_);
lean_dec_ref_known(v_fst_1598_, 1);
v_tag_1603_ = 0;
struct lean_results_1 _res = {v_val_1602_, v_tag_1603_};
return _res;
}
else
{
lean_object* v_snd_1599_; lean_object* v___x_1600_; uint8_t v_tag_1601_; 
v_snd_1599_ = lean_ctor_get(v___y_1596_, 1);
lean_inc(v_snd_1599_);
lean_dec(v___y_1596_);
v___x_1600_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1600_, 0, v_snd_1599_);
v_tag_1601_ = 0;
struct lean_results_1 _res = {v___x_1600_, v_tag_1601_};
return _res;
}
}
else
{
uint8_t v_tag_1604_; 
v_tag_1604_ = 1;
struct lean_results_1 _res = {v___y_1596_, v_tag_1604_};
return _res;
}
}
else
{
lean_object* v_vs_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; size_t v_sz_1608_; size_t v___x_1609_; lean_object* v___y_1610_; uint8_t v___y_1611_; 
v_vs_1605_ = lean_ctor_get(v_n_1584_, 0);
v___x_1606_ = lean_box(0);
v___x_1607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1607_, 0, v___x_1606_);
lean_ctor_set(v___x_1607_, 1, v_b_1585_);
v_sz_1608_ = lean_array_size(v_vs_1605_);
v___x_1609_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__8(v_goal_1583_, v_vs_1605_, v_sz_1608_, v___x_1609_, v___x_1607_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_);
v___y_1610_ = _res.v0;
v___y_1611_ = _res.v1;
}
if (v___y_1611_ == 0)
{
lean_object* v_fst_1612_; 
v_fst_1612_ = lean_ctor_get(v___y_1610_, 0);
if (!lean_is_scalar(v_fst_1612_))
{
lean_object* v_val_1616_; uint8_t v_tag_1617_; 
lean_inc_ref(v_fst_1612_);
lean_dec(v___y_1610_);
v_val_1616_ = lean_ctor_get(v_fst_1612_, 0);
lean_inc(v_val_1616_);
lean_dec_ref_known(v_fst_1612_, 1);
v_tag_1617_ = 0;
struct lean_results_1 _res = {v_val_1616_, v_tag_1617_};
return _res;
}
else
{
lean_object* v_snd_1613_; lean_object* v___x_1614_; uint8_t v_tag_1615_; 
v_snd_1613_ = lean_ctor_get(v___y_1610_, 1);
lean_inc(v_snd_1613_);
lean_dec(v___y_1610_);
v___x_1614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1614_, 0, v_snd_1613_);
v_tag_1615_ = 0;
struct lean_results_1 _res = {v___x_1614_, v_tag_1615_};
return _res;
}
}
else
{
uint8_t v_tag_1618_; 
v_tag_1618_ = 1;
struct lean_results_1 _res = {v___y_1610_, v_tag_1618_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__7(lean_object* v_init_1619_, lean_object* v_goal_1620_, lean_object* v_as_1621_, size_t v_sz_1622_, size_t v_i_1623_, lean_object* v_b_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_){
_start:
{
uint8_t v___x_1630_; 
v___x_1630_ = lean_usize_dec_lt(v_i_1623_, v_sz_1622_);
if (v___x_1630_ == 0)
{
uint8_t v_tag_1631_; 
lean_dec_ref(v_goal_1620_);
v_tag_1631_ = 0;
struct lean_results_1 _res = {v_b_1624_, v_tag_1631_};
return _res;
}
else
{
lean_object* v_snd_1632_; lean_object* v___x_1634_; uint8_t v_isShared_1635_; uint8_t v_isSharedCheck_1654_; 
v_snd_1632_ = lean_ctor_get(v_b_1624_, 1);
v_isSharedCheck_1654_ = !lean_is_exclusive(v_b_1624_);
if (v_isSharedCheck_1654_ == 0)
{
lean_object* v_unused_1655_; 
v_unused_1655_ = lean_ctor_get(v_b_1624_, 0);
lean_dec(v_unused_1655_);
v___x_1634_ = v_b_1624_;
v_isShared_1635_ = v_isSharedCheck_1654_;
goto v_resetjp_1633_;
}
else
{
lean_inc(v_snd_1632_);
lean_dec(v_b_1624_);
v___x_1634_ = lean_box(0);
v_isShared_1635_ = v_isSharedCheck_1654_;
goto v_resetjp_1633_;
}
v_resetjp_1633_:
{
lean_object* v___x_1636_; lean_object* v_a_1637_; lean_object* v___y_1638_; uint8_t v___y_1639_; 
v___x_1636_ = lean_box(0);
v_a_1637_ = lean_array_uget_borrowed(v_as_1621_, v_i_1623_);
lean_inc(v_snd_1632_);
lean_inc_ref(v_goal_1620_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3(v_init_1619_, v_goal_1620_, v_a_1637_, v_snd_1632_, v___y_1625_, v___y_1626_, v___y_1627_, v___y_1628_);
v___y_1638_ = _res.v0;
v___y_1639_ = _res.v1;
}
if (v___y_1639_ == 0)
{
if (lean_obj_tag(v___y_1638_) == 0)
{
lean_object* v___x_1640_; lean_object* v___x_1642_; 
lean_dec_ref(v_goal_1620_);
v___x_1640_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1640_, 0, v___y_1638_);
if (v_isShared_1635_ == 0)
{
lean_ctor_set(v___x_1634_, 0, v___x_1640_);
v___x_1642_ = v___x_1634_;
goto v_reusejp_1641_;
}
else
{
lean_object* v_reuseFailAlloc_1644_; 
v_reuseFailAlloc_1644_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1644_, 0, v___x_1640_);
lean_ctor_set(v_reuseFailAlloc_1644_, 1, v_snd_1632_);
v___x_1642_ = v_reuseFailAlloc_1644_;
goto v_reusejp_1641_;
}
v_reusejp_1641_:
{
uint8_t v_tag_1643_; 
v_tag_1643_ = 0;
struct lean_results_1 _res = {v___x_1642_, v_tag_1643_};
return _res;
}
}
else
{
lean_object* v_a_1645_; lean_object* v___x_1647_; 
lean_dec(v_snd_1632_);
v_a_1645_ = lean_ctor_get(v___y_1638_, 0);
lean_inc(v_a_1645_);
lean_dec_ref_known(v___y_1638_, 1);
if (v_isShared_1635_ == 0)
{
lean_ctor_set(v___x_1634_, 1, v_a_1645_);
lean_ctor_set(v___x_1634_, 0, v___x_1636_);
v___x_1647_ = v___x_1634_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1652_; 
v_reuseFailAlloc_1652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1652_, 0, v___x_1636_);
lean_ctor_set(v_reuseFailAlloc_1652_, 1, v_a_1645_);
v___x_1647_ = v_reuseFailAlloc_1652_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
size_t v___x_1648_; size_t v___x_1649_; 
v___x_1648_ = ((size_t)1ULL);
v___x_1649_ = lean_usize_add(v_i_1623_, v___x_1648_);
v_i_1623_ = v___x_1649_;
v_b_1624_ = v___x_1647_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1653_; 
lean_del_object(v___x_1634_);
lean_dec(v_snd_1632_);
lean_dec_ref(v_goal_1620_);
v_tag_1653_ = 1;
struct lean_results_1 _res = {v___y_1638_, v_tag_1653_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__7___boxed(lean_object* v_init_1656_, lean_object* v_goal_1657_, lean_object* v_as_1658_, lean_object* v_sz_1659_, lean_object* v_i_1660_, lean_object* v_b_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_){
_start:
{
size_t v_sz_boxed_1667_; size_t v_i_boxed_1668_; lean_object* v_res_1669_; 
v_sz_boxed_1667_ = lean_unbox_usize(v_sz_1659_);
lean_dec(v_sz_1659_);
v_i_boxed_1668_ = lean_unbox_usize(v_i_1660_);
lean_dec(v_i_1660_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3_spec__7(v_init_1656_, v_goal_1657_, v_as_1658_, v_sz_boxed_1667_, v_i_boxed_1668_, v_b_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_);
v_res_1669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1669_, 0, _res.v0);
}
lean_dec(v___y_1665_);
lean_dec_ref(v___y_1664_);
lean_dec(v___y_1663_);
lean_dec_ref(v___y_1662_);
lean_dec_ref(v_as_1658_);
lean_dec_ref(v_init_1656_);
return v_res_1669_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3___boxed(lean_object* v_init_1670_, lean_object* v_goal_1671_, lean_object* v_n_1672_, lean_object* v_b_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_){
_start:
{
lean_object* v_res_1679_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3(v_init_1670_, v_goal_1671_, v_n_1672_, v_b_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_);
v_res_1679_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1679_, 0, _res.v0);
}
lean_dec(v___y_1677_);
lean_dec_ref(v___y_1676_);
lean_dec(v___y_1675_);
lean_dec_ref(v___y_1674_);
lean_dec_ref(v_n_1672_);
lean_dec_ref(v_init_1670_);
return v_res_1679_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1(lean_object* v_goal_1680_, lean_object* v_t_1681_, lean_object* v_init_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_){
_start:
{
lean_object* v_root_1688_; lean_object* v_tail_1689_; lean_object* v___y_1690_; uint8_t v___y_1691_; 
v_root_1688_ = lean_ctor_get(v_t_1681_, 0);
v_tail_1689_ = lean_ctor_get(v_t_1681_, 1);
lean_inc_ref(v_goal_1680_);
lean_inc_ref(v_init_1682_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__3(v_init_1682_, v_goal_1680_, v_root_1688_, v_init_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_);
v___y_1690_ = _res.v0;
v___y_1691_ = _res.v1;
}
lean_dec_ref(v_init_1682_);
if (v___y_1691_ == 0)
{
if (lean_obj_tag(v___y_1690_) == 0)
{
lean_object* v_a_1692_; uint8_t v_tag_1693_; 
lean_dec_ref(v_goal_1680_);
v_a_1692_ = lean_ctor_get(v___y_1690_, 0);
lean_inc(v_a_1692_);
lean_dec_ref_known(v___y_1690_, 1);
v_tag_1693_ = 0;
struct lean_results_1 _res = {v_a_1692_, v_tag_1693_};
return _res;
}
else
{
lean_object* v_a_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; size_t v_sz_1697_; size_t v___x_1698_; lean_object* v___y_1699_; uint8_t v___y_1700_; 
v_a_1694_ = lean_ctor_get(v___y_1690_, 0);
lean_inc(v_a_1694_);
lean_dec_ref_known(v___y_1690_, 1);
v___x_1695_ = lean_box(0);
v___x_1696_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1696_, 0, v___x_1695_);
lean_ctor_set(v___x_1696_, 1, v_a_1694_);
v_sz_1697_ = lean_array_size(v_tail_1689_);
v___x_1698_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1_spec__4(v_goal_1680_, v_tail_1689_, v_sz_1697_, v___x_1698_, v___x_1696_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_);
v___y_1699_ = _res.v0;
v___y_1700_ = _res.v1;
}
if (v___y_1700_ == 0)
{
lean_object* v_fst_1701_; 
v_fst_1701_ = lean_ctor_get(v___y_1699_, 0);
if (!lean_is_scalar(v_fst_1701_))
{
lean_object* v_val_1704_; uint8_t v_tag_1705_; 
lean_inc_ref(v_fst_1701_);
lean_dec(v___y_1699_);
v_val_1704_ = lean_ctor_get(v_fst_1701_, 0);
lean_inc(v_val_1704_);
lean_dec_ref_known(v_fst_1701_, 1);
v_tag_1705_ = 0;
struct lean_results_1 _res = {v_val_1704_, v_tag_1705_};
return _res;
}
else
{
lean_object* v_snd_1702_; uint8_t v_tag_1703_; 
v_snd_1702_ = lean_ctor_get(v___y_1699_, 1);
lean_inc(v_snd_1702_);
lean_dec(v___y_1699_);
v_tag_1703_ = 0;
struct lean_results_1 _res = {v_snd_1702_, v_tag_1703_};
return _res;
}
}
else
{
uint8_t v_tag_1706_; 
v_tag_1706_ = 1;
struct lean_results_1 _res = {v___y_1699_, v_tag_1706_};
return _res;
}
}
}
else
{
uint8_t v_tag_1707_; 
lean_dec_ref(v_goal_1680_);
v_tag_1707_ = 1;
struct lean_results_1 _res = {v___y_1690_, v_tag_1707_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1___boxed(lean_object* v_goal_1708_, lean_object* v_t_1709_, lean_object* v_init_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_){
_start:
{
lean_object* v_res_1716_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1(v_goal_1708_, v_t_1709_, v_init_1710_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_);
v_res_1716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1716_, 0, _res.v0);
}
lean_dec(v___y_1714_);
lean_dec_ref(v___y_1713_);
lean_dec(v___y_1712_);
lean_dec_ref(v___y_1711_);
lean_dec_ref(v_t_1709_);
return v_res_1716_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__0(void){
_start:
{
lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; 
v___x_1717_ = lean_box(0);
v___x_1718_ = lean_unsigned_to_nat(16u);
v___x_1719_ = lean_mk_array(v___x_1718_, v___x_1717_);
return v___x_1719_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__1(void){
_start:
{
lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v_model_1722_; 
v___x_1720_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__0, &l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__0);
v___x_1721_ = lean_unsigned_to_nat(0u);
v_model_1722_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_model_1722_, 0, v___x_1721_);
lean_ctor_set(v_model_1722_, 1, v___x_1720_);
return v_model_1722_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_mkModel(lean_object* v_goal_1730_, lean_object* v_structId_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_){
_start:
{
lean_object* v_ref_1737_; lean_object* v___x_1738_; lean_object* v_model_1739_; lean_object* v___x_1740_; lean_object* v___y_1741_; uint8_t v___y_1742_; 
v_ref_1737_ = lean_ctor_get(v_a_1734_, 2);
v___x_1738_ = l_Lean_Meta_Grind_Arith_Linear_instInhabitedStruct_default;
v_model_1739_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__1, &l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__1);
v___x_1740_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_getStateCoreImpl___redArg(v___x_1740_, v_goal_1730_);
v___y_1741_ = _res.v0;
v___y_1742_ = _res.v1;
}
if (v___y_1742_ == 0)
{
lean_object* v_toGoalState_1743_; lean_object* v_structs_1744_; lean_object* v_exprs_1745_; lean_object* v___x_1746_; lean_object* v___y_1747_; uint8_t v___y_1748_; 
v_toGoalState_1743_ = lean_ctor_get(v_goal_1730_, 0);
v_structs_1744_ = lean_ctor_get(v___y_1741_, 0);
lean_inc_ref(v_structs_1744_);
lean_dec(v___y_1741_);
v_exprs_1745_ = lean_ctor_get(v_toGoalState_1743_, 2);
v___x_1746_ = lean_array_get(v___x_1738_, v_structs_1744_, v_structId_1731_);
lean_dec_ref(v_structs_1744_);
lean_inc(v___x_1746_);
lean_inc_ref(v_goal_1730_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__0(v_goal_1730_, v___x_1746_, v_exprs_1745_, v_model_1739_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_);
v___y_1747_ = _res.v0;
v___y_1748_ = _res.v1;
}
if (v___y_1748_ == 0)
{
lean_object* v___y_1749_; uint8_t v___y_1750_; 
lean_inc_ref(v_goal_1730_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_assignTerms(v_goal_1730_, v_structId_1731_, v___y_1747_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_);
v___y_1749_ = _res.v0;
v___y_1750_ = _res.v1;
}
if (v___y_1750_ == 0)
{
lean_object* v___y_1751_; uint8_t v___y_1752_; 
lean_inc_ref(v_goal_1730_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Linear_mkModel_spec__1(v_goal_1730_, v_exprs_1745_, v___y_1749_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_);
v___y_1751_ = _res.v0;
v___y_1752_ = _res.v1;
}
if (v___y_1752_ == 0)
{
lean_object* v_type_1753_; lean_object* v___x_1754_; lean_object* v___y_1755_; uint8_t v___y_1756_; 
v_type_1753_ = lean_ctor_get(v___x_1746_, 2);
lean_inc_ref(v_type_1753_);
lean_dec(v___x_1746_);
v___x_1754_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Model_0__Lean_Meta_Grind_Arith_Linear_hasType___boxed), 7, 1);
lean_closure_set(v___x_1754_, 0, v_type_1753_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_finalizeModel(v_goal_1730_, v___x_1754_, v___y_1751_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_);
v___y_1755_ = _res.v0;
v___y_1756_ = _res.v1;
}
if (v___y_1756_ == 0)
{
lean_object* v___x_1757_; lean_object* v___y_1758_; uint8_t v___y_1759_; 
v___x_1757_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_mkModel___closed__5));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_traceModel(v___x_1757_, v___y_1755_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_);
v___y_1758_ = _res.v0;
v___y_1759_ = _res.v1;
}
if (v___y_1759_ == 0)
{
uint8_t v_tag_1760_; 
lean_dec(v___y_1758_);
v_tag_1760_ = 0;
struct lean_results_1 _res = {v___y_1755_, v_tag_1760_};
return _res;
}
else
{
uint8_t v_tag_1761_; 
lean_dec(v___y_1755_);
v_tag_1761_ = 1;
struct lean_results_1 _res = {v___y_1758_, v_tag_1761_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1755_, v___y_1756_};
return _res;
}
}
else
{
uint8_t v_tag_1762_; 
lean_dec(v___x_1746_);
lean_dec_ref(v_goal_1730_);
v_tag_1762_ = 1;
struct lean_results_1 _res = {v___y_1751_, v_tag_1762_};
return _res;
}
}
else
{
uint8_t v_tag_1763_; 
lean_dec(v___x_1746_);
lean_dec_ref(v_goal_1730_);
v_tag_1763_ = 1;
struct lean_results_1 _res = {v___y_1749_, v_tag_1763_};
return _res;
}
}
else
{
uint8_t v_tag_1764_; 
lean_dec(v___x_1746_);
lean_dec_ref(v_goal_1730_);
v_tag_1764_ = 1;
struct lean_results_1 _res = {v___y_1747_, v_tag_1764_};
return _res;
}
}
else
{
lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; uint8_t v_tag_1769_; 
lean_dec_ref(v_goal_1730_);
v___x_1765_ = lean_io_error_to_string(v___y_1741_);
v___x_1766_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1766_, 0, v___x_1765_);
v___x_1767_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1767_, 0, v___x_1766_);
lean_inc(v_ref_1737_);
v___x_1768_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1768_, 0, v_ref_1737_);
lean_ctor_set(v___x_1768_, 1, v___x_1767_);
v_tag_1769_ = 1;
struct lean_results_1 _res = {v___x_1768_, v_tag_1769_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_mkModel___boxed(lean_object* v_goal_1770_, lean_object* v_structId_1771_, lean_object* v_a_1772_, lean_object* v_a_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_){
_start:
{
lean_object* v_res_1777_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_mkModel(v_goal_1770_, v_structId_1771_, v_a_1772_, v_a_1773_, v_a_1774_, v_a_1775_);
v_res_1777_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1777_, 0, _res.v0);
}
lean_dec(v_a_1775_);
lean_dec_ref(v_a_1774_);
lean_dec(v_a_1773_);
lean_dec_ref(v_a_1772_);
lean_dec(v_structId_1771_);
return v_res_1777_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Reify(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_ModelUtil(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Module_Envelope(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Model(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Reify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_ModelUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Module_Envelope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Model(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Reify(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_ModelUtil(uint8_t builtin);
lean_object* initialize_Init_Grind_Module_Envelope(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Model(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Reify(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_ModelUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Module_Envelope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Model(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Model(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Model(builtin);
}
#ifdef __cplusplus
}
#endif
