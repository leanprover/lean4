// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Cutsat.Util
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Cutsat.Types import Lean.Meta.Tactic.Simp.Arith.Int.Simp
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_getGoalStackDepth___redArg(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
extern lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
struct lean_results_1 l_Lean_Meta_Grind_SolverExtension_getState___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_outOfBounds___redArg(lean_object*);
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Int_Internal_Linear_Poly_denoteExpr___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkIntLit(lean_object*);
lean_object* l_Lean_mkIntLE(lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_quoteIfArithTerm(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_mkIntDvd(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Lean_instToExprInt_mkNat(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_shrink(lean_object*, lean_object*);
lean_object* l_Lean_mkIntEq(lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_isNatType(lean_object*);
uint8_t l_Lean_Meta_Grind_Arith_isIntType(lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* lean_int_emod(lean_object*, lean_object*);
lean_object* l_Rat_ofInt(lean_object*);
lean_object* l_Rat_add(lean_object*, lean_object*);
extern lean_object* l_instInhabitedRat;
lean_object* l_Rat_mul(lean_object*, lean_object*);
uint8_t l_Rat_instDecidableLe(lean_object*, lean_object*);
uint8_t l_Lean_Bool_toLBool(uint8_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t l_Int_Internal_Linear_Poly_isUnsatDvd(lean_object*, lean_object*);
uint8_t l_Int_Internal_Linear_Poly_isUnsatLe(lean_object*);
uint8_t l_instDecidableEqRat_decEq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isInconsistent___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_isNatValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
lean_object* l_Int_Internal_Linear_Poly_getConst(lean_object*);
lean_object* l_Int_Internal_Linear_Poly_gcdCoeffs_x27(lean_object*);
lean_object* l_Int_Internal_Linear_Poly_leadCoeff(lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* l_Int_gcd(lean_object*, lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
lean_object* l_Int_lcm(lean_object*, lean_object*);
static lean_once_cell_t l_Int_Internal_Linear_Poly_isZero___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_Poly_isZero___closed__0;
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isZero(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isZero___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_isSorted_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_isSorted_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isSorted(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isSorted___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_get_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_get_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_modify_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_modify_x27___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_modify_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_modify_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ISize"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(110, 52, 237, 35, 121, 142, 86, 222)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int64"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(67, 100, 38, 50, 157, 43, 83, 90)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int32"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(202, 24, 245, 188, 10, 96, 206, 241)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__5_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int16"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(61, 121, 89, 120, 57, 100, 28, 22)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__7_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Int8"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__8_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__8_value),LEAN_SCALAR_PTR_LITERAL(17, 171, 155, 218, 43, 77, 1, 67)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__9_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "USize"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__10_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__10_value),LEAN_SCALAR_PTR_LITERAL(109, 217, 26, 131, 232, 198, 207, 245)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__11 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__11_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt64"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__12 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__12_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__12_value),LEAN_SCALAR_PTR_LITERAL(58, 113, 45, 150, 103, 228, 0, 41)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__13 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__13_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt32"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__14 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__14_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__14_value),LEAN_SCALAR_PTR_LITERAL(98, 192, 58, 241, 186, 14, 255, 186)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__15 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__15_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "UInt16"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__16 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__16_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__16_value),LEAN_SCALAR_PTR_LITERAL(6, 214, 154, 233, 192, 74, 99, 135)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__17 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__17_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UInt8"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__18 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__18_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__18_value),LEAN_SCALAR_PTR_LITERAL(144, 254, 64, 72, 7, 99, 197, 218)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__19 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__19_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "BitVec"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__20 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__20_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__20_value),LEAN_SCALAR_PTR_LITERAL(108, 178, 58, 132, 143, 189, 222, 74)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__21 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__21_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Fin"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__22 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__22_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__22_value),LEAN_SCALAR_PTR_LITERAL(62, 91, 162, 2, 110, 238, 123, 219)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__23 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__23_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_canBeEvaluated___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_canBeEvaluated___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_canBeEvaluated(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_canBeEvaluated___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_inconsistent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_cutsat_mk_var(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getVars___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getVars___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_hasVar___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_hasVar___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_hasVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_hasVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isIntTerm___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isIntTerm___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isIntTerm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isIntTerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_eliminated___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_eliminated___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_eliminated(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_eliminated___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_cutsat_assert_eq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_assert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " + "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "*"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_pp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_pp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_pp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_pp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_denoteExpr_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_denoteExpr_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_markStored___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_markStored___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_markStored(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_markStored___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_markStored___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_markStored___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_markStored(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_markStored___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_markStored___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_markStored___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_markStored(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_markStored___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_markStored___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_markStored___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_markStored(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_markStored___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_isTrivial(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_isTrivial___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 3, .m_data = " ∣ "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__3;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__4;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__5;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__7_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__8;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNegInt"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__9 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__9_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__10_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__9_value),LEAN_SCALAR_PTR_LITERAL(217, 109, 233, 1, 211, 122, 77, 88)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__10 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__10_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__11;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "`grind` internal error, unexpected"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__1;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_isTrivial_spec__0(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_isTrivial(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_isTrivial___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 4, .m_data = " ≠ 0"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_throwUnexpected___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_throwUnexpected___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_throwUnexpected(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_throwUnexpected___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_cutsat_assert_le(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assert___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_isTrivial(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_isTrivial___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 4, .m_data = " ≤ 0"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_denoteExpr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_denoteExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_denoteExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_denoteExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_isTrivial(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_isTrivial___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " = 0"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_denoteExpr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_denoteExpr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_denoteExpr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_denoteExpr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_throwUnexpected___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_throwUnexpected___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_throwUnexpected(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_throwUnexpected___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getOccursOf___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getOccursOf___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getOccursOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getOccursOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__2_spec__2(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_addOcc___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_addOcc___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_addOcc___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_addOcc___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_addOcc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_addOcc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_updateOccs_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_updateOccs_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_updateOccs_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_updateOccs_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Int_Internal_Linear_Poly_updateOccs___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 55, .m_capacity = 55, .m_length = 54, .m_data = "`grind` internal error, unexpected constant polynomial"};
static const lean_object* l_Int_Internal_Linear_Poly_updateOccs___redArg___closed__0 = (const lean_object*)&l_Int_Internal_Linear_Poly_updateOccs___redArg___closed__0_value;
static lean_once_cell_t l_Int_Internal_Linear_Poly_updateOccs___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_Poly_updateOccs___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_updateOccs___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_updateOccs___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_updateOccs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_updateOccs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_eval_x3f_go_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_eval_x3f_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_eval_x3f_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Int_Internal_Linear_Poly_eval_x3f_spec__0(lean_object*);
static lean_once_cell_t l_Int_Internal_Linear_Poly_eval_x3f___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_Poly_eval_x3f___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_eval_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_eval_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_eval_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_eval_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_isUnsat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_isUnsat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_isUnsat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_isUnsat___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_satisfied___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_satisfied___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_satisfied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_satisfied___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_satisfiedLe___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_satisfiedLe___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_satisfiedLe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_satisfiedLe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_satisfied___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_satisfied___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_satisfied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_satisfied___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_satisfied___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_satisfied___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_satisfied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_satisfied___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_satisfied___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_satisfied___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_satisfied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_satisfied___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_findVarToSubst___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_findVarToSubst___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_findVarToSubst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_findVarToSubst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_numCases(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_numCases___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__1;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__2_value)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__3_value)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_UnsatProof_pp___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_UnsatProof_pp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_UnsatProof_pp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_UnsatProof_pp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Int_Internal_Linear_Poly_isZero___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lean_unsigned_to_nat(0u);
v___x_2_ = lean_nat_to_int(v___x_1_);
return v___x_2_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isZero(lean_object* v_x_3_){
_start:
{
if (lean_ptr_tag(v_x_3_) == 0)
{
lean_object* v_k_4_; lean_object* v___x_5_; uint8_t v___x_6_; 
v_k_4_ = lean_ctor_get(v_x_3_, 0);
v___x_5_ = lean_obj_once(&l_Int_Internal_Linear_Poly_isZero___closed__0, &l_Int_Internal_Linear_Poly_isZero___closed__0_once, _init_l_Int_Internal_Linear_Poly_isZero___closed__0);
v___x_6_ = lean_int_dec_eq(v_k_4_, v___x_5_);
return v___x_6_;
}
else
{
uint8_t v___x_7_; 
v___x_7_ = 0;
return v___x_7_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isZero___boxed(lean_object* v_x_8_){
_start:
{
uint8_t v_res_9_; lean_object* v_r_10_; 
v_res_9_ = l_Int_Internal_Linear_Poly_isZero(v_x_8_);
lean_dec_ref(v_x_8_);
v_r_10_ = lean_box(v_res_9_);
return v_r_10_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_isSorted_go(lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
if (lean_ptr_tag(v_a_12_) == 0)
{
uint8_t v___x_13_; 
lean_dec(v_a_11_);
v___x_13_ = 1;
return v___x_13_;
}
else
{
if (!lean_is_scalar(v_a_11_))
{
lean_object* v_v_18_; lean_object* v_p_19_; lean_object* v_val_20_; lean_object* v___x_22_; uint8_t v_isShared_23_; uint8_t v_isSharedCheck_29_; 
v_v_18_ = lean_ctor_get(v_a_12_, 1);
v_p_19_ = lean_ctor_get(v_a_12_, 2);
v_val_20_ = lean_ctor_get(v_a_11_, 0);
v_isSharedCheck_29_ = !lean_is_exclusive(v_a_11_);
if (v_isSharedCheck_29_ == 0)
{
v___x_22_ = v_a_11_;
v_isShared_23_ = v_isSharedCheck_29_;
goto v_resetjp_21_;
}
else
{
lean_inc(v_val_20_);
lean_dec(v_a_11_);
v___x_22_ = lean_box(0);
v_isShared_23_ = v_isSharedCheck_29_;
goto v_resetjp_21_;
}
v_resetjp_21_:
{
uint8_t v___x_24_; 
v___x_24_ = lean_nat_dec_lt(v_v_18_, v_val_20_);
lean_dec(v_val_20_);
if (v___x_24_ == 0)
{
lean_del_object(v___x_22_);
return v___x_24_;
}
else
{
lean_object* v___x_26_; 
lean_inc(v_v_18_);
if (v_isShared_23_ == 0)
{
lean_ctor_set(v___x_22_, 0, v_v_18_);
v___x_26_ = v___x_22_;
goto v_reusejp_25_;
}
else
{
lean_object* v_reuseFailAlloc_28_; 
v_reuseFailAlloc_28_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_28_, 0, v_v_18_);
v___x_26_ = v_reuseFailAlloc_28_;
goto v_reusejp_25_;
}
v_reusejp_25_:
{
v_a_11_ = v___x_26_;
v_a_12_ = v_p_19_;
goto _start;
}
}
}
}
else
{
lean_object* v_v_14_; lean_object* v_p_15_; lean_object* v___x_16_; 
v_v_14_ = lean_ctor_get(v_a_12_, 1);
v_p_15_ = lean_ctor_get(v_a_12_, 2);
lean_inc(v_v_14_);
v___x_16_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_16_, 0, v_v_14_);
v_a_11_ = v___x_16_;
v_a_12_ = v_p_15_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_isSorted_go___boxed(lean_object* v_a_30_, lean_object* v_a_31_){
_start:
{
uint8_t v_res_32_; lean_object* v_r_33_; 
v_res_32_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_isSorted_go(v_a_30_, v_a_31_);
lean_dec_ref(v_a_31_);
v_r_33_ = lean_box(v_res_32_);
return v_r_33_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_isSorted(lean_object* v_p_34_){
_start:
{
lean_object* v___x_35_; uint8_t v___x_36_; 
v___x_35_ = lean_box(0);
v___x_36_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_isSorted_go(v___x_35_, v_p_34_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_isSorted___boxed(lean_object* v_p_37_){
_start:
{
uint8_t v_res_38_; lean_object* v_r_39_; 
v_res_38_ = l_Int_Internal_Linear_Poly_isSorted(v_p_37_);
lean_dec_ref(v_p_37_);
v_r_39_ = lean_box(v_res_38_);
return v_r_39_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
return l_Lean_Meta_Grind_SolverExtension_getState___redArg(v___x_43_, v_a_40_, v_a_41_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg___boxed(lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_){
_start:
{
lean_object* v_res_49_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_46_, v_a_47_);
v_res_49_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_49_, 0, _res.v0);
}
lean_dec_ref(v_a_47_);
lean_dec(v_a_46_);
return v_res_49_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_get_x27(lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_50_, v_a_58_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_get_x27___boxed(lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_){
_start:
{
lean_object* v_res_74_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27(v_a_63_, v_a_64_, v_a_65_, v_a_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_, v_a_71_, v_a_72_);
v_res_74_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_74_, 0, _res.v0);
}
lean_dec(v_a_72_);
lean_dec_ref(v_a_71_);
lean_dec(v_a_70_);
lean_dec_ref(v_a_69_);
lean_dec(v_a_68_);
lean_dec_ref(v_a_67_);
lean_dec(v_a_66_);
lean_dec_ref(v_a_65_);
lean_dec(v_a_64_);
lean_dec(v_a_63_);
return v_res_74_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_modify_x27___redArg(lean_object* v_f_75_, lean_object* v_a_76_){
_start:
{
lean_object* v___x_78_; 
v___x_78_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_78_, v_f_75_, v_a_76_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_modify_x27___redArg___boxed(lean_object* v_f_81_, lean_object* v_a_82_, lean_object* v_a_83_){
_start:
{
lean_object* v_res_84_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_modify_x27___redArg(v_f_81_, v_a_82_);
v_res_84_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_84_, 0, _res.v0);
}
lean_dec(v_a_82_);
return v_res_84_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_modify_x27(lean_object* v_f_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_){
_start:
{
lean_object* v___x_97_; 
v___x_97_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_97_, v_f_85_, v_a_86_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_modify_x27___boxed(lean_object* v_f_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_){
_start:
{
lean_object* v_res_112_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_modify_x27(v_f_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, v_a_109_, v_a_110_);
v_res_112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_112_, 0, _res.v0);
}
lean_dec(v_a_110_);
lean_dec_ref(v_a_109_);
lean_dec(v_a_108_);
lean_dec_ref(v_a_107_);
lean_dec(v_a_106_);
lean_dec_ref(v_a_105_);
lean_dec(v_a_104_);
lean_dec_ref(v_a_103_);
lean_dec(v_a_102_);
lean_dec(v_a_101_);
return v_res_112_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg(lean_object* v_type_149_, lean_object* v_a_150_){
_start:
{
uint8_t v___x_156_; 
v___x_156_ = l_Lean_Meta_Grind_Arith_isNatType(v_type_149_);
if (v___x_156_ == 0)
{
uint8_t v___x_157_; 
v___x_157_ = l_Lean_Meta_Grind_Arith_isIntType(v_type_149_);
if (v___x_157_ == 0)
{
uint8_t v___x_158_; lean_object* v___y_159_; uint8_t v___y_160_; 
v___x_158_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_type_149_, v_a_150_);
v___y_159_ = _res.v0;
v___y_160_ = _res.v1;
}
if (v___y_160_ == 0)
{
lean_object* v___x_161_; lean_object* v___x_162_; uint8_t v___x_163_; 
v___x_161_ = l_Lean_Expr_cleanupAnnotations(v___y_159_);
lean_dec(v___y_159_);
v___x_162_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__1));
v___x_163_ = l_Lean_Expr_isConstOf(v___x_161_, v___x_162_);
if (v___x_163_ == 0)
{
lean_object* v___x_164_; uint8_t v___x_165_; 
v___x_164_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__3));
v___x_165_ = l_Lean_Expr_isConstOf(v___x_161_, v___x_164_);
if (v___x_165_ == 0)
{
lean_object* v___x_166_; uint8_t v___x_167_; 
v___x_166_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__5));
v___x_167_ = l_Lean_Expr_isConstOf(v___x_161_, v___x_166_);
if (v___x_167_ == 0)
{
lean_object* v___x_168_; uint8_t v___x_169_; 
v___x_168_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__7));
v___x_169_ = l_Lean_Expr_isConstOf(v___x_161_, v___x_168_);
if (v___x_169_ == 0)
{
lean_object* v___x_170_; uint8_t v___x_171_; 
v___x_170_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__9));
v___x_171_ = l_Lean_Expr_isConstOf(v___x_161_, v___x_170_);
if (v___x_171_ == 0)
{
lean_object* v___x_172_; uint8_t v___x_173_; 
v___x_172_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__11));
v___x_173_ = l_Lean_Expr_isConstOf(v___x_161_, v___x_172_);
if (v___x_173_ == 0)
{
lean_object* v___x_174_; uint8_t v___x_175_; 
v___x_174_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__13));
v___x_175_ = l_Lean_Expr_isConstOf(v___x_161_, v___x_174_);
if (v___x_175_ == 0)
{
lean_object* v___x_176_; uint8_t v___x_177_; 
v___x_176_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__15));
v___x_177_ = l_Lean_Expr_isConstOf(v___x_161_, v___x_176_);
if (v___x_177_ == 0)
{
lean_object* v___x_178_; uint8_t v___x_179_; 
v___x_178_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__17));
v___x_179_ = l_Lean_Expr_isConstOf(v___x_161_, v___x_178_);
if (v___x_179_ == 0)
{
lean_object* v___x_180_; uint8_t v___x_181_; 
v___x_180_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__19));
v___x_181_ = l_Lean_Expr_isConstOf(v___x_161_, v___x_180_);
if (v___x_181_ == 0)
{
uint8_t v___x_182_; 
v___x_182_ = l_Lean_Expr_isApp(v___x_161_);
if (v___x_182_ == 0)
{
uint8_t v_tag_183_; lean_object* v___x_184_; 
lean_dec_ref(v___x_161_);
v_tag_183_ = 0;
v___x_184_ = lean_box(v___x_157_);
struct lean_results_1 _res = {v___x_184_, v_tag_183_};
return _res;
}
else
{
lean_object* v___x_185_; lean_object* v___x_186_; uint8_t v___x_187_; 
v___x_185_ = l_Lean_Expr_appFnCleanup___redArg(v___x_161_);
lean_dec_ref(v___x_161_);
v___x_186_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__21));
v___x_187_ = l_Lean_Expr_isConstOf(v___x_185_, v___x_186_);
if (v___x_187_ == 0)
{
lean_object* v___x_188_; uint8_t v___x_189_; 
v___x_188_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__23));
v___x_189_ = l_Lean_Expr_isConstOf(v___x_185_, v___x_188_);
lean_dec_ref(v___x_185_);
if (v___x_189_ == 0)
{
uint8_t v_tag_190_; lean_object* v___x_191_; 
v_tag_190_ = 0;
v___x_191_ = lean_box(v___x_157_);
struct lean_results_1 _res = {v___x_191_, v_tag_190_};
return _res;
}
else
{
uint8_t v_tag_192_; lean_object* v___x_193_; 
v_tag_192_ = 0;
v___x_193_ = lean_box(v___x_158_);
struct lean_results_1 _res = {v___x_193_, v_tag_192_};
return _res;
}
}
else
{
uint8_t v_tag_194_; lean_object* v___x_195_; 
lean_dec_ref(v___x_185_);
v_tag_194_ = 0;
v___x_195_ = lean_box(v___x_158_);
struct lean_results_1 _res = {v___x_195_, v_tag_194_};
return _res;
}
}
}
else
{
uint8_t v_tag_196_; lean_object* v___x_197_; 
lean_dec_ref(v___x_161_);
v_tag_196_ = 0;
v___x_197_ = lean_box(v___x_158_);
struct lean_results_1 _res = {v___x_197_, v_tag_196_};
return _res;
}
}
else
{
uint8_t v_tag_198_; lean_object* v___x_199_; 
lean_dec_ref(v___x_161_);
v_tag_198_ = 0;
v___x_199_ = lean_box(v___x_158_);
struct lean_results_1 _res = {v___x_199_, v_tag_198_};
return _res;
}
}
else
{
uint8_t v_tag_200_; lean_object* v___x_201_; 
lean_dec_ref(v___x_161_);
v_tag_200_ = 0;
v___x_201_ = lean_box(v___x_158_);
struct lean_results_1 _res = {v___x_201_, v_tag_200_};
return _res;
}
}
else
{
uint8_t v_tag_202_; lean_object* v___x_203_; 
lean_dec_ref(v___x_161_);
v_tag_202_ = 0;
v___x_203_ = lean_box(v___x_158_);
struct lean_results_1 _res = {v___x_203_, v_tag_202_};
return _res;
}
}
else
{
uint8_t v_tag_204_; lean_object* v___x_205_; 
lean_dec_ref(v___x_161_);
v_tag_204_ = 0;
v___x_205_ = lean_box(v___x_158_);
struct lean_results_1 _res = {v___x_205_, v_tag_204_};
return _res;
}
}
else
{
uint8_t v_tag_206_; lean_object* v___x_207_; 
lean_dec_ref(v___x_161_);
v_tag_206_ = 0;
v___x_207_ = lean_box(v___x_158_);
struct lean_results_1 _res = {v___x_207_, v_tag_206_};
return _res;
}
}
else
{
uint8_t v_tag_208_; lean_object* v___x_209_; 
lean_dec_ref(v___x_161_);
v_tag_208_ = 0;
v___x_209_ = lean_box(v___x_158_);
struct lean_results_1 _res = {v___x_209_, v_tag_208_};
return _res;
}
}
else
{
uint8_t v_tag_210_; lean_object* v___x_211_; 
lean_dec_ref(v___x_161_);
v_tag_210_ = 0;
v___x_211_ = lean_box(v___x_158_);
struct lean_results_1 _res = {v___x_211_, v_tag_210_};
return _res;
}
}
else
{
uint8_t v_tag_212_; lean_object* v___x_213_; 
lean_dec_ref(v___x_161_);
v_tag_212_ = 0;
v___x_213_ = lean_box(v___x_158_);
struct lean_results_1 _res = {v___x_213_, v_tag_212_};
return _res;
}
}
else
{
uint8_t v_tag_214_; lean_object* v___x_215_; 
lean_dec_ref(v___x_161_);
v_tag_214_ = 0;
v___x_215_ = lean_box(v___x_158_);
struct lean_results_1 _res = {v___x_215_, v_tag_214_};
return _res;
}
}
else
{
uint8_t v_tag_216_; 
v_tag_216_ = 1;
struct lean_results_1 _res = {v___y_159_, v_tag_216_};
return _res;
}
}
else
{
lean_dec_ref(v_type_149_);
goto v___jp_152_;
}
}
else
{
lean_dec_ref(v_type_149_);
goto v___jp_152_;
}
v___jp_152_:
{
uint8_t v___x_153_; uint8_t v_tag_154_; lean_object* v___x_155_; 
v___x_153_ = 1;
v_tag_154_ = 0;
v___x_155_ = lean_box(v___x_153_);
struct lean_results_1 _res = {v___x_155_, v_tag_154_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___boxed(lean_object* v_type_217_, lean_object* v_a_218_, lean_object* v_a_219_){
_start:
{
lean_object* v_res_220_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg(v_type_217_, v_a_218_);
v_res_220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_220_, 0, _res.v0);
}
lean_dec(v_a_218_);
return v_res_220_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType(lean_object* v_type_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg(v_type_221_, v_a_229_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___boxed(lean_object* v_type_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_){
_start:
{
lean_object* v_res_247_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType(v_type_235_, v_a_236_, v_a_237_, v_a_238_, v_a_239_, v_a_240_, v_a_241_, v_a_242_, v_a_243_, v_a_244_, v_a_245_);
v_res_247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_247_, 0, _res.v0);
}
lean_dec(v_a_245_);
lean_dec_ref(v_a_244_);
lean_dec(v_a_243_);
lean_dec_ref(v_a_242_);
lean_dec(v_a_241_);
lean_dec_ref(v_a_240_);
lean_dec(v_a_239_);
lean_dec_ref(v_a_238_);
lean_dec(v_a_237_);
lean_dec(v_a_236_);
return v_res_247_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___redArg(lean_object* v_type_248_, lean_object* v_a_249_, lean_object* v_a_250_){
_start:
{
lean_object* v___y_252_; uint8_t v___y_253_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_249_);
v___y_252_ = _res.v0;
v___y_253_ = _res.v1;
}
if (v___y_253_ == 0)
{
uint8_t v_lia_254_; 
v_lia_254_ = lean_ctor_get_uint8(v___y_252_, sizeof(void*)*19 + 25);
lean_dec(v___y_252_);
if (v_lia_254_ == 0)
{
uint8_t v_tag_255_; lean_object* v___x_256_; 
lean_dec_ref(v_type_248_);
v_tag_255_ = 0;
v___x_256_ = lean_box(v_lia_254_);
struct lean_results_1 _res = {v___x_256_, v_tag_255_};
return _res;
}
else
{
return l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg(v_type_248_, v_a_250_);
}
}
else
{
uint8_t v_tag_259_; 
lean_dec_ref(v_type_248_);
v_tag_259_ = 1;
struct lean_results_1 _res = {v___y_252_, v_tag_259_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___redArg___boxed(lean_object* v_type_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_){
_start:
{
lean_object* v_res_264_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___redArg(v_type_260_, v_a_261_, v_a_262_);
v_res_264_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_264_, 0, _res.v0);
}
lean_dec(v_a_262_);
lean_dec_ref(v_a_261_);
return v_res_264_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType(lean_object* v_type_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___redArg(v_type_265_, v_a_268_, v_a_273_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___boxed(lean_object* v_type_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_){
_start:
{
lean_object* v_res_291_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType(v_type_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
v_res_291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_291_, 0, _res.v0);
}
lean_dec(v_a_289_);
lean_dec_ref(v_a_288_);
lean_dec(v_a_287_);
lean_dec_ref(v_a_286_);
lean_dec(v_a_285_);
lean_dec_ref(v_a_284_);
lean_dec(v_a_283_);
lean_dec_ref(v_a_282_);
lean_dec(v_a_281_);
lean_dec(v_a_280_);
return v_res_291_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_canBeEvaluated___redArg(lean_object* v_00_u03b1_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_){
_start:
{
lean_object* v___x_302_; lean_object* v___x_303_; uint8_t v___x_304_; 
v___x_302_ = l_Lean_Expr_cleanupAnnotations(v_00_u03b1_292_);
v___x_303_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__3));
v___x_304_ = l_Lean_Expr_isConstOf(v___x_302_, v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; uint8_t v___x_306_; 
v___x_305_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__5));
v___x_306_ = l_Lean_Expr_isConstOf(v___x_302_, v___x_305_);
if (v___x_306_ == 0)
{
lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_307_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__7));
v___x_308_ = l_Lean_Expr_isConstOf(v___x_302_, v___x_307_);
if (v___x_308_ == 0)
{
lean_object* v___x_309_; uint8_t v___x_310_; 
v___x_309_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__9));
v___x_310_ = l_Lean_Expr_isConstOf(v___x_302_, v___x_309_);
if (v___x_310_ == 0)
{
lean_object* v___x_311_; uint8_t v___x_312_; 
v___x_311_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__13));
v___x_312_ = l_Lean_Expr_isConstOf(v___x_302_, v___x_311_);
if (v___x_312_ == 0)
{
lean_object* v___x_313_; uint8_t v___x_314_; 
v___x_313_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__15));
v___x_314_ = l_Lean_Expr_isConstOf(v___x_302_, v___x_313_);
if (v___x_314_ == 0)
{
lean_object* v___x_315_; uint8_t v___x_316_; 
v___x_315_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__17));
v___x_316_ = l_Lean_Expr_isConstOf(v___x_302_, v___x_315_);
if (v___x_316_ == 0)
{
lean_object* v___x_317_; uint8_t v___x_318_; 
v___x_317_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__19));
v___x_318_ = l_Lean_Expr_isConstOf(v___x_302_, v___x_317_);
if (v___x_318_ == 0)
{
uint8_t v___x_319_; 
v___x_319_ = l_Lean_Expr_isApp(v___x_302_);
if (v___x_319_ == 0)
{
uint8_t v_tag_320_; lean_object* v___x_321_; 
lean_dec_ref(v___x_302_);
v_tag_320_ = 0;
v___x_321_ = lean_box(v___x_318_);
struct lean_results_1 _res = {v___x_321_, v_tag_320_};
return _res;
}
else
{
lean_object* v_arg_322_; lean_object* v___x_323_; lean_object* v___x_324_; uint8_t v___x_325_; 
v_arg_322_ = lean_ctor_get(v___x_302_, 1);
lean_inc_ref(v_arg_322_);
v___x_323_ = l_Lean_Expr_appFnCleanup___redArg(v___x_302_);
lean_dec_ref(v___x_302_);
v___x_324_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__21));
v___x_325_ = l_Lean_Expr_isConstOf(v___x_323_, v___x_324_);
if (v___x_325_ == 0)
{
lean_object* v___x_326_; uint8_t v___x_327_; 
v___x_326_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_isSupportedType___redArg___closed__23));
v___x_327_ = l_Lean_Expr_isConstOf(v___x_323_, v___x_326_);
lean_dec_ref(v___x_323_);
if (v___x_327_ == 0)
{
uint8_t v_tag_328_; lean_object* v___x_329_; 
lean_dec_ref(v_arg_322_);
v_tag_328_ = 0;
v___x_329_ = lean_box(v___x_318_);
struct lean_results_1 _res = {v___x_329_, v_tag_328_};
return _res;
}
else
{
lean_object* v___y_330_; uint8_t v___y_331_; 
{
struct lean_results_1 _res = l_Lean_Meta_isNatValue(v_arg_322_, v_a_293_, v_a_294_, v_a_295_, v_a_296_);
v___y_330_ = _res.v0;
v___y_331_ = _res.v1;
}
lean_dec_ref(v_arg_322_);
struct lean_results_1 _res = {v___y_330_, v___y_331_};
return _res;
}
}
else
{
lean_object* v___y_332_; uint8_t v___y_333_; 
lean_dec_ref(v___x_323_);
{
struct lean_results_1 _res = l_Lean_Meta_isNatValue(v_arg_322_, v_a_293_, v_a_294_, v_a_295_, v_a_296_);
v___y_332_ = _res.v0;
v___y_333_ = _res.v1;
}
lean_dec_ref(v_arg_322_);
struct lean_results_1 _res = {v___y_332_, v___y_333_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_302_);
goto v___jp_298_;
}
}
else
{
lean_dec_ref(v___x_302_);
goto v___jp_298_;
}
}
else
{
lean_dec_ref(v___x_302_);
goto v___jp_298_;
}
}
else
{
lean_dec_ref(v___x_302_);
goto v___jp_298_;
}
}
else
{
lean_dec_ref(v___x_302_);
goto v___jp_298_;
}
}
else
{
lean_dec_ref(v___x_302_);
goto v___jp_298_;
}
}
else
{
lean_dec_ref(v___x_302_);
goto v___jp_298_;
}
}
else
{
lean_dec_ref(v___x_302_);
goto v___jp_298_;
}
v___jp_298_:
{
uint8_t v___x_299_; uint8_t v_tag_300_; lean_object* v___x_301_; 
v___x_299_ = 1;
v_tag_300_ = 0;
v___x_301_ = lean_box(v___x_299_);
struct lean_results_1 _res = {v___x_301_, v_tag_300_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_canBeEvaluated___redArg___boxed(lean_object* v_00_u03b1_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_){
_start:
{
lean_object* v_res_340_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_canBeEvaluated___redArg(v_00_u03b1_334_, v_a_335_, v_a_336_, v_a_337_, v_a_338_);
v_res_340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_340_, 0, _res.v0);
}
lean_dec(v_a_338_);
lean_dec_ref(v_a_337_);
lean_dec(v_a_336_);
lean_dec_ref(v_a_335_);
lean_dec_ref(v_00_u03b1_334_);
return v_res_340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_canBeEvaluated(lean_object* v_00_u03b1_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_canBeEvaluated___redArg(v_00_u03b1_341_, v_a_348_, v_a_349_, v_a_350_, v_a_351_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_canBeEvaluated___boxed(lean_object* v_00_u03b1_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_){
_start:
{
lean_object* v_res_367_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_canBeEvaluated(v_00_u03b1_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_, v_a_360_, v_a_361_, v_a_362_, v_a_363_, v_a_364_, v_a_365_);
v_res_367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_367_, 0, _res.v0);
}
lean_dec(v_a_365_);
lean_dec_ref(v_a_364_);
lean_dec(v_a_363_);
lean_dec_ref(v_a_362_);
lean_dec(v_a_361_);
lean_dec_ref(v_a_360_);
lean_dec(v_a_359_);
lean_dec_ref(v_a_358_);
lean_dec(v_a_357_);
lean_dec(v_a_356_);
lean_dec_ref(v_00_u03b1_355_);
return v_res_367_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(lean_object* v_a_368_, lean_object* v_a_369_){
_start:
{
lean_object* v___y_371_; uint8_t v___y_372_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_368_);
v___y_371_ = _res.v0;
v___y_372_ = _res.v1;
}
if (v___y_372_ == 0)
{
uint8_t v___x_373_; 
v___x_373_ = lean_unbox(v___y_371_);
if (v___x_373_ == 0)
{
lean_object* v___y_374_; uint8_t v___y_375_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_368_, v_a_369_);
v___y_374_ = _res.v0;
v___y_375_ = _res.v1;
}
if (v___y_375_ == 0)
{
lean_object* v_conflict_x3f_376_; 
v_conflict_x3f_376_ = lean_ctor_get(v___y_374_, 18);
lean_inc(v_conflict_x3f_376_);
lean_dec(v___y_374_);
if (!lean_is_scalar(v_conflict_x3f_376_))
{
uint8_t v___x_378_; uint8_t v_tag_379_; lean_object* v___x_380_; 
lean_dec_ref_known(v_conflict_x3f_376_, 1);
lean_dec(v___y_371_);
v___x_378_ = 1;
v_tag_379_ = 0;
v___x_380_ = lean_box(v___x_378_);
struct lean_results_1 _res = {v___x_380_, v_tag_379_};
return _res;
}
else
{
uint8_t v_tag_377_; 
v_tag_377_ = 0;
struct lean_results_1 _res = {v___y_371_, v_tag_377_};
return _res;
}
}
else
{
uint8_t v_tag_381_; 
lean_dec(v___y_371_);
v_tag_381_ = 1;
struct lean_results_1 _res = {v___y_374_, v_tag_381_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_371_, v___y_372_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_371_, v___y_372_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg___boxed(lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_){
_start:
{
lean_object* v_res_385_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v_a_382_, v_a_383_);
v_res_385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_385_, 0, _res.v0);
}
lean_dec_ref(v_a_383_);
lean_dec(v_a_382_);
return v_res_385_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_inconsistent(lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_, lean_object* v_a_393_, lean_object* v_a_394_, lean_object* v_a_395_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v_a_386_, v_a_394_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___boxed(lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_){
_start:
{
lean_object* v_res_410_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent(v_a_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_, v_a_406_, v_a_407_, v_a_408_);
v_res_410_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_410_, 0, _res.v0);
}
lean_dec(v_a_408_);
lean_dec_ref(v_a_407_);
lean_dec(v_a_406_);
lean_dec_ref(v_a_405_);
lean_dec(v_a_404_);
lean_dec_ref(v_a_403_);
lean_dec(v_a_402_);
lean_dec_ref(v_a_401_);
lean_dec(v_a_400_);
lean_dec(v_a_399_);
return v_res_410_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkVar___boxed(lean_object* v_e_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_00___x40___internal___hyg_434_){
_start:
{
lean_object* v_res_435_; 
v_res_435_ = lean_grind_cutsat_mk_var(v_e_423_, v_a_424_, v_a_425_, v_a_426_, v_a_427_, v_a_428_, v_a_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_);
lean_dec(v_a_433_);
lean_dec_ref(v_a_432_);
lean_dec(v_a_431_);
lean_dec_ref(v_a_430_);
lean_dec(v_a_429_);
lean_dec_ref(v_a_428_);
lean_dec(v_a_427_);
lean_dec_ref(v_a_426_);
lean_dec(v_a_425_);
lean_dec(v_a_424_);
return v_res_435_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getVars___redArg(lean_object* v_a_436_, lean_object* v_a_437_){
_start:
{
lean_object* v___y_439_; uint8_t v___y_440_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_436_, v_a_437_);
v___y_439_ = _res.v0;
v___y_440_ = _res.v1;
}
if (v___y_440_ == 0)
{
lean_object* v_vars_441_; uint8_t v_tag_442_; 
v_vars_441_ = lean_ctor_get(v___y_439_, 0);
lean_inc_ref(v_vars_441_);
lean_dec(v___y_439_);
v_tag_442_ = 0;
struct lean_results_1 _res = {v_vars_441_, v_tag_442_};
return _res;
}
else
{
uint8_t v_tag_443_; 
v_tag_443_ = 1;
struct lean_results_1 _res = {v___y_439_, v_tag_443_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getVars___redArg___boxed(lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_){
_start:
{
lean_object* v_res_447_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getVars___redArg(v_a_444_, v_a_445_);
v_res_447_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_447_, 0, _res.v0);
}
lean_dec_ref(v_a_445_);
lean_dec(v_a_444_);
return v_res_447_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getVars(lean_object* v_a_448_, lean_object* v_a_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_getVars___redArg(v_a_448_, v_a_456_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getVars___boxed(lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_){
_start:
{
lean_object* v_res_472_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getVars(v_a_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_, v_a_467_, v_a_468_, v_a_469_, v_a_470_);
v_res_472_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_472_, 0, _res.v0);
}
lean_dec(v_a_470_);
lean_dec_ref(v_a_469_);
lean_dec(v_a_468_);
lean_dec_ref(v_a_467_);
lean_dec(v_a_466_);
lean_dec_ref(v_a_465_);
lean_dec(v_a_464_);
lean_dec_ref(v_a_463_);
lean_dec(v_a_462_);
lean_dec(v_a_461_);
return v_res_472_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(lean_object* v_x_473_, lean_object* v_a_474_, lean_object* v_a_475_){
_start:
{
lean_object* v___x_477_; lean_object* v___y_478_; uint8_t v___y_479_; 
v___x_477_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_474_, v_a_475_);
v___y_478_ = _res.v0;
v___y_479_ = _res.v1;
}
if (v___y_479_ == 0)
{
lean_object* v_vars_480_; lean_object* v_size_481_; uint8_t v___x_482_; 
v_vars_480_ = lean_ctor_get(v___y_478_, 0);
lean_inc_ref(v_vars_480_);
lean_dec(v___y_478_);
v_size_481_ = lean_ctor_get(v_vars_480_, 2);
v___x_482_ = lean_nat_dec_lt(v_x_473_, v_size_481_);
if (v___x_482_ == 0)
{
lean_object* v___x_483_; uint8_t v_tag_484_; 
lean_dec_ref(v_vars_480_);
v___x_483_ = l_outOfBounds___redArg(v___x_477_);
v_tag_484_ = 0;
struct lean_results_1 _res = {v___x_483_, v_tag_484_};
return _res;
}
else
{
lean_object* v___x_485_; uint8_t v_tag_486_; 
v___x_485_ = l_Lean_PersistentArray_get_x21___redArg(v___x_477_, v_vars_480_, v_x_473_);
lean_dec_ref(v_vars_480_);
v_tag_486_ = 0;
struct lean_results_1 _res = {v___x_485_, v_tag_486_};
return _res;
}
}
else
{
uint8_t v_tag_487_; 
v_tag_487_ = 1;
struct lean_results_1 _res = {v___y_478_, v_tag_487_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg___boxed(lean_object* v_x_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_){
_start:
{
lean_object* v_res_492_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(v_x_488_, v_a_489_, v_a_490_);
v_res_492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_492_, 0, _res.v0);
}
lean_dec_ref(v_a_490_);
lean_dec(v_a_489_);
lean_dec(v_x_488_);
return v_res_492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getVar(lean_object* v_x_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(v_x_493_, v_a_494_, v_a_502_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getVar___boxed(lean_object* v_x_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_, lean_object* v_a_512_, lean_object* v_a_513_, lean_object* v_a_514_, lean_object* v_a_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_){
_start:
{
lean_object* v_res_519_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getVar(v_x_507_, v_a_508_, v_a_509_, v_a_510_, v_a_511_, v_a_512_, v_a_513_, v_a_514_, v_a_515_, v_a_516_, v_a_517_);
v_res_519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_519_, 0, _res.v0);
}
lean_dec(v_a_517_);
lean_dec_ref(v_a_516_);
lean_dec(v_a_515_);
lean_dec_ref(v_a_514_);
lean_dec(v_a_513_);
lean_dec_ref(v_a_512_);
lean_dec(v_a_511_);
lean_dec_ref(v_a_510_);
lean_dec(v_a_509_);
lean_dec(v_a_508_);
lean_dec(v_x_507_);
return v_res_519_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_520_, lean_object* v_k_521_, uint8_t v_miss_522_, size_t v_i_523_){
_start:
{
size_t v___x_524_; uint8_t v___x_525_; 
v___x_524_ = lean_array_size(v_keys_520_);
v___x_525_ = lean_usize_dec_lt(v_i_523_, v___x_524_);
if (v___x_525_ == 0)
{
return v_miss_522_;
}
else
{
lean_object* v_key_526_; size_t v___x_527_; size_t v___x_528_; uint8_t v___x_529_; 
v_key_526_ = lean_array_uget_borrowed(v_keys_520_, v_i_523_);
v___x_527_ = lean_ptr_addr(v_k_521_);
v___x_528_ = lean_ptr_addr(v_key_526_);
v___x_529_ = lean_usize_dec_eq(v___x_527_, v___x_528_);
if (v___x_529_ == 0)
{
size_t v___x_530_; size_t v___x_531_; 
v___x_530_ = ((size_t)1ULL);
v___x_531_ = lean_usize_add(v_i_523_, v___x_530_);
v_i_523_ = v___x_531_;
goto _start;
}
else
{
return v___x_529_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_533_, lean_object* v_k_534_, lean_object* v_miss_535_, lean_object* v_i_536_){
_start:
{
uint8_t v_miss_boxed_537_; size_t v_i_boxed_538_; uint8_t v_res_539_; lean_object* v_r_540_; 
v_miss_boxed_537_ = lean_unbox(v_miss_535_);
v_i_boxed_538_ = lean_unbox_usize(v_i_536_);
lean_dec(v_i_536_);
v_res_539_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0_spec__1___redArg(v_keys_533_, v_k_534_, v_miss_boxed_537_, v_i_boxed_538_);
lean_dec_ref(v_k_534_);
lean_dec_ref(v_keys_533_);
v_r_540_ = lean_box(v_res_539_);
return v_r_540_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0___redArg(lean_object* v_x_541_, size_t v_x_542_, lean_object* v_x_543_){
_start:
{
if (lean_ptr_tag(v_x_541_) == 0)
{
lean_object* v_es_544_; lean_object* v___x_545_; size_t v___x_546_; size_t v___x_547_; lean_object* v_j_548_; lean_object* v___x_549_; 
v_es_544_ = lean_ctor_get(v_x_541_, 0);
v___x_545_ = lean_box(2);
v___x_546_ = ((size_t)31ULL);
v___x_547_ = lean_usize_land(v_x_542_, v___x_546_);
v_j_548_ = lean_usize_to_nat(v___x_547_);
v___x_549_ = lean_array_get_borrowed(v___x_545_, v_es_544_, v_j_548_);
lean_dec(v_j_548_);
switch(lean_obj_tag(v___x_549_))
{
case 0:
{
lean_object* v_key_550_; size_t v___x_551_; size_t v___x_552_; uint8_t v___x_553_; 
v_key_550_ = lean_ctor_get(v___x_549_, 0);
v___x_551_ = lean_ptr_addr(v_x_543_);
v___x_552_ = lean_ptr_addr(v_key_550_);
v___x_553_ = lean_usize_dec_eq(v___x_551_, v___x_552_);
return v___x_553_;
}
case 1:
{
lean_object* v_node_554_; size_t v___x_555_; size_t v___x_556_; 
v_node_554_ = lean_ctor_get(v___x_549_, 0);
v___x_555_ = ((size_t)5ULL);
v___x_556_ = lean_usize_shift_right(v_x_542_, v___x_555_);
v_x_541_ = v_node_554_;
v_x_542_ = v___x_556_;
goto _start;
}
case 2:
{
uint8_t v___x_558_; 
v___x_558_ = 0;
return v___x_558_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_559_; uint8_t v___x_560_; size_t v_i_561_; uint8_t v___x_562_; 
v_ks_559_ = lean_ctor_get(v_x_541_, 0);
v___x_560_ = 0;
v_i_561_ = ((size_t)0ULL);
v___x_562_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0_spec__1___redArg(v_ks_559_, v_x_543_, v___x_560_, v_i_561_);
return v___x_562_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0___redArg___boxed(lean_object* v_x_563_, lean_object* v_x_564_, lean_object* v_x_565_){
_start:
{
size_t v_x_667__boxed_566_; uint8_t v_res_567_; lean_object* v_r_568_; 
v_x_667__boxed_566_ = lean_unbox_usize(v_x_564_);
lean_dec(v_x_564_);
v_res_567_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0___redArg(v_x_563_, v_x_667__boxed_566_, v_x_565_);
lean_dec_ref(v_x_565_);
lean_dec_ref(v_x_563_);
v_r_568_ = lean_box(v_res_567_);
return v_r_568_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0___redArg(lean_object* v_x_569_, lean_object* v_x_570_){
_start:
{
size_t v___x_571_; size_t v___x_572_; size_t v___x_573_; uint64_t v___x_574_; size_t v___x_575_; uint8_t v___x_576_; 
v___x_571_ = lean_ptr_addr(v_x_570_);
v___x_572_ = ((size_t)3ULL);
v___x_573_ = lean_usize_shift_right(v___x_571_, v___x_572_);
v___x_574_ = lean_usize_to_uint64(v___x_573_);
v___x_575_ = lean_uint64_to_usize(v___x_574_);
v___x_576_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0___redArg(v_x_569_, v___x_575_, v_x_570_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0___redArg___boxed(lean_object* v_x_577_, lean_object* v_x_578_){
_start:
{
uint8_t v_res_579_; lean_object* v_r_580_; 
v_res_579_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0___redArg(v_x_577_, v_x_578_);
lean_dec_ref(v_x_578_);
lean_dec_ref(v_x_577_);
v_r_580_ = lean_box(v_res_579_);
return v_r_580_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_hasVar___redArg(lean_object* v_e_581_, lean_object* v_a_582_, lean_object* v_a_583_){
_start:
{
lean_object* v___y_585_; uint8_t v___y_586_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_582_, v_a_583_);
v___y_585_ = _res.v0;
v___y_586_ = _res.v1;
}
if (v___y_586_ == 0)
{
lean_object* v_varMap_587_; uint8_t v___x_588_; uint8_t v_tag_589_; lean_object* v___x_590_; 
v_varMap_587_ = lean_ctor_get(v___y_585_, 1);
lean_inc_ref(v_varMap_587_);
lean_dec(v___y_585_);
v___x_588_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0___redArg(v_varMap_587_, v_e_581_);
lean_dec_ref(v_varMap_587_);
v_tag_589_ = 0;
v___x_590_ = lean_box(v___x_588_);
struct lean_results_1 _res = {v___x_590_, v_tag_589_};
return _res;
}
else
{
uint8_t v_tag_591_; 
v_tag_591_ = 1;
struct lean_results_1 _res = {v___y_585_, v_tag_591_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_hasVar___redArg___boxed(lean_object* v_e_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_){
_start:
{
lean_object* v_res_596_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_hasVar___redArg(v_e_592_, v_a_593_, v_a_594_);
v_res_596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_596_, 0, _res.v0);
}
lean_dec_ref(v_a_594_);
lean_dec(v_a_593_);
lean_dec_ref(v_e_592_);
return v_res_596_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_hasVar(lean_object* v_e_597_, lean_object* v_a_598_, lean_object* v_a_599_, lean_object* v_a_600_, lean_object* v_a_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_hasVar___redArg(v_e_597_, v_a_598_, v_a_606_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_hasVar___boxed(lean_object* v_e_611_, lean_object* v_a_612_, lean_object* v_a_613_, lean_object* v_a_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_){
_start:
{
lean_object* v_res_623_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_hasVar(v_e_611_, v_a_612_, v_a_613_, v_a_614_, v_a_615_, v_a_616_, v_a_617_, v_a_618_, v_a_619_, v_a_620_, v_a_621_);
v_res_623_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_623_, 0, _res.v0);
}
lean_dec(v_a_621_);
lean_dec_ref(v_a_620_);
lean_dec(v_a_619_);
lean_dec_ref(v_a_618_);
lean_dec(v_a_617_);
lean_dec_ref(v_a_616_);
lean_dec(v_a_615_);
lean_dec_ref(v_a_614_);
lean_dec(v_a_613_);
lean_dec(v_a_612_);
lean_dec_ref(v_e_611_);
return v_res_623_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0(lean_object* v_00_u03b2_624_, lean_object* v_x_625_, lean_object* v_x_626_){
_start:
{
uint8_t v___x_627_; 
v___x_627_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0___redArg(v_x_625_, v_x_626_);
return v___x_627_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0___boxed(lean_object* v_00_u03b2_628_, lean_object* v_x_629_, lean_object* v_x_630_){
_start:
{
uint8_t v_res_631_; lean_object* v_r_632_; 
v_res_631_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0(v_00_u03b2_628_, v_x_629_, v_x_630_);
lean_dec_ref(v_x_630_);
lean_dec_ref(v_x_629_);
v_r_632_ = lean_box(v_res_631_);
return v_r_632_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0(lean_object* v_00_u03b2_633_, lean_object* v_x_634_, size_t v_x_635_, lean_object* v_x_636_){
_start:
{
uint8_t v___x_637_; 
v___x_637_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0___redArg(v_x_634_, v_x_635_, v_x_636_);
return v___x_637_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0___boxed(lean_object* v_00_u03b2_638_, lean_object* v_x_639_, lean_object* v_x_640_, lean_object* v_x_641_){
_start:
{
size_t v_x_766__boxed_642_; uint8_t v_res_643_; lean_object* v_r_644_; 
v_x_766__boxed_642_ = lean_unbox_usize(v_x_640_);
lean_dec(v_x_640_);
v_res_643_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0(v_00_u03b2_638_, v_x_639_, v_x_766__boxed_642_, v_x_641_);
lean_dec_ref(v_x_641_);
lean_dec_ref(v_x_639_);
v_r_644_ = lean_box(v_res_643_);
return v_r_644_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_645_, lean_object* v_keys_646_, lean_object* v_vals_647_, lean_object* v_heq_648_, lean_object* v_k_649_, uint8_t v_miss_650_, size_t v_i_651_){
_start:
{
uint8_t v___x_652_; 
v___x_652_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0_spec__1___redArg(v_keys_646_, v_k_649_, v_miss_650_, v_i_651_);
return v___x_652_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_653_, lean_object* v_keys_654_, lean_object* v_vals_655_, lean_object* v_heq_656_, lean_object* v_k_657_, lean_object* v_miss_658_, lean_object* v_i_659_){
_start:
{
uint8_t v_miss_boxed_660_; size_t v_i_boxed_661_; uint8_t v_res_662_; lean_object* v_r_663_; 
v_miss_boxed_660_ = lean_unbox(v_miss_658_);
v_i_boxed_661_ = lean_unbox_usize(v_i_659_);
lean_dec(v_i_659_);
v_res_662_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Cutsat_hasVar_spec__0_spec__0_spec__1(v_00_u03b2_653_, v_keys_654_, v_vals_655_, v_heq_656_, v_k_657_, v_miss_boxed_660_, v_i_boxed_661_);
lean_dec_ref(v_k_657_);
lean_dec_ref(v_vals_655_);
lean_dec_ref(v_keys_654_);
v_r_663_ = lean_box(v_res_662_);
return v_r_663_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isIntTerm___redArg(lean_object* v_e_664_, lean_object* v_a_665_, lean_object* v_a_666_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_hasVar___redArg(v_e_664_, v_a_665_, v_a_666_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isIntTerm___redArg___boxed(lean_object* v_e_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_){
_start:
{
lean_object* v_res_674_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isIntTerm___redArg(v_e_670_, v_a_671_, v_a_672_);
v_res_674_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_674_, 0, _res.v0);
}
lean_dec_ref(v_a_672_);
lean_dec(v_a_671_);
lean_dec_ref(v_e_670_);
return v_res_674_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isIntTerm(lean_object* v_e_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_hasVar___redArg(v_e_675_, v_a_676_, v_a_684_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isIntTerm___boxed(lean_object* v_e_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_){
_start:
{
lean_object* v_res_701_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isIntTerm(v_e_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_, v_a_699_);
v_res_701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_701_, 0, _res.v0);
}
lean_dec(v_a_699_);
lean_dec_ref(v_a_698_);
lean_dec(v_a_697_);
lean_dec_ref(v_a_696_);
lean_dec(v_a_695_);
lean_dec_ref(v_a_694_);
lean_dec(v_a_693_);
lean_dec_ref(v_a_692_);
lean_dec(v_a_691_);
lean_dec(v_a_690_);
lean_dec_ref(v_e_689_);
return v_res_701_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_eliminated___redArg(lean_object* v_x_702_, lean_object* v_a_703_, lean_object* v_a_704_){
_start:
{
lean_object* v___x_706_; lean_object* v___y_707_; uint8_t v___y_708_; 
v___x_706_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_703_, v_a_704_);
v___y_707_ = _res.v0;
v___y_708_ = _res.v1;
}
if (v___y_708_ == 0)
{
lean_object* v___y_710_; lean_object* v_elimEqs_717_; lean_object* v_size_718_; uint8_t v___x_719_; 
v_elimEqs_717_ = lean_ctor_get(v___y_707_, 9);
lean_inc_ref(v_elimEqs_717_);
lean_dec(v___y_707_);
v_size_718_ = lean_ctor_get(v_elimEqs_717_, 2);
v___x_719_ = lean_nat_dec_lt(v_x_702_, v_size_718_);
if (v___x_719_ == 0)
{
lean_object* v___x_720_; 
lean_dec_ref(v_elimEqs_717_);
v___x_720_ = l_outOfBounds___redArg(v___x_706_);
v___y_710_ = v___x_720_;
goto v___jp_709_;
}
else
{
lean_object* v___x_721_; 
v___x_721_ = l_Lean_PersistentArray_get_x21___redArg(v___x_706_, v_elimEqs_717_, v_x_702_);
lean_dec_ref(v_elimEqs_717_);
v___y_710_ = v___x_721_;
goto v___jp_709_;
}
v___jp_709_:
{
if (!lean_is_scalar(v___y_710_))
{
uint8_t v___x_714_; uint8_t v_tag_715_; lean_object* v___x_716_; 
lean_dec_ref_known(v___y_710_, 1);
v___x_714_ = 1;
v_tag_715_ = 0;
v___x_716_ = lean_box(v___x_714_);
struct lean_results_1 _res = {v___x_716_, v_tag_715_};
return _res;
}
else
{
uint8_t v___x_711_; uint8_t v_tag_712_; lean_object* v___x_713_; 
v___x_711_ = 0;
v_tag_712_ = 0;
v___x_713_ = lean_box(v___x_711_);
struct lean_results_1 _res = {v___x_713_, v_tag_712_};
return _res;
}
}
}
else
{
uint8_t v_tag_722_; 
v_tag_722_ = 1;
struct lean_results_1 _res = {v___y_707_, v_tag_722_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_eliminated___redArg___boxed(lean_object* v_x_723_, lean_object* v_a_724_, lean_object* v_a_725_, lean_object* v_a_726_){
_start:
{
lean_object* v_res_727_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_eliminated___redArg(v_x_723_, v_a_724_, v_a_725_);
v_res_727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_727_, 0, _res.v0);
}
lean_dec_ref(v_a_725_);
lean_dec(v_a_724_);
lean_dec(v_x_723_);
return v_res_727_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_eliminated(lean_object* v_x_728_, lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_eliminated___redArg(v_x_728_, v_a_729_, v_a_737_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_eliminated___boxed(lean_object* v_x_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_){
_start:
{
lean_object* v_res_754_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_eliminated(v_x_742_, v_a_743_, v_a_744_, v_a_745_, v_a_746_, v_a_747_, v_a_748_, v_a_749_, v_a_750_, v_a_751_, v_a_752_);
v_res_754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_754_, 0, _res.v0);
}
lean_dec(v_a_752_);
lean_dec_ref(v_a_751_);
lean_dec(v_a_750_);
lean_dec_ref(v_a_749_);
lean_dec(v_a_748_);
lean_dec_ref(v_a_747_);
lean_dec(v_a_746_);
lean_dec_ref(v_a_745_);
lean_dec(v_a_744_);
lean_dec(v_a_743_);
lean_dec(v_x_742_);
return v_res_754_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_assert___boxed(lean_object* v_c_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_00___x40___internal___hyg_778_){
_start:
{
lean_object* v_res_779_; 
v_res_779_ = lean_grind_cutsat_assert_eq(v_c_767_, v_a_768_, v_a_769_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_);
lean_dec(v_a_777_);
lean_dec_ref(v_a_776_);
lean_dec(v_a_775_);
lean_dec_ref(v_a_774_);
lean_dec(v_a_773_);
lean_dec_ref(v_a_772_);
lean_dec(v_a_771_);
lean_dec_ref(v_a_770_);
lean_dec(v_a_769_);
lean_dec(v_a_768_);
return v_res_779_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg___lam__0(lean_object* v_x_780_, lean_object* v_s_781_){
_start:
{
lean_object* v_vars_782_; lean_object* v_varMap_783_; lean_object* v_varsHistory_784_; lean_object* v_natToIntMap_785_; lean_object* v_natDef_786_; lean_object* v_dvds_787_; lean_object* v_lowers_788_; lean_object* v_uppers_789_; lean_object* v_diseqs_790_; lean_object* v_elimEqs_791_; lean_object* v_active_792_; lean_object* v_elimStack_793_; lean_object* v_occurs_794_; lean_object* v_assignment_795_; lean_object* v_nextCnstrId_796_; uint8_t v_caseSplits_797_; lean_object* v_steps_798_; lean_object* v_penalties_799_; lean_object* v_numReorderRequests_800_; lean_object* v_conflict_x3f_801_; lean_object* v_diseqSplits_802_; lean_object* v_divMod_803_; uint8_t v_usedCommRing_804_; lean_object* v_nonlinearOccs_805_; lean_object* v___x_807_; uint8_t v_isShared_808_; uint8_t v_isSharedCheck_813_; 
v_vars_782_ = lean_ctor_get(v_s_781_, 0);
v_varMap_783_ = lean_ctor_get(v_s_781_, 1);
v_varsHistory_784_ = lean_ctor_get(v_s_781_, 2);
v_natToIntMap_785_ = lean_ctor_get(v_s_781_, 3);
v_natDef_786_ = lean_ctor_get(v_s_781_, 4);
v_dvds_787_ = lean_ctor_get(v_s_781_, 5);
v_lowers_788_ = lean_ctor_get(v_s_781_, 6);
v_uppers_789_ = lean_ctor_get(v_s_781_, 7);
v_diseqs_790_ = lean_ctor_get(v_s_781_, 8);
v_elimEqs_791_ = lean_ctor_get(v_s_781_, 9);
v_active_792_ = lean_ctor_get(v_s_781_, 10);
v_elimStack_793_ = lean_ctor_get(v_s_781_, 11);
v_occurs_794_ = lean_ctor_get(v_s_781_, 12);
v_assignment_795_ = lean_ctor_get(v_s_781_, 13);
v_nextCnstrId_796_ = lean_ctor_get(v_s_781_, 14);
v_caseSplits_797_ = lean_ctor_get_uint8(v_s_781_, sizeof(void*)*22);
v_steps_798_ = lean_ctor_get(v_s_781_, 15);
v_penalties_799_ = lean_ctor_get(v_s_781_, 16);
v_numReorderRequests_800_ = lean_ctor_get(v_s_781_, 17);
v_conflict_x3f_801_ = lean_ctor_get(v_s_781_, 18);
v_diseqSplits_802_ = lean_ctor_get(v_s_781_, 19);
v_divMod_803_ = lean_ctor_get(v_s_781_, 20);
v_usedCommRing_804_ = lean_ctor_get_uint8(v_s_781_, sizeof(void*)*22 + 1);
v_nonlinearOccs_805_ = lean_ctor_get(v_s_781_, 21);
v_isSharedCheck_813_ = !lean_is_exclusive(v_s_781_);
if (v_isSharedCheck_813_ == 0)
{
v___x_807_ = v_s_781_;
v_isShared_808_ = v_isSharedCheck_813_;
goto v_resetjp_806_;
}
else
{
lean_inc(v_nonlinearOccs_805_);
lean_inc(v_divMod_803_);
lean_inc(v_diseqSplits_802_);
lean_inc(v_conflict_x3f_801_);
lean_inc(v_numReorderRequests_800_);
lean_inc(v_penalties_799_);
lean_inc(v_steps_798_);
lean_inc(v_nextCnstrId_796_);
lean_inc(v_assignment_795_);
lean_inc(v_occurs_794_);
lean_inc(v_elimStack_793_);
lean_inc(v_active_792_);
lean_inc(v_elimEqs_791_);
lean_inc(v_diseqs_790_);
lean_inc(v_uppers_789_);
lean_inc(v_lowers_788_);
lean_inc(v_dvds_787_);
lean_inc(v_natDef_786_);
lean_inc(v_natToIntMap_785_);
lean_inc(v_varsHistory_784_);
lean_inc(v_varMap_783_);
lean_inc(v_vars_782_);
lean_dec(v_s_781_);
v___x_807_ = lean_box(0);
v_isShared_808_ = v_isSharedCheck_813_;
goto v_resetjp_806_;
}
v_resetjp_806_:
{
lean_object* v___x_809_; lean_object* v___x_811_; 
v___x_809_ = l_Lean_Meta_Grind_Arith_shrink(v_assignment_795_, v_x_780_);
if (v_isShared_808_ == 0)
{
lean_ctor_set(v___x_807_, 13, v___x_809_);
v___x_811_ = v___x_807_;
goto v_reusejp_810_;
}
else
{
lean_object* v_reuseFailAlloc_812_; 
v_reuseFailAlloc_812_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_812_, 0, v_vars_782_);
lean_ctor_set(v_reuseFailAlloc_812_, 1, v_varMap_783_);
lean_ctor_set(v_reuseFailAlloc_812_, 2, v_varsHistory_784_);
lean_ctor_set(v_reuseFailAlloc_812_, 3, v_natToIntMap_785_);
lean_ctor_set(v_reuseFailAlloc_812_, 4, v_natDef_786_);
lean_ctor_set(v_reuseFailAlloc_812_, 5, v_dvds_787_);
lean_ctor_set(v_reuseFailAlloc_812_, 6, v_lowers_788_);
lean_ctor_set(v_reuseFailAlloc_812_, 7, v_uppers_789_);
lean_ctor_set(v_reuseFailAlloc_812_, 8, v_diseqs_790_);
lean_ctor_set(v_reuseFailAlloc_812_, 9, v_elimEqs_791_);
lean_ctor_set(v_reuseFailAlloc_812_, 10, v_active_792_);
lean_ctor_set(v_reuseFailAlloc_812_, 11, v_elimStack_793_);
lean_ctor_set(v_reuseFailAlloc_812_, 12, v_occurs_794_);
lean_ctor_set(v_reuseFailAlloc_812_, 13, v___x_809_);
lean_ctor_set(v_reuseFailAlloc_812_, 14, v_nextCnstrId_796_);
lean_ctor_set(v_reuseFailAlloc_812_, 15, v_steps_798_);
lean_ctor_set(v_reuseFailAlloc_812_, 16, v_penalties_799_);
lean_ctor_set(v_reuseFailAlloc_812_, 17, v_numReorderRequests_800_);
lean_ctor_set(v_reuseFailAlloc_812_, 18, v_conflict_x3f_801_);
lean_ctor_set(v_reuseFailAlloc_812_, 19, v_diseqSplits_802_);
lean_ctor_set(v_reuseFailAlloc_812_, 20, v_divMod_803_);
lean_ctor_set(v_reuseFailAlloc_812_, 21, v_nonlinearOccs_805_);
lean_ctor_set_uint8(v_reuseFailAlloc_812_, sizeof(void*)*22, v_caseSplits_797_);
lean_ctor_set_uint8(v_reuseFailAlloc_812_, sizeof(void*)*22 + 1, v_usedCommRing_804_);
v___x_811_ = v_reuseFailAlloc_812_;
goto v_reusejp_810_;
}
v_reusejp_810_:
{
return v___x_811_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg___lam__0___boxed(lean_object* v_x_814_, lean_object* v_s_815_){
_start:
{
lean_object* v_res_816_; 
v_res_816_ = l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg___lam__0(v_x_814_, v_s_815_);
lean_dec(v_x_814_);
return v_res_816_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg(lean_object* v_x_817_, lean_object* v_a_818_){
_start:
{
lean_object* v___f_820_; lean_object* v___x_821_; 
v___f_820_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_820_, 0, v_x_817_);
v___x_821_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_821_, v___f_820_, v_a_818_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg___boxed(lean_object* v_x_824_, lean_object* v_a_825_, lean_object* v_a_826_){
_start:
{
lean_object* v_res_827_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg(v_x_824_, v_a_825_);
v_res_827_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_827_, 0, _res.v0);
}
lean_dec(v_a_825_);
return v_res_827_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom(lean_object* v_x_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___redArg(v_x_828_, v_a_829_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom___boxed(lean_object* v_x_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_){
_start:
{
lean_object* v_res_854_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_resetAssignmentFrom(v_x_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_);
v_res_854_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_854_, 0, _res.v0);
}
lean_dec(v_a_852_);
lean_dec_ref(v_a_851_);
lean_dec(v_a_850_);
lean_dec_ref(v_a_849_);
lean_dec(v_a_848_);
lean_dec_ref(v_a_847_);
lean_dec(v_a_846_);
lean_dec_ref(v_a_845_);
lean_dec(v_a_844_);
lean_dec(v_a_843_);
return v_res_854_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__1(void){
_start:
{
lean_object* v___x_856_; lean_object* v___x_857_; 
v___x_856_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__0));
v___x_857_ = l_Lean_stringToMessageData(v___x_856_);
return v___x_857_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__2(void){
_start:
{
lean_object* v___x_858_; lean_object* v___x_859_; 
v___x_858_ = lean_unsigned_to_nat(1u);
v___x_859_ = lean_nat_to_int(v___x_858_);
return v___x_859_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__4(void){
_start:
{
lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_861_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__3));
v___x_862_ = l_Lean_stringToMessageData(v___x_861_);
return v___x_862_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg(lean_object* v_r_863_, lean_object* v_p_864_, lean_object* v_a_865_, lean_object* v_a_866_){
_start:
{
if (lean_ptr_tag(v_p_864_) == 0)
{
lean_object* v_k_868_; lean_object* v___x_870_; uint8_t v_isShared_871_; uint8_t v_isSharedCheck_884_; 
v_k_868_ = lean_ctor_get(v_p_864_, 0);
v_isSharedCheck_884_ = !lean_is_exclusive(v_p_864_);
if (v_isSharedCheck_884_ == 0)
{
v___x_870_ = v_p_864_;
v_isShared_871_ = v_isSharedCheck_884_;
goto v_resetjp_869_;
}
else
{
lean_inc(v_k_868_);
lean_dec(v_p_864_);
v___x_870_ = lean_box(0);
v_isShared_871_ = v_isSharedCheck_884_;
goto v_resetjp_869_;
}
v_resetjp_869_:
{
lean_object* v___x_872_; uint8_t v___x_873_; 
v___x_872_ = lean_obj_once(&l_Int_Internal_Linear_Poly_isZero___closed__0, &l_Int_Internal_Linear_Poly_isZero___closed__0_once, _init_l_Int_Internal_Linear_Poly_isZero___closed__0);
v___x_873_ = lean_int_dec_eq(v_k_868_, v___x_872_);
if (v___x_873_ == 0)
{
lean_object* v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_878_; 
v___x_874_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__1);
v___x_875_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_875_, 0, v_r_863_);
lean_ctor_set(v___x_875_, 1, v___x_874_);
v___x_876_ = l_Int_repr(v_k_868_);
lean_dec(v_k_868_);
if (v_isShared_871_ == 0)
{
lean_ctor_set_tag(v___x_870_, 3);
lean_ctor_set(v___x_870_, 0, v___x_876_);
v___x_878_ = v___x_870_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_882_; 
v_reuseFailAlloc_882_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_882_, 0, v___x_876_);
v___x_878_ = v_reuseFailAlloc_882_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
lean_object* v___x_879_; lean_object* v___x_880_; uint8_t v_tag_881_; 
v___x_879_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_879_, 0, v___x_878_);
v___x_880_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_880_, 0, v___x_875_);
lean_ctor_set(v___x_880_, 1, v___x_879_);
v_tag_881_ = 0;
struct lean_results_1 _res = {v___x_880_, v_tag_881_};
return _res;
}
}
else
{
uint8_t v_tag_883_; 
lean_del_object(v___x_870_);
lean_dec(v_k_868_);
v_tag_883_ = 0;
struct lean_results_1 _res = {v_r_863_, v_tag_883_};
return _res;
}
}
}
else
{
lean_object* v_k_885_; lean_object* v_v_886_; lean_object* v_p_887_; lean_object* v___x_888_; uint8_t v___x_889_; 
v_k_885_ = lean_ctor_get(v_p_864_, 0);
lean_inc(v_k_885_);
v_v_886_ = lean_ctor_get(v_p_864_, 1);
lean_inc(v_v_886_);
v_p_887_ = lean_ctor_get(v_p_864_, 2);
lean_inc_ref(v_p_887_);
lean_dec_ref_known(v_p_864_, 3);
v___x_888_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__2);
v___x_889_ = lean_int_dec_eq(v_k_885_, v___x_888_);
if (v___x_889_ == 0)
{
lean_object* v___y_890_; uint8_t v___y_891_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(v_v_886_, v_a_865_, v_a_866_);
v___y_890_ = _res.v0;
v___y_891_ = _res.v1;
}
lean_dec(v_v_886_);
if (v___y_891_ == 0)
{
lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; 
v___x_892_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__1);
v___x_893_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_893_, 0, v_r_863_);
lean_ctor_set(v___x_893_, 1, v___x_892_);
v___x_894_ = l_Int_repr(v_k_885_);
lean_dec(v_k_885_);
v___x_895_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_895_, 0, v___x_894_);
v___x_896_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_896_, 0, v___x_895_);
v___x_897_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_897_, 0, v___x_893_);
lean_ctor_set(v___x_897_, 1, v___x_896_);
v___x_898_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__4);
v___x_899_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_899_, 0, v___x_897_);
lean_ctor_set(v___x_899_, 1, v___x_898_);
v___x_900_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v___y_890_);
v___x_901_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_901_, 0, v___x_899_);
lean_ctor_set(v___x_901_, 1, v___x_900_);
v_r_863_ = v___x_901_;
v_p_864_ = v_p_887_;
goto _start;
}
else
{
uint8_t v_tag_904_; 
lean_dec_ref(v_p_887_);
lean_dec(v_k_885_);
lean_dec_ref(v_r_863_);
v_tag_904_ = 1;
struct lean_results_1 _res = {v___y_890_, v_tag_904_};
return _res;
}
}
else
{
lean_object* v___y_905_; uint8_t v___y_906_; 
lean_dec(v_k_885_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(v_v_886_, v_a_865_, v_a_866_);
v___y_905_ = _res.v0;
v___y_906_ = _res.v1;
}
lean_dec(v_v_886_);
if (v___y_906_ == 0)
{
lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
v___x_907_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__1);
v___x_908_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_908_, 0, v_r_863_);
lean_ctor_set(v___x_908_, 1, v___x_907_);
v___x_909_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v___y_905_);
v___x_910_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_910_, 0, v___x_908_);
lean_ctor_set(v___x_910_, 1, v___x_909_);
v_r_863_ = v___x_910_;
v_p_864_ = v_p_887_;
goto _start;
}
else
{
uint8_t v_tag_913_; 
lean_dec_ref(v_p_887_);
lean_dec_ref(v_r_863_);
v_tag_913_ = 1;
struct lean_results_1 _res = {v___y_905_, v_tag_913_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___boxed(lean_object* v_r_914_, lean_object* v_p_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_){
_start:
{
lean_object* v_res_919_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg(v_r_914_, v_p_915_, v_a_916_, v_a_917_);
v_res_919_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_919_, 0, _res.v0);
}
lean_dec_ref(v_a_917_);
lean_dec(v_a_916_);
return v_res_919_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go(lean_object* v_r_920_, lean_object* v_p_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_, lean_object* v_a_925_, lean_object* v_a_926_, lean_object* v_a_927_, lean_object* v_a_928_, lean_object* v_a_929_, lean_object* v_a_930_, lean_object* v_a_931_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg(v_r_920_, v_p_921_, v_a_922_, v_a_930_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___boxed(lean_object* v_r_935_, lean_object* v_p_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_){
_start:
{
lean_object* v_res_948_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go(v_r_935_, v_p_936_, v_a_937_, v_a_938_, v_a_939_, v_a_940_, v_a_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
v_res_948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_948_, 0, _res.v0);
}
lean_dec(v_a_946_);
lean_dec_ref(v_a_945_);
lean_dec(v_a_944_);
lean_dec_ref(v_a_943_);
lean_dec(v_a_942_);
lean_dec_ref(v_a_941_);
lean_dec(v_a_940_);
lean_dec_ref(v_a_939_);
lean_dec(v_a_938_);
lean_dec(v_a_937_);
return v_res_948_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_pp___redArg(lean_object* v_p_949_, lean_object* v_a_950_, lean_object* v_a_951_){
_start:
{
if (lean_ptr_tag(v_p_949_) == 0)
{
lean_object* v_k_953_; lean_object* v___x_955_; uint8_t v_isShared_956_; uint8_t v_isSharedCheck_963_; 
v_k_953_ = lean_ctor_get(v_p_949_, 0);
v_isSharedCheck_963_ = !lean_is_exclusive(v_p_949_);
if (v_isSharedCheck_963_ == 0)
{
v___x_955_ = v_p_949_;
v_isShared_956_ = v_isSharedCheck_963_;
goto v_resetjp_954_;
}
else
{
lean_inc(v_k_953_);
lean_dec(v_p_949_);
v___x_955_ = lean_box(0);
v_isShared_956_ = v_isSharedCheck_963_;
goto v_resetjp_954_;
}
v_resetjp_954_:
{
lean_object* v___x_957_; lean_object* v___x_959_; 
v___x_957_ = l_Int_repr(v_k_953_);
lean_dec(v_k_953_);
if (v_isShared_956_ == 0)
{
lean_ctor_set_tag(v___x_955_, 3);
lean_ctor_set(v___x_955_, 0, v___x_957_);
v___x_959_ = v___x_955_;
goto v_reusejp_958_;
}
else
{
lean_object* v_reuseFailAlloc_962_; 
v_reuseFailAlloc_962_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_962_, 0, v___x_957_);
v___x_959_ = v_reuseFailAlloc_962_;
goto v_reusejp_958_;
}
v_reusejp_958_:
{
lean_object* v___x_960_; uint8_t v_tag_961_; 
v___x_960_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_960_, 0, v___x_959_);
v_tag_961_ = 0;
struct lean_results_1 _res = {v___x_960_, v_tag_961_};
return _res;
}
}
}
else
{
lean_object* v_k_964_; lean_object* v_v_965_; lean_object* v_p_966_; lean_object* v___x_967_; uint8_t v___x_968_; 
v_k_964_ = lean_ctor_get(v_p_949_, 0);
lean_inc(v_k_964_);
v_v_965_ = lean_ctor_get(v_p_949_, 1);
lean_inc(v_v_965_);
v_p_966_ = lean_ctor_get(v_p_949_, 2);
lean_inc_ref(v_p_966_);
lean_dec_ref_known(v_p_949_, 3);
v___x_967_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__2);
v___x_968_ = lean_int_dec_eq(v_k_964_, v___x_967_);
if (v___x_968_ == 0)
{
lean_object* v___y_969_; uint8_t v___y_970_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(v_v_965_, v_a_950_, v_a_951_);
v___y_969_ = _res.v0;
v___y_970_ = _res.v1;
}
lean_dec(v_v_965_);
if (v___y_970_ == 0)
{
lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; 
v___x_971_ = l_Int_repr(v_k_964_);
lean_dec(v_k_964_);
v___x_972_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_972_, 0, v___x_971_);
v___x_973_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_973_, 0, v___x_972_);
v___x_974_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__4);
v___x_975_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_975_, 0, v___x_973_);
lean_ctor_set(v___x_975_, 1, v___x_974_);
v___x_976_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v___y_969_);
v___x_977_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_977_, 0, v___x_975_);
lean_ctor_set(v___x_977_, 1, v___x_976_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg(v___x_977_, v_p_966_, v_a_950_, v_a_951_);
}
else
{
uint8_t v_tag_980_; 
lean_dec_ref(v_p_966_);
lean_dec(v_k_964_);
v_tag_980_ = 1;
struct lean_results_1 _res = {v___y_969_, v_tag_980_};
return _res;
}
}
else
{
lean_object* v___y_981_; uint8_t v___y_982_; 
lean_dec(v_k_964_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(v_v_965_, v_a_950_, v_a_951_);
v___y_981_ = _res.v0;
v___y_982_ = _res.v1;
}
lean_dec(v_v_965_);
if (v___y_982_ == 0)
{
lean_object* v___x_983_; 
v___x_983_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v___y_981_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg(v___x_983_, v_p_966_, v_a_950_, v_a_951_);
}
else
{
uint8_t v_tag_986_; 
lean_dec_ref(v_p_966_);
v_tag_986_ = 1;
struct lean_results_1 _res = {v___y_981_, v_tag_986_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_pp___redArg___boxed(lean_object* v_p_987_, lean_object* v_a_988_, lean_object* v_a_989_, lean_object* v_a_990_){
_start:
{
lean_object* v_res_991_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_pp___redArg(v_p_987_, v_a_988_, v_a_989_);
v_res_991_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_991_, 0, _res.v0);
}
lean_dec_ref(v_a_989_);
lean_dec(v_a_988_);
return v_res_991_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_pp(lean_object* v_p_992_, lean_object* v_a_993_, lean_object* v_a_994_, lean_object* v_a_995_, lean_object* v_a_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_){
_start:
{
return l_Int_Internal_Linear_Poly_pp___redArg(v_p_992_, v_a_993_, v_a_1001_);
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_pp___boxed(lean_object* v_p_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_){
_start:
{
lean_object* v_res_1018_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_pp(v_p_1006_, v_a_1007_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_, v_a_1016_);
v_res_1018_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1018_, 0, _res.v0);
}
lean_dec(v_a_1016_);
lean_dec_ref(v_a_1015_);
lean_dec(v_a_1014_);
lean_dec_ref(v_a_1013_);
lean_dec(v_a_1012_);
lean_dec_ref(v_a_1011_);
lean_dec(v_a_1010_);
lean_dec_ref(v_a_1009_);
lean_dec(v_a_1008_);
lean_dec(v_a_1007_);
return v_res_1018_;
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg___lam__0(lean_object* v_a_1019_, lean_object* v___x_1020_, lean_object* v_x_1021_){
_start:
{
lean_object* v_size_1022_; uint8_t v___x_1023_; 
v_size_1022_ = lean_ctor_get(v_a_1019_, 2);
v___x_1023_ = lean_nat_dec_lt(v_x_1021_, v_size_1022_);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; 
v___x_1024_ = l_outOfBounds___redArg(v___x_1020_);
return v___x_1024_;
}
else
{
lean_object* v___x_1025_; 
v___x_1025_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1020_, v_a_1019_, v_x_1021_);
return v___x_1025_;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg___lam__0___boxed(lean_object* v_a_1026_, lean_object* v___x_1027_, lean_object* v_x_1028_){
_start:
{
lean_object* v_res_1029_; 
v_res_1029_ = l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg___lam__0(v_a_1026_, v___x_1027_, v_x_1028_);
lean_dec(v_x_1028_);
lean_dec_ref(v___x_1027_);
lean_dec_ref(v_a_1026_);
return v_res_1029_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg(lean_object* v_p_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_){
_start:
{
lean_object* v___x_1034_; lean_object* v___y_1035_; uint8_t v___y_1036_; 
v___x_1034_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getVars___redArg(v_a_1031_, v_a_1032_);
v___y_1035_ = _res.v0;
v___y_1036_ = _res.v1;
}
if (v___y_1036_ == 0)
{
lean_object* v___f_1037_; 
v___f_1037_ = lean_alloc_closure((void*)(l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1037_, 0, v___y_1035_);
lean_closure_set(v___f_1037_, 1, v___x_1034_);
return l_Int_Internal_Linear_Poly_denoteExpr___redArg(v___f_1037_, v_p_1030_);
}
else
{
uint8_t v_tag_1040_; 
lean_dec_ref(v_p_1030_);
v_tag_1040_ = 1;
struct lean_results_1 _res = {v___y_1035_, v_tag_1040_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg___boxed(lean_object* v_p_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_){
_start:
{
lean_object* v_res_1045_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg(v_p_1041_, v_a_1042_, v_a_1043_);
v_res_1045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1045_, 0, _res.v0);
}
lean_dec_ref(v_a_1043_);
lean_dec(v_a_1042_);
return v_res_1045_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_denoteExpr_x27(lean_object* v_p_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_){
_start:
{
return l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg(v_p_1046_, v_a_1047_, v_a_1055_);
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_denoteExpr_x27___boxed(lean_object* v_p_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_){
_start:
{
lean_object* v_res_1072_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_denoteExpr_x27(v_p_1060_, v_a_1061_, v_a_1062_, v_a_1063_, v_a_1064_, v_a_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_, v_a_1070_);
v_res_1072_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1072_, 0, _res.v0);
}
lean_dec(v_a_1070_);
lean_dec_ref(v_a_1069_);
lean_dec(v_a_1068_);
lean_dec_ref(v_a_1067_);
lean_dec(v_a_1066_);
lean_dec_ref(v_a_1065_);
lean_dec(v_a_1064_);
lean_dec_ref(v_a_1063_);
lean_dec(v_a_1062_);
lean_dec(v_a_1061_);
return v_res_1072_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_markStored___redArg(lean_object* v_c_1073_, lean_object* v_a_1074_){
_start:
{
lean_object* v_depth_x3f_1076_; 
v_depth_x3f_1076_ = lean_ctor_get(v_c_1073_, 2);
if (!lean_is_scalar(v_depth_x3f_1076_))
{
uint8_t v_tag_1092_; 
v_tag_1092_ = 0;
struct lean_results_1 _res = {v_c_1073_, v_tag_1092_};
return _res;
}
else
{
lean_object* v_p_1077_; lean_object* v_h_1078_; lean_object* v___x_1080_; uint8_t v_isShared_1081_; uint8_t v_isSharedCheck_1090_; 
v_p_1077_ = lean_ctor_get(v_c_1073_, 0);
v_h_1078_ = lean_ctor_get(v_c_1073_, 1);
v_isSharedCheck_1090_ = !lean_is_exclusive(v_c_1073_);
if (v_isSharedCheck_1090_ == 0)
{
lean_object* v_unused_1091_; 
v_unused_1091_ = lean_ctor_get(v_c_1073_, 2);
lean_dec(v_unused_1091_);
v___x_1080_ = v_c_1073_;
v_isShared_1081_ = v_isSharedCheck_1090_;
goto v_resetjp_1079_;
}
else
{
lean_inc(v_h_1078_);
lean_inc(v_p_1077_);
lean_dec(v_c_1073_);
v___x_1080_ = lean_box(0);
v_isShared_1081_ = v_isSharedCheck_1090_;
goto v_resetjp_1079_;
}
v_resetjp_1079_:
{
lean_object* v___y_1082_; uint8_t v___y_1083_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGoalStackDepth___redArg(v_a_1074_);
v___y_1082_ = _res.v0;
v___y_1083_ = _res.v1;
}
if (v___y_1083_ == 0)
{
lean_object* v___x_1084_; lean_object* v___x_1086_; 
v___x_1084_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1084_, 0, v___y_1082_);
if (v_isShared_1081_ == 0)
{
lean_ctor_set(v___x_1080_, 2, v___x_1084_);
v___x_1086_ = v___x_1080_;
goto v_reusejp_1085_;
}
else
{
lean_object* v_reuseFailAlloc_1088_; 
v_reuseFailAlloc_1088_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1088_, 0, v_p_1077_);
lean_ctor_set(v_reuseFailAlloc_1088_, 1, v_h_1078_);
lean_ctor_set(v_reuseFailAlloc_1088_, 2, v___x_1084_);
v___x_1086_ = v_reuseFailAlloc_1088_;
goto v_reusejp_1085_;
}
v_reusejp_1085_:
{
uint8_t v_tag_1087_; 
v_tag_1087_ = 0;
struct lean_results_1 _res = {v___x_1086_, v_tag_1087_};
return _res;
}
}
else
{
uint8_t v_tag_1089_; 
lean_del_object(v___x_1080_);
lean_dec_ref(v_h_1078_);
lean_dec_ref(v_p_1077_);
v_tag_1089_ = 1;
struct lean_results_1 _res = {v___y_1082_, v_tag_1089_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_markStored___redArg___boxed(lean_object* v_c_1093_, lean_object* v_a_1094_, lean_object* v_a_1095_){
_start:
{
lean_object* v_res_1096_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_markStored___redArg(v_c_1093_, v_a_1094_);
v_res_1096_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1096_, 0, _res.v0);
}
lean_dec(v_a_1094_);
return v_res_1096_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_markStored(lean_object* v_c_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_markStored___redArg(v_c_1097_, v_a_1098_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_markStored___boxed(lean_object* v_c_1111_, lean_object* v_a_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_, lean_object* v_a_1121_, lean_object* v_a_1122_){
_start:
{
lean_object* v_res_1123_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_markStored(v_c_1111_, v_a_1112_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_, v_a_1117_, v_a_1118_, v_a_1119_, v_a_1120_, v_a_1121_);
v_res_1123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1123_, 0, _res.v0);
}
lean_dec(v_a_1121_);
lean_dec_ref(v_a_1120_);
lean_dec(v_a_1119_);
lean_dec_ref(v_a_1118_);
lean_dec(v_a_1117_);
lean_dec_ref(v_a_1116_);
lean_dec(v_a_1115_);
lean_dec_ref(v_a_1114_);
lean_dec(v_a_1113_);
lean_dec(v_a_1112_);
return v_res_1123_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_markStored___redArg(lean_object* v_c_1124_, lean_object* v_a_1125_){
_start:
{
lean_object* v_depth_x3f_1127_; 
v_depth_x3f_1127_ = lean_ctor_get(v_c_1124_, 3);
if (!lean_is_scalar(v_depth_x3f_1127_))
{
uint8_t v_tag_1144_; 
v_tag_1144_ = 0;
struct lean_results_1 _res = {v_c_1124_, v_tag_1144_};
return _res;
}
else
{
lean_object* v_d_1128_; lean_object* v_p_1129_; lean_object* v_h_1130_; lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1142_; 
v_d_1128_ = lean_ctor_get(v_c_1124_, 0);
v_p_1129_ = lean_ctor_get(v_c_1124_, 1);
v_h_1130_ = lean_ctor_get(v_c_1124_, 2);
v_isSharedCheck_1142_ = !lean_is_exclusive(v_c_1124_);
if (v_isSharedCheck_1142_ == 0)
{
lean_object* v_unused_1143_; 
v_unused_1143_ = lean_ctor_get(v_c_1124_, 3);
lean_dec(v_unused_1143_);
v___x_1132_ = v_c_1124_;
v_isShared_1133_ = v_isSharedCheck_1142_;
goto v_resetjp_1131_;
}
else
{
lean_inc(v_h_1130_);
lean_inc(v_p_1129_);
lean_inc(v_d_1128_);
lean_dec(v_c_1124_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1142_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
lean_object* v___y_1134_; uint8_t v___y_1135_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGoalStackDepth___redArg(v_a_1125_);
v___y_1134_ = _res.v0;
v___y_1135_ = _res.v1;
}
if (v___y_1135_ == 0)
{
lean_object* v___x_1136_; lean_object* v___x_1138_; 
v___x_1136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1136_, 0, v___y_1134_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 3, v___x_1136_);
v___x_1138_ = v___x_1132_;
goto v_reusejp_1137_;
}
else
{
lean_object* v_reuseFailAlloc_1140_; 
v_reuseFailAlloc_1140_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1140_, 0, v_d_1128_);
lean_ctor_set(v_reuseFailAlloc_1140_, 1, v_p_1129_);
lean_ctor_set(v_reuseFailAlloc_1140_, 2, v_h_1130_);
lean_ctor_set(v_reuseFailAlloc_1140_, 3, v___x_1136_);
v___x_1138_ = v_reuseFailAlloc_1140_;
goto v_reusejp_1137_;
}
v_reusejp_1137_:
{
uint8_t v_tag_1139_; 
v_tag_1139_ = 0;
struct lean_results_1 _res = {v___x_1138_, v_tag_1139_};
return _res;
}
}
else
{
uint8_t v_tag_1141_; 
lean_del_object(v___x_1132_);
lean_dec_ref(v_h_1130_);
lean_dec_ref(v_p_1129_);
lean_dec(v_d_1128_);
v_tag_1141_ = 1;
struct lean_results_1 _res = {v___y_1134_, v_tag_1141_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_markStored___redArg___boxed(lean_object* v_c_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_){
_start:
{
lean_object* v_res_1148_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_markStored___redArg(v_c_1145_, v_a_1146_);
v_res_1148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1148_, 0, _res.v0);
}
lean_dec(v_a_1146_);
return v_res_1148_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_markStored(lean_object* v_c_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_markStored___redArg(v_c_1149_, v_a_1150_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_markStored___boxed(lean_object* v_c_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_){
_start:
{
lean_object* v_res_1175_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_markStored(v_c_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_, v_a_1172_, v_a_1173_);
v_res_1175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1175_, 0, _res.v0);
}
lean_dec(v_a_1173_);
lean_dec_ref(v_a_1172_);
lean_dec(v_a_1171_);
lean_dec_ref(v_a_1170_);
lean_dec(v_a_1169_);
lean_dec_ref(v_a_1168_);
lean_dec(v_a_1167_);
lean_dec_ref(v_a_1166_);
lean_dec(v_a_1165_);
lean_dec(v_a_1164_);
return v_res_1175_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_markStored___redArg(lean_object* v_c_1176_, lean_object* v_a_1177_){
_start:
{
lean_object* v_depth_x3f_1179_; 
v_depth_x3f_1179_ = lean_ctor_get(v_c_1176_, 2);
if (!lean_is_scalar(v_depth_x3f_1179_))
{
uint8_t v_tag_1195_; 
v_tag_1195_ = 0;
struct lean_results_1 _res = {v_c_1176_, v_tag_1195_};
return _res;
}
else
{
lean_object* v_p_1180_; lean_object* v_h_1181_; lean_object* v___x_1183_; uint8_t v_isShared_1184_; uint8_t v_isSharedCheck_1193_; 
v_p_1180_ = lean_ctor_get(v_c_1176_, 0);
v_h_1181_ = lean_ctor_get(v_c_1176_, 1);
v_isSharedCheck_1193_ = !lean_is_exclusive(v_c_1176_);
if (v_isSharedCheck_1193_ == 0)
{
lean_object* v_unused_1194_; 
v_unused_1194_ = lean_ctor_get(v_c_1176_, 2);
lean_dec(v_unused_1194_);
v___x_1183_ = v_c_1176_;
v_isShared_1184_ = v_isSharedCheck_1193_;
goto v_resetjp_1182_;
}
else
{
lean_inc(v_h_1181_);
lean_inc(v_p_1180_);
lean_dec(v_c_1176_);
v___x_1183_ = lean_box(0);
v_isShared_1184_ = v_isSharedCheck_1193_;
goto v_resetjp_1182_;
}
v_resetjp_1182_:
{
lean_object* v___y_1185_; uint8_t v___y_1186_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGoalStackDepth___redArg(v_a_1177_);
v___y_1185_ = _res.v0;
v___y_1186_ = _res.v1;
}
if (v___y_1186_ == 0)
{
lean_object* v___x_1187_; lean_object* v___x_1189_; 
v___x_1187_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1187_, 0, v___y_1185_);
if (v_isShared_1184_ == 0)
{
lean_ctor_set(v___x_1183_, 2, v___x_1187_);
v___x_1189_ = v___x_1183_;
goto v_reusejp_1188_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1191_, 0, v_p_1180_);
lean_ctor_set(v_reuseFailAlloc_1191_, 1, v_h_1181_);
lean_ctor_set(v_reuseFailAlloc_1191_, 2, v___x_1187_);
v___x_1189_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1188_;
}
v_reusejp_1188_:
{
uint8_t v_tag_1190_; 
v_tag_1190_ = 0;
struct lean_results_1 _res = {v___x_1189_, v_tag_1190_};
return _res;
}
}
else
{
uint8_t v_tag_1192_; 
lean_del_object(v___x_1183_);
lean_dec_ref(v_h_1181_);
lean_dec_ref(v_p_1180_);
v_tag_1192_ = 1;
struct lean_results_1 _res = {v___y_1185_, v_tag_1192_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_markStored___redArg___boxed(lean_object* v_c_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_){
_start:
{
lean_object* v_res_1199_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_markStored___redArg(v_c_1196_, v_a_1197_);
v_res_1199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1199_, 0, _res.v0);
}
lean_dec(v_a_1197_);
return v_res_1199_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_markStored(lean_object* v_c_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_markStored___redArg(v_c_1200_, v_a_1201_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_markStored___boxed(lean_object* v_c_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_, lean_object* v_a_1219_, lean_object* v_a_1220_, lean_object* v_a_1221_, lean_object* v_a_1222_, lean_object* v_a_1223_, lean_object* v_a_1224_, lean_object* v_a_1225_){
_start:
{
lean_object* v_res_1226_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_markStored(v_c_1214_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_, v_a_1219_, v_a_1220_, v_a_1221_, v_a_1222_, v_a_1223_, v_a_1224_);
v_res_1226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1226_, 0, _res.v0);
}
lean_dec(v_a_1224_);
lean_dec_ref(v_a_1223_);
lean_dec(v_a_1222_);
lean_dec_ref(v_a_1221_);
lean_dec(v_a_1220_);
lean_dec_ref(v_a_1219_);
lean_dec(v_a_1218_);
lean_dec_ref(v_a_1217_);
lean_dec(v_a_1216_);
lean_dec(v_a_1215_);
return v_res_1226_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_markStored___redArg(lean_object* v_c_1227_, lean_object* v_a_1228_){
_start:
{
lean_object* v_depth_x3f_1230_; 
v_depth_x3f_1230_ = lean_ctor_get(v_c_1227_, 2);
if (!lean_is_scalar(v_depth_x3f_1230_))
{
uint8_t v_tag_1246_; 
v_tag_1246_ = 0;
struct lean_results_1 _res = {v_c_1227_, v_tag_1246_};
return _res;
}
else
{
lean_object* v_p_1231_; lean_object* v_h_1232_; lean_object* v___x_1234_; uint8_t v_isShared_1235_; uint8_t v_isSharedCheck_1244_; 
v_p_1231_ = lean_ctor_get(v_c_1227_, 0);
v_h_1232_ = lean_ctor_get(v_c_1227_, 1);
v_isSharedCheck_1244_ = !lean_is_exclusive(v_c_1227_);
if (v_isSharedCheck_1244_ == 0)
{
lean_object* v_unused_1245_; 
v_unused_1245_ = lean_ctor_get(v_c_1227_, 2);
lean_dec(v_unused_1245_);
v___x_1234_ = v_c_1227_;
v_isShared_1235_ = v_isSharedCheck_1244_;
goto v_resetjp_1233_;
}
else
{
lean_inc(v_h_1232_);
lean_inc(v_p_1231_);
lean_dec(v_c_1227_);
v___x_1234_ = lean_box(0);
v_isShared_1235_ = v_isSharedCheck_1244_;
goto v_resetjp_1233_;
}
v_resetjp_1233_:
{
lean_object* v___y_1236_; uint8_t v___y_1237_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGoalStackDepth___redArg(v_a_1228_);
v___y_1236_ = _res.v0;
v___y_1237_ = _res.v1;
}
if (v___y_1237_ == 0)
{
lean_object* v___x_1238_; lean_object* v___x_1240_; 
v___x_1238_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1238_, 0, v___y_1236_);
if (v_isShared_1235_ == 0)
{
lean_ctor_set(v___x_1234_, 2, v___x_1238_);
v___x_1240_ = v___x_1234_;
goto v_reusejp_1239_;
}
else
{
lean_object* v_reuseFailAlloc_1242_; 
v_reuseFailAlloc_1242_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1242_, 0, v_p_1231_);
lean_ctor_set(v_reuseFailAlloc_1242_, 1, v_h_1232_);
lean_ctor_set(v_reuseFailAlloc_1242_, 2, v___x_1238_);
v___x_1240_ = v_reuseFailAlloc_1242_;
goto v_reusejp_1239_;
}
v_reusejp_1239_:
{
uint8_t v_tag_1241_; 
v_tag_1241_ = 0;
struct lean_results_1 _res = {v___x_1240_, v_tag_1241_};
return _res;
}
}
else
{
uint8_t v_tag_1243_; 
lean_del_object(v___x_1234_);
lean_dec_ref(v_h_1232_);
lean_dec_ref(v_p_1231_);
v_tag_1243_ = 1;
struct lean_results_1 _res = {v___y_1236_, v_tag_1243_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_markStored___redArg___boxed(lean_object* v_c_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_){
_start:
{
lean_object* v_res_1250_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_markStored___redArg(v_c_1247_, v_a_1248_);
v_res_1250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1250_, 0, _res.v0);
}
lean_dec(v_a_1248_);
return v_res_1250_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_markStored(lean_object* v_c_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_, lean_object* v_a_1257_, lean_object* v_a_1258_, lean_object* v_a_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_markStored___redArg(v_c_1251_, v_a_1252_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_markStored___boxed(lean_object* v_c_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_){
_start:
{
lean_object* v_res_1277_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_markStored(v_c_1265_, v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_, v_a_1270_, v_a_1271_, v_a_1272_, v_a_1273_, v_a_1274_, v_a_1275_);
v_res_1277_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1277_, 0, _res.v0);
}
lean_dec(v_a_1275_);
lean_dec_ref(v_a_1274_);
lean_dec(v_a_1273_);
lean_dec_ref(v_a_1272_);
lean_dec(v_a_1271_);
lean_dec_ref(v_a_1270_);
lean_dec(v_a_1269_);
lean_dec_ref(v_a_1268_);
lean_dec(v_a_1267_);
lean_dec(v_a_1266_);
return v_res_1277_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_isTrivial(lean_object* v_c_1278_){
_start:
{
lean_object* v_p_1279_; 
v_p_1279_ = lean_ctor_get(v_c_1278_, 1);
if (lean_ptr_tag(v_p_1279_) == 0)
{
lean_object* v_d_1280_; lean_object* v_k_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; uint8_t v___x_1284_; 
v_d_1280_ = lean_ctor_get(v_c_1278_, 0);
v_k_1281_ = lean_ctor_get(v_p_1279_, 0);
v___x_1282_ = lean_int_emod(v_k_1281_, v_d_1280_);
v___x_1283_ = lean_obj_once(&l_Int_Internal_Linear_Poly_isZero___closed__0, &l_Int_Internal_Linear_Poly_isZero___closed__0_once, _init_l_Int_Internal_Linear_Poly_isZero___closed__0);
v___x_1284_ = lean_int_dec_eq(v___x_1282_, v___x_1283_);
lean_dec(v___x_1282_);
return v___x_1284_;
}
else
{
lean_object* v_d_1285_; lean_object* v___x_1286_; uint8_t v___x_1287_; 
v_d_1285_ = lean_ctor_get(v_c_1278_, 0);
v___x_1286_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_pp_go___redArg___closed__2);
v___x_1287_ = lean_int_dec_eq(v_d_1285_, v___x_1286_);
return v___x_1287_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_isTrivial___boxed(lean_object* v_c_1288_){
_start:
{
uint8_t v_res_1289_; lean_object* v_r_1290_; 
v_res_1289_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_isTrivial(v_c_1288_);
lean_dec_ref(v_c_1288_);
v_r_1290_ = lean_box(v_res_1289_);
return v_r_1290_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg___closed__1(void){
_start:
{
lean_object* v___x_1292_; lean_object* v___x_1293_; 
v___x_1292_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg___closed__0));
v___x_1293_ = l_Lean_stringToMessageData(v___x_1292_);
return v___x_1293_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg(lean_object* v_c_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_){
_start:
{
lean_object* v_d_1298_; lean_object* v_p_1299_; lean_object* v___y_1300_; uint8_t v___y_1301_; 
v_d_1298_ = lean_ctor_get(v_c_1294_, 0);
lean_inc(v_d_1298_);
v_p_1299_ = lean_ctor_get(v_c_1294_, 1);
lean_inc_ref(v_p_1299_);
lean_dec_ref(v_c_1294_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_pp___redArg(v_p_1299_, v_a_1295_, v_a_1296_);
v___y_1300_ = _res.v0;
v___y_1301_ = _res.v1;
}
if (v___y_1301_ == 0)
{
lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; uint8_t v_tag_1308_; 
v___x_1302_ = l_Int_repr(v_d_1298_);
lean_dec(v_d_1298_);
v___x_1303_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1303_, 0, v___x_1302_);
v___x_1304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1304_, 0, v___x_1303_);
v___x_1305_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg___closed__1);
v___x_1306_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1306_, 0, v___x_1304_);
lean_ctor_set(v___x_1306_, 1, v___x_1305_);
v___x_1307_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1307_, 0, v___x_1306_);
lean_ctor_set(v___x_1307_, 1, v___y_1300_);
v_tag_1308_ = 0;
struct lean_results_1 _res = {v___x_1307_, v_tag_1308_};
return _res;
}
else
{
lean_dec(v_d_1298_);
struct lean_results_1 _res = {v___y_1300_, v___y_1301_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg___boxed(lean_object* v_c_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_){
_start:
{
lean_object* v_res_1313_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg(v_c_1309_, v_a_1310_, v_a_1311_);
v_res_1313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1313_, 0, _res.v0);
}
lean_dec_ref(v_a_1311_);
lean_dec(v_a_1310_);
return v_res_1313_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp(lean_object* v_c_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg(v_c_1314_, v_a_1315_, v_a_1323_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___boxed(lean_object* v_c_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_){
_start:
{
lean_object* v_res_1340_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp(v_c_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_);
v_res_1340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1340_, 0, _res.v0);
}
lean_dec(v_a_1338_);
lean_dec_ref(v_a_1337_);
lean_dec(v_a_1336_);
lean_dec_ref(v_a_1335_);
lean_dec(v_a_1334_);
lean_dec_ref(v_a_1333_);
lean_dec(v_a_1332_);
lean_dec_ref(v_a_1331_);
lean_dec(v_a_1330_);
lean_dec(v_a_1329_);
return v_res_1340_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__3(void){
_start:
{
lean_object* v___x_1346_; lean_object* v___x_1347_; 
v___x_1346_ = lean_unsigned_to_nat(0u);
v___x_1347_ = l_Lean_Level_ofNat(v___x_1346_);
return v___x_1347_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__4(void){
_start:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; 
v___x_1348_ = lean_box(0);
v___x_1349_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__3, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__3_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__3);
v___x_1350_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1350_, 0, v___x_1349_);
lean_ctor_set(v___x_1350_, 1, v___x_1348_);
return v___x_1350_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__5(void){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; 
v___x_1351_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__4, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__4);
v___x_1352_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__2));
v___x_1353_ = l_Lean_Expr_const___override(v___x_1352_, v___x_1351_);
return v___x_1353_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__8(void){
_start:
{
lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; 
v___x_1357_ = lean_box(0);
v___x_1358_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__7));
v___x_1359_ = l_Lean_Expr_const___override(v___x_1358_, v___x_1357_);
return v___x_1359_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__11(void){
_start:
{
lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; 
v___x_1364_ = lean_box(0);
v___x_1365_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__10));
v___x_1366_ = l_Lean_Expr_const___override(v___x_1365_, v___x_1364_);
return v___x_1366_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg(lean_object* v_c_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_){
_start:
{
lean_object* v_d_1371_; lean_object* v_p_1372_; lean_object* v___y_1373_; uint8_t v___y_1374_; 
v_d_1371_ = lean_ctor_get(v_c_1367_, 0);
lean_inc(v_d_1371_);
v_p_1372_ = lean_ctor_get(v_c_1367_, 1);
lean_inc_ref(v_p_1372_);
lean_dec_ref(v_c_1367_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg(v_p_1372_, v_a_1368_, v_a_1369_);
v___y_1373_ = _res.v0;
v___y_1374_ = _res.v1;
}
if (v___y_1374_ == 0)
{
lean_object* v___y_1376_; lean_object* v___x_1379_; uint8_t v___x_1380_; 
v___x_1379_ = lean_obj_once(&l_Int_Internal_Linear_Poly_isZero___closed__0, &l_Int_Internal_Linear_Poly_isZero___closed__0_once, _init_l_Int_Internal_Linear_Poly_isZero___closed__0);
v___x_1380_ = lean_int_dec_le(v___x_1379_, v_d_1371_);
if (v___x_1380_ == 0)
{
lean_object* v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___x_1384_; lean_object* v___x_1385_; lean_object* v___x_1386_; lean_object* v___x_1387_; 
v___x_1381_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__5, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__5_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__5);
v___x_1382_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__8, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__8_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__8);
v___x_1383_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__11, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__11_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___closed__11);
v___x_1384_ = lean_int_neg(v_d_1371_);
lean_dec(v_d_1371_);
v___x_1385_ = l_Int_toNat(v___x_1384_);
lean_dec(v___x_1384_);
v___x_1386_ = l_Lean_instToExprInt_mkNat(v___x_1385_);
v___x_1387_ = l_Lean_mkApp3(v___x_1381_, v___x_1382_, v___x_1383_, v___x_1386_);
v___y_1376_ = v___x_1387_;
goto v___jp_1375_;
}
else
{
lean_object* v___x_1388_; lean_object* v___x_1389_; 
v___x_1388_ = l_Int_toNat(v_d_1371_);
lean_dec(v_d_1371_);
v___x_1389_ = l_Lean_instToExprInt_mkNat(v___x_1388_);
v___y_1376_ = v___x_1389_;
goto v___jp_1375_;
}
v___jp_1375_:
{
lean_object* v___x_1377_; uint8_t v_tag_1378_; 
v___x_1377_ = l_Lean_mkIntDvd(v___y_1376_, v___y_1373_);
v_tag_1378_ = 0;
struct lean_results_1 _res = {v___x_1377_, v_tag_1378_};
return _res;
}
}
else
{
lean_dec(v_d_1371_);
struct lean_results_1 _res = {v___y_1373_, v___y_1374_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg___boxed(lean_object* v_c_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_){
_start:
{
lean_object* v_res_1394_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg(v_c_1390_, v_a_1391_, v_a_1392_);
v_res_1394_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1394_, 0, _res.v0);
}
lean_dec_ref(v_a_1392_);
lean_dec(v_a_1391_);
return v_res_1394_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr(lean_object* v_c_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_, lean_object* v_a_1400_, lean_object* v_a_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___redArg(v_c_1395_, v_a_1396_, v_a_1404_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr___boxed(lean_object* v_c_1409_, lean_object* v_a_1410_, lean_object* v_a_1411_, lean_object* v_a_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_){
_start:
{
lean_object* v_res_1421_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_denoteExpr(v_c_1409_, v_a_1410_, v_a_1411_, v_a_1412_, v_a_1413_, v_a_1414_, v_a_1415_, v_a_1416_, v_a_1417_, v_a_1418_, v_a_1419_);
v_res_1421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1421_, 0, _res.v0);
}
lean_dec(v_a_1419_);
lean_dec_ref(v_a_1418_);
lean_dec(v_a_1417_);
lean_dec_ref(v_a_1416_);
lean_dec(v_a_1415_);
lean_dec_ref(v_a_1414_);
lean_dec(v_a_1413_);
lean_dec_ref(v_a_1412_);
lean_dec(v_a_1411_);
lean_dec(v_a_1410_);
return v_res_1421_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0_spec__0(lean_object* v_msgData_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_){
_start:
{
lean_object* v___x_1428_; lean_object* v_env_1429_; uint8_t v___x_1430_; lean_object* v_env_1431_; lean_object* v___x_1432_; lean_object* v_toCold_1433_; lean_object* v_mctx_1434_; lean_object* v_lctx_1435_; lean_object* v_options_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; uint8_t v_tag_1439_; 
v___x_1428_ = lean_st_ref_get(v___y_1426_);
v_env_1429_ = lean_ctor_get(v___x_1428_, 0);
lean_inc_ref(v_env_1429_);
lean_dec(v___x_1428_);
v___x_1430_ = 0;
v_env_1431_ = l_Lean_Environment_setRecordingDeps(v_env_1429_, v___x_1430_);
v___x_1432_ = lean_st_ref_get(v___y_1424_);
v_toCold_1433_ = lean_ctor_get(v___y_1425_, 0);
v_mctx_1434_ = lean_ctor_get(v___x_1432_, 0);
lean_inc_ref(v_mctx_1434_);
lean_dec(v___x_1432_);
v_lctx_1435_ = lean_ctor_get(v___y_1423_, 2);
v_options_1436_ = lean_ctor_get(v_toCold_1433_, 2);
lean_inc_ref(v_options_1436_);
lean_inc_ref(v_lctx_1435_);
v___x_1437_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1437_, 0, v_env_1431_);
lean_ctor_set(v___x_1437_, 1, v_mctx_1434_);
lean_ctor_set(v___x_1437_, 2, v_lctx_1435_);
lean_ctor_set(v___x_1437_, 3, v_options_1436_);
v___x_1438_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1438_, 0, v___x_1437_);
lean_ctor_set(v___x_1438_, 1, v_msgData_1422_);
v_tag_1439_ = 0;
struct lean_results_1 _res = {v___x_1438_, v_tag_1439_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0_spec__0___boxed(lean_object* v_msgData_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_){
_start:
{
lean_object* v_res_1446_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0_spec__0(v_msgData_1440_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_);
v_res_1446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1446_, 0, _res.v0);
}
lean_dec(v___y_1444_);
lean_dec_ref(v___y_1443_);
lean_dec(v___y_1442_);
lean_dec_ref(v___y_1441_);
return v_res_1446_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0___redArg(lean_object* v_msg_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_){
_start:
{
lean_object* v_ref_1453_; lean_object* v___y_1454_; uint8_t v___y_1455_; lean_object* v___x_1456_; uint8_t v_tag_1457_; 
v_ref_1453_ = lean_ctor_get(v___y_1450_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0_spec__0(v_msg_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
lean_inc(v_ref_1453_);
v___x_1456_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1456_, 0, v_ref_1453_);
lean_ctor_set(v___x_1456_, 1, v___y_1454_);
v_tag_1457_ = 1;
struct lean_results_1 _res = {v___x_1456_, v_tag_1457_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0___redArg___boxed(lean_object* v_msg_1458_, lean_object* v___y_1459_, lean_object* v___y_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_){
_start:
{
lean_object* v_res_1464_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0___redArg(v_msg_1458_, v___y_1459_, v___y_1460_, v___y_1461_, v___y_1462_);
v_res_1464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1464_, 0, _res.v0);
}
lean_dec(v___y_1462_);
lean_dec_ref(v___y_1461_);
lean_dec(v___y_1460_);
lean_dec_ref(v___y_1459_);
return v_res_1464_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__1(void){
_start:
{
lean_object* v___x_1466_; lean_object* v___x_1467_; 
v___x_1466_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__0));
v___x_1467_ = l_Lean_stringToMessageData(v___x_1466_);
return v___x_1467_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__3(void){
_start:
{
lean_object* v___x_1469_; lean_object* v___x_1470_; 
v___x_1469_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__2));
v___x_1470_ = l_Lean_stringToMessageData(v___x_1469_);
return v___x_1470_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg(lean_object* v_c_1471_, lean_object* v_a_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_, lean_object* v_a_1475_, lean_object* v_a_1476_, lean_object* v_a_1477_, lean_object* v_a_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_){
_start:
{
lean_object* v___y_1483_; uint8_t v___y_1484_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg(v_c_1471_, v_a_1472_, v_a_1480_);
v___y_1483_ = _res.v0;
v___y_1484_ = _res.v1;
}
if (v___y_1484_ == 0)
{
lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; 
v___x_1485_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__1);
v___x_1486_ = l_Lean_indentD(v___y_1483_);
v___x_1487_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1487_, 0, v___x_1485_);
lean_ctor_set(v___x_1487_, 1, v___x_1486_);
v___x_1488_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__3, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__3_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__3);
v___x_1489_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1489_, 0, v___x_1487_);
lean_ctor_set(v___x_1489_, 1, v___x_1488_);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0___redArg(v___x_1489_, v_a_1478_, v_a_1479_, v_a_1480_, v_a_1481_);
}
else
{
uint8_t v_tag_1492_; 
v_tag_1492_ = 1;
struct lean_results_1 _res = {v___y_1483_, v_tag_1492_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___boxed(lean_object* v_c_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_, lean_object* v_a_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_){
_start:
{
lean_object* v_res_1505_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg(v_c_1493_, v_a_1494_, v_a_1495_, v_a_1496_, v_a_1497_, v_a_1498_, v_a_1499_, v_a_1500_, v_a_1501_, v_a_1502_, v_a_1503_);
v_res_1505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1505_, 0, _res.v0);
}
lean_dec(v_a_1503_);
lean_dec_ref(v_a_1502_);
lean_dec(v_a_1501_);
lean_dec_ref(v_a_1500_);
lean_dec(v_a_1499_);
lean_dec_ref(v_a_1498_);
lean_dec(v_a_1497_);
lean_dec_ref(v_a_1496_);
lean_dec(v_a_1495_);
lean_dec(v_a_1494_);
return v_res_1505_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected(lean_object* v_00_u03b1_1506_, lean_object* v_c_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg(v_c_1507_, v_a_1508_, v_a_1509_, v_a_1510_, v_a_1511_, v_a_1512_, v_a_1513_, v_a_1514_, v_a_1515_, v_a_1516_, v_a_1517_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___boxed(lean_object* v_00_u03b1_1521_, lean_object* v_c_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_){
_start:
{
lean_object* v_res_1534_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected(v_00_u03b1_1521_, v_c_1522_, v_a_1523_, v_a_1524_, v_a_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_);
v_res_1534_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1534_, 0, _res.v0);
}
lean_dec(v_a_1532_);
lean_dec_ref(v_a_1531_);
lean_dec(v_a_1530_);
lean_dec_ref(v_a_1529_);
lean_dec(v_a_1528_);
lean_dec_ref(v_a_1527_);
lean_dec(v_a_1526_);
lean_dec_ref(v_a_1525_);
lean_dec(v_a_1524_);
lean_dec(v_a_1523_);
return v_res_1534_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0(lean_object* v_00_u03b1_1535_, lean_object* v_msg_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0___redArg(v_msg_1536_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0___boxed(lean_object* v_00_u03b1_1550_, lean_object* v_msg_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_){
_start:
{
lean_object* v_res_1563_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0(v_00_u03b1_1550_, v_msg_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_, v___y_1560_, v___y_1561_);
v_res_1563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1563_, 0, _res.v0);
}
lean_dec(v___y_1561_);
lean_dec_ref(v___y_1560_);
lean_dec(v___y_1559_);
lean_dec_ref(v___y_1558_);
lean_dec(v___y_1557_);
lean_dec_ref(v___y_1556_);
lean_dec(v___y_1555_);
lean_dec_ref(v___y_1554_);
lean_dec(v___y_1553_);
lean_dec(v___y_1552_);
return v_res_1563_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_isTrivial_spec__0(lean_object* v_a_1564_){
_start:
{
lean_object* v___x_1565_; 
v___x_1565_ = lean_nat_to_int(v_a_1564_);
return v___x_1565_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_isTrivial(lean_object* v_c_1566_){
_start:
{
lean_object* v_p_1567_; 
v_p_1567_ = lean_ctor_get(v_c_1566_, 0);
if (lean_ptr_tag(v_p_1567_) == 0)
{
lean_object* v_k_1568_; lean_object* v___x_1569_; uint8_t v___x_1570_; 
v_k_1568_ = lean_ctor_get(v_p_1567_, 0);
v___x_1569_ = lean_obj_once(&l_Int_Internal_Linear_Poly_isZero___closed__0, &l_Int_Internal_Linear_Poly_isZero___closed__0_once, _init_l_Int_Internal_Linear_Poly_isZero___closed__0);
v___x_1570_ = lean_int_dec_eq(v_k_1568_, v___x_1569_);
if (v___x_1570_ == 0)
{
uint8_t v___x_1571_; 
v___x_1571_ = 1;
return v___x_1571_;
}
else
{
uint8_t v___x_1572_; 
v___x_1572_ = 0;
return v___x_1572_;
}
}
else
{
lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; uint8_t v___x_1578_; 
v___x_1573_ = l_Int_Internal_Linear_Poly_getConst(v_p_1567_);
v___x_1574_ = l_Int_Internal_Linear_Poly_gcdCoeffs_x27(v_p_1567_);
v___x_1575_ = lean_nat_to_int(v___x_1574_);
v___x_1576_ = lean_int_emod(v___x_1573_, v___x_1575_);
lean_dec(v___x_1575_);
lean_dec(v___x_1573_);
v___x_1577_ = lean_obj_once(&l_Int_Internal_Linear_Poly_isZero___closed__0, &l_Int_Internal_Linear_Poly_isZero___closed__0_once, _init_l_Int_Internal_Linear_Poly_isZero___closed__0);
v___x_1578_ = lean_int_dec_eq(v___x_1576_, v___x_1577_);
lean_dec(v___x_1576_);
if (v___x_1578_ == 0)
{
uint8_t v___x_1579_; 
v___x_1579_ = 1;
return v___x_1579_;
}
else
{
uint8_t v___x_1580_; 
v___x_1580_ = 0;
return v___x_1580_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_isTrivial___boxed(lean_object* v_c_1581_){
_start:
{
uint8_t v_res_1582_; lean_object* v_r_1583_; 
v_res_1582_ = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_isTrivial(v_c_1581_);
lean_dec_ref(v_c_1581_);
v_r_1583_ = lean_box(v_res_1582_);
return v_r_1583_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg___closed__1(void){
_start:
{
lean_object* v___x_1585_; lean_object* v___x_1586_; 
v___x_1585_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg___closed__0));
v___x_1586_ = l_Lean_stringToMessageData(v___x_1585_);
return v___x_1586_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg(lean_object* v_c_1587_, lean_object* v_a_1588_, lean_object* v_a_1589_){
_start:
{
lean_object* v_p_1591_; lean_object* v___y_1592_; uint8_t v___y_1593_; 
v_p_1591_ = lean_ctor_get(v_c_1587_, 0);
lean_inc_ref(v_p_1591_);
lean_dec_ref(v_c_1587_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_pp___redArg(v_p_1591_, v_a_1588_, v_a_1589_);
v___y_1592_ = _res.v0;
v___y_1593_ = _res.v1;
}
if (v___y_1593_ == 0)
{
lean_object* v___x_1594_; lean_object* v___x_1595_; uint8_t v_tag_1596_; 
v___x_1594_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg___closed__1);
v___x_1595_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1595_, 0, v___y_1592_);
lean_ctor_set(v___x_1595_, 1, v___x_1594_);
v_tag_1596_ = 0;
struct lean_results_1 _res = {v___x_1595_, v_tag_1596_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1592_, v___y_1593_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg___boxed(lean_object* v_c_1597_, lean_object* v_a_1598_, lean_object* v_a_1599_, lean_object* v_a_1600_){
_start:
{
lean_object* v_res_1601_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg(v_c_1597_, v_a_1598_, v_a_1599_);
v_res_1601_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1601_, 0, _res.v0);
}
lean_dec_ref(v_a_1599_);
lean_dec(v_a_1598_);
return v_res_1601_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp(lean_object* v_c_1602_, lean_object* v_a_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg(v_c_1602_, v_a_1603_, v_a_1611_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___boxed(lean_object* v_c_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_){
_start:
{
lean_object* v_res_1628_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp(v_c_1616_, v_a_1617_, v_a_1618_, v_a_1619_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_, v_a_1626_);
v_res_1628_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1628_, 0, _res.v0);
}
lean_dec(v_a_1626_);
lean_dec_ref(v_a_1625_);
lean_dec(v_a_1624_);
lean_dec_ref(v_a_1623_);
lean_dec(v_a_1622_);
lean_dec_ref(v_a_1621_);
lean_dec(v_a_1620_);
lean_dec_ref(v_a_1619_);
lean_dec(v_a_1618_);
lean_dec(v_a_1617_);
return v_res_1628_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_throwUnexpected___redArg(lean_object* v_c_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_, lean_object* v_a_1632_, lean_object* v_a_1633_, lean_object* v_a_1634_){
_start:
{
lean_object* v___y_1636_; uint8_t v___y_1637_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg(v_c_1629_, v_a_1630_, v_a_1633_);
v___y_1636_ = _res.v0;
v___y_1637_ = _res.v1;
}
if (v___y_1637_ == 0)
{
lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; 
v___x_1638_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__1);
v___x_1639_ = l_Lean_indentD(v___y_1636_);
v___x_1640_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1640_, 0, v___x_1638_);
lean_ctor_set(v___x_1640_, 1, v___x_1639_);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0___redArg(v___x_1640_, v_a_1631_, v_a_1632_, v_a_1633_, v_a_1634_);
}
else
{
uint8_t v_tag_1643_; 
v_tag_1643_ = 1;
struct lean_results_1 _res = {v___y_1636_, v_tag_1643_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_throwUnexpected___redArg___boxed(lean_object* v_c_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_){
_start:
{
lean_object* v_res_1651_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_throwUnexpected___redArg(v_c_1644_, v_a_1645_, v_a_1646_, v_a_1647_, v_a_1648_, v_a_1649_);
v_res_1651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1651_, 0, _res.v0);
}
lean_dec(v_a_1649_);
lean_dec_ref(v_a_1648_);
lean_dec(v_a_1647_);
lean_dec_ref(v_a_1646_);
lean_dec(v_a_1645_);
return v_res_1651_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_throwUnexpected(lean_object* v_00_u03b1_1652_, lean_object* v_c_1653_, lean_object* v_a_1654_, lean_object* v_a_1655_, lean_object* v_a_1656_, lean_object* v_a_1657_, lean_object* v_a_1658_, lean_object* v_a_1659_, lean_object* v_a_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_, lean_object* v_a_1663_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_throwUnexpected___redArg(v_c_1653_, v_a_1654_, v_a_1660_, v_a_1661_, v_a_1662_, v_a_1663_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_throwUnexpected___boxed(lean_object* v_00_u03b1_1667_, lean_object* v_c_1668_, lean_object* v_a_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_, lean_object* v_a_1677_, lean_object* v_a_1678_, lean_object* v_a_1679_){
_start:
{
lean_object* v_res_1680_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_throwUnexpected(v_00_u03b1_1667_, v_c_1668_, v_a_1669_, v_a_1670_, v_a_1671_, v_a_1672_, v_a_1673_, v_a_1674_, v_a_1675_, v_a_1676_, v_a_1677_, v_a_1678_);
v_res_1680_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1680_, 0, _res.v0);
}
lean_dec(v_a_1678_);
lean_dec_ref(v_a_1677_);
lean_dec(v_a_1676_);
lean_dec_ref(v_a_1675_);
lean_dec(v_a_1674_);
lean_dec_ref(v_a_1673_);
lean_dec(v_a_1672_);
lean_dec_ref(v_a_1671_);
lean_dec(v_a_1670_);
lean_dec(v_a_1669_);
return v_res_1680_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg___closed__0(void){
_start:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; 
v___x_1681_ = lean_obj_once(&l_Int_Internal_Linear_Poly_isZero___closed__0, &l_Int_Internal_Linear_Poly_isZero___closed__0_once, _init_l_Int_Internal_Linear_Poly_isZero___closed__0);
v___x_1682_ = l_Lean_mkIntLit(v___x_1681_);
return v___x_1682_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg(lean_object* v_c_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_){
_start:
{
lean_object* v_p_1687_; lean_object* v___y_1688_; uint8_t v___y_1689_; 
v_p_1687_ = lean_ctor_get(v_c_1683_, 0);
lean_inc_ref(v_p_1687_);
lean_dec_ref(v_c_1683_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg(v_p_1687_, v_a_1684_, v_a_1685_);
v___y_1688_ = _res.v0;
v___y_1689_ = _res.v1;
}
if (v___y_1689_ == 0)
{
lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; uint8_t v_tag_1693_; 
v___x_1690_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg___closed__0);
v___x_1691_ = l_Lean_mkIntEq(v___y_1688_, v___x_1690_);
v___x_1692_ = l_Lean_mkNot(v___x_1691_);
v_tag_1693_ = 0;
struct lean_results_1 _res = {v___x_1692_, v_tag_1693_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1688_, v___y_1689_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg___boxed(lean_object* v_c_1694_, lean_object* v_a_1695_, lean_object* v_a_1696_, lean_object* v_a_1697_){
_start:
{
lean_object* v_res_1698_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg(v_c_1694_, v_a_1695_, v_a_1696_);
v_res_1698_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1698_, 0, _res.v0);
}
lean_dec_ref(v_a_1696_);
lean_dec(v_a_1695_);
return v_res_1698_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr(lean_object* v_c_1699_, lean_object* v_a_1700_, lean_object* v_a_1701_, lean_object* v_a_1702_, lean_object* v_a_1703_, lean_object* v_a_1704_, lean_object* v_a_1705_, lean_object* v_a_1706_, lean_object* v_a_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg(v_c_1699_, v_a_1700_, v_a_1708_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___boxed(lean_object* v_c_1713_, lean_object* v_a_1714_, lean_object* v_a_1715_, lean_object* v_a_1716_, lean_object* v_a_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_){
_start:
{
lean_object* v_res_1725_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr(v_c_1713_, v_a_1714_, v_a_1715_, v_a_1716_, v_a_1717_, v_a_1718_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_);
v_res_1725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1725_, 0, _res.v0);
}
lean_dec(v_a_1723_);
lean_dec_ref(v_a_1722_);
lean_dec(v_a_1721_);
lean_dec_ref(v_a_1720_);
lean_dec(v_a_1719_);
lean_dec_ref(v_a_1718_);
lean_dec(v_a_1717_);
lean_dec_ref(v_a_1716_);
lean_dec(v_a_1715_);
lean_dec(v_a_1714_);
return v_res_1725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_assert___boxed(lean_object* v_c_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_, lean_object* v_a_1744_, lean_object* v_a_1745_, lean_object* v_a_1746_, lean_object* v_a_1747_, lean_object* v_a_1748_, lean_object* v_a_00___x40___internal___hyg_1749_){
_start:
{
lean_object* v_res_1750_; 
v_res_1750_ = lean_grind_cutsat_assert_le(v_c_1738_, v_a_1739_, v_a_1740_, v_a_1741_, v_a_1742_, v_a_1743_, v_a_1744_, v_a_1745_, v_a_1746_, v_a_1747_, v_a_1748_);
lean_dec(v_a_1748_);
lean_dec_ref(v_a_1747_);
lean_dec(v_a_1746_);
lean_dec_ref(v_a_1745_);
lean_dec(v_a_1744_);
lean_dec_ref(v_a_1743_);
lean_dec(v_a_1742_);
lean_dec_ref(v_a_1741_);
lean_dec(v_a_1740_);
lean_dec(v_a_1739_);
return v_res_1750_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_isTrivial(lean_object* v_c_1751_){
_start:
{
lean_object* v_p_1752_; 
v_p_1752_ = lean_ctor_get(v_c_1751_, 0);
if (lean_ptr_tag(v_p_1752_) == 0)
{
lean_object* v_k_1753_; lean_object* v___x_1754_; uint8_t v___x_1755_; 
v_k_1753_ = lean_ctor_get(v_p_1752_, 0);
v___x_1754_ = lean_obj_once(&l_Int_Internal_Linear_Poly_isZero___closed__0, &l_Int_Internal_Linear_Poly_isZero___closed__0_once, _init_l_Int_Internal_Linear_Poly_isZero___closed__0);
v___x_1755_ = lean_int_dec_le(v_k_1753_, v___x_1754_);
return v___x_1755_;
}
else
{
uint8_t v___x_1756_; 
v___x_1756_ = 0;
return v___x_1756_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_isTrivial___boxed(lean_object* v_c_1757_){
_start:
{
uint8_t v_res_1758_; lean_object* v_r_1759_; 
v_res_1758_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_isTrivial(v_c_1757_);
lean_dec_ref(v_c_1757_);
v_r_1759_ = lean_box(v_res_1758_);
return v_r_1759_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg___closed__1(void){
_start:
{
lean_object* v___x_1761_; lean_object* v___x_1762_; 
v___x_1761_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg___closed__0));
v___x_1762_ = l_Lean_stringToMessageData(v___x_1761_);
return v___x_1762_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(lean_object* v_c_1763_, lean_object* v_a_1764_, lean_object* v_a_1765_){
_start:
{
lean_object* v_p_1767_; lean_object* v___y_1768_; uint8_t v___y_1769_; 
v_p_1767_ = lean_ctor_get(v_c_1763_, 0);
lean_inc_ref(v_p_1767_);
lean_dec_ref(v_c_1763_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_pp___redArg(v_p_1767_, v_a_1764_, v_a_1765_);
v___y_1768_ = _res.v0;
v___y_1769_ = _res.v1;
}
if (v___y_1769_ == 0)
{
lean_object* v___x_1770_; lean_object* v___x_1771_; uint8_t v_tag_1772_; 
v___x_1770_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg___closed__1);
v___x_1771_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1771_, 0, v___y_1768_);
lean_ctor_set(v___x_1771_, 1, v___x_1770_);
v_tag_1772_ = 0;
struct lean_results_1 _res = {v___x_1771_, v_tag_1772_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1768_, v___y_1769_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg___boxed(lean_object* v_c_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_){
_start:
{
lean_object* v_res_1777_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(v_c_1773_, v_a_1774_, v_a_1775_);
v_res_1777_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1777_, 0, _res.v0);
}
lean_dec_ref(v_a_1775_);
lean_dec(v_a_1774_);
return v_res_1777_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp(lean_object* v_c_1778_, lean_object* v_a_1779_, lean_object* v_a_1780_, lean_object* v_a_1781_, lean_object* v_a_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(v_c_1778_, v_a_1779_, v_a_1787_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___boxed(lean_object* v_c_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_){
_start:
{
lean_object* v_res_1804_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp(v_c_1792_, v_a_1793_, v_a_1794_, v_a_1795_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_, v_a_1802_);
v_res_1804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1804_, 0, _res.v0);
}
lean_dec(v_a_1802_);
lean_dec_ref(v_a_1801_);
lean_dec(v_a_1800_);
lean_dec_ref(v_a_1799_);
lean_dec(v_a_1798_);
lean_dec_ref(v_a_1797_);
lean_dec(v_a_1796_);
lean_dec_ref(v_a_1795_);
lean_dec(v_a_1794_);
lean_dec(v_a_1793_);
return v_res_1804_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_denoteExpr___redArg(lean_object* v_c_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_){
_start:
{
lean_object* v_p_1809_; lean_object* v___y_1810_; uint8_t v___y_1811_; 
v_p_1809_ = lean_ctor_get(v_c_1805_, 0);
lean_inc_ref(v_p_1809_);
lean_dec_ref(v_c_1805_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg(v_p_1809_, v_a_1806_, v_a_1807_);
v___y_1810_ = _res.v0;
v___y_1811_ = _res.v1;
}
if (v___y_1811_ == 0)
{
lean_object* v___x_1812_; lean_object* v___x_1813_; uint8_t v_tag_1814_; 
v___x_1812_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg___closed__0);
v___x_1813_ = l_Lean_mkIntLE(v___y_1810_, v___x_1812_);
v_tag_1814_ = 0;
struct lean_results_1 _res = {v___x_1813_, v_tag_1814_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1810_, v___y_1811_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_denoteExpr___redArg___boxed(lean_object* v_c_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_){
_start:
{
lean_object* v_res_1819_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_denoteExpr___redArg(v_c_1815_, v_a_1816_, v_a_1817_);
v_res_1819_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1819_, 0, _res.v0);
}
lean_dec_ref(v_a_1817_);
lean_dec(v_a_1816_);
return v_res_1819_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_denoteExpr(lean_object* v_c_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_, lean_object* v_a_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_denoteExpr___redArg(v_c_1820_, v_a_1821_, v_a_1829_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_denoteExpr___boxed(lean_object* v_c_1834_, lean_object* v_a_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_, lean_object* v_a_1843_, lean_object* v_a_1844_, lean_object* v_a_1845_){
_start:
{
lean_object* v_res_1846_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_denoteExpr(v_c_1834_, v_a_1835_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_, v_a_1841_, v_a_1842_, v_a_1843_, v_a_1844_);
v_res_1846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1846_, 0, _res.v0);
}
lean_dec(v_a_1844_);
lean_dec_ref(v_a_1843_);
lean_dec(v_a_1842_);
lean_dec_ref(v_a_1841_);
lean_dec(v_a_1840_);
lean_dec_ref(v_a_1839_);
lean_dec(v_a_1838_);
lean_dec_ref(v_a_1837_);
lean_dec(v_a_1836_);
lean_dec(v_a_1835_);
return v_res_1846_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected___redArg(lean_object* v_c_1847_, lean_object* v_a_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_, lean_object* v_a_1851_, lean_object* v_a_1852_){
_start:
{
lean_object* v___y_1854_; uint8_t v___y_1855_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(v_c_1847_, v_a_1848_, v_a_1851_);
v___y_1854_ = _res.v0;
v___y_1855_ = _res.v1;
}
if (v___y_1855_ == 0)
{
lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; 
v___x_1856_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__1);
v___x_1857_ = l_Lean_indentD(v___y_1854_);
v___x_1858_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1858_, 0, v___x_1856_);
lean_ctor_set(v___x_1858_, 1, v___x_1857_);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0___redArg(v___x_1858_, v_a_1849_, v_a_1850_, v_a_1851_, v_a_1852_);
}
else
{
uint8_t v_tag_1861_; 
v_tag_1861_ = 1;
struct lean_results_1 _res = {v___y_1854_, v_tag_1861_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected___redArg___boxed(lean_object* v_c_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_){
_start:
{
lean_object* v_res_1869_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected___redArg(v_c_1862_, v_a_1863_, v_a_1864_, v_a_1865_, v_a_1866_, v_a_1867_);
v_res_1869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1869_, 0, _res.v0);
}
lean_dec(v_a_1867_);
lean_dec_ref(v_a_1866_);
lean_dec(v_a_1865_);
lean_dec_ref(v_a_1864_);
lean_dec(v_a_1863_);
return v_res_1869_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected(lean_object* v_00_u03b1_1870_, lean_object* v_c_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_, lean_object* v_a_1878_, lean_object* v_a_1879_, lean_object* v_a_1880_, lean_object* v_a_1881_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected___redArg(v_c_1871_, v_a_1872_, v_a_1878_, v_a_1879_, v_a_1880_, v_a_1881_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected___boxed(lean_object* v_00_u03b1_1885_, lean_object* v_c_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_, lean_object* v_a_1895_, lean_object* v_a_1896_, lean_object* v_a_1897_){
_start:
{
lean_object* v_res_1898_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_throwUnexpected(v_00_u03b1_1885_, v_c_1886_, v_a_1887_, v_a_1888_, v_a_1889_, v_a_1890_, v_a_1891_, v_a_1892_, v_a_1893_, v_a_1894_, v_a_1895_, v_a_1896_);
v_res_1898_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1898_, 0, _res.v0);
}
lean_dec(v_a_1896_);
lean_dec_ref(v_a_1895_);
lean_dec(v_a_1894_);
lean_dec_ref(v_a_1893_);
lean_dec(v_a_1892_);
lean_dec_ref(v_a_1891_);
lean_dec(v_a_1890_);
lean_dec_ref(v_a_1889_);
lean_dec(v_a_1888_);
lean_dec(v_a_1887_);
return v_res_1898_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_isTrivial(lean_object* v_c_1899_){
_start:
{
lean_object* v_p_1900_; 
v_p_1900_ = lean_ctor_get(v_c_1899_, 0);
if (lean_ptr_tag(v_p_1900_) == 0)
{
lean_object* v_k_1901_; lean_object* v___x_1902_; uint8_t v___x_1903_; 
v_k_1901_ = lean_ctor_get(v_p_1900_, 0);
v___x_1902_ = lean_obj_once(&l_Int_Internal_Linear_Poly_isZero___closed__0, &l_Int_Internal_Linear_Poly_isZero___closed__0_once, _init_l_Int_Internal_Linear_Poly_isZero___closed__0);
v___x_1903_ = lean_int_dec_eq(v_k_1901_, v___x_1902_);
return v___x_1903_;
}
else
{
uint8_t v___x_1904_; 
v___x_1904_ = 0;
return v___x_1904_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_isTrivial___boxed(lean_object* v_c_1905_){
_start:
{
uint8_t v_res_1906_; lean_object* v_r_1907_; 
v_res_1906_ = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_isTrivial(v_c_1905_);
lean_dec_ref(v_c_1905_);
v_r_1907_ = lean_box(v_res_1906_);
return v_r_1907_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg___closed__1(void){
_start:
{
lean_object* v___x_1909_; lean_object* v___x_1910_; 
v___x_1909_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg___closed__0));
v___x_1910_ = l_Lean_stringToMessageData(v___x_1909_);
return v___x_1910_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg(lean_object* v_c_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_){
_start:
{
lean_object* v_p_1915_; lean_object* v___y_1916_; uint8_t v___y_1917_; 
v_p_1915_ = lean_ctor_get(v_c_1911_, 0);
lean_inc_ref(v_p_1915_);
lean_dec_ref(v_c_1911_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_pp___redArg(v_p_1915_, v_a_1912_, v_a_1913_);
v___y_1916_ = _res.v0;
v___y_1917_ = _res.v1;
}
if (v___y_1917_ == 0)
{
lean_object* v___x_1918_; lean_object* v___x_1919_; uint8_t v_tag_1920_; 
v___x_1918_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg___closed__1);
v___x_1919_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1919_, 0, v___y_1916_);
lean_ctor_set(v___x_1919_, 1, v___x_1918_);
v_tag_1920_ = 0;
struct lean_results_1 _res = {v___x_1919_, v_tag_1920_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1916_, v___y_1917_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg___boxed(lean_object* v_c_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_, lean_object* v_a_1924_){
_start:
{
lean_object* v_res_1925_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg(v_c_1921_, v_a_1922_, v_a_1923_);
v_res_1925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1925_, 0, _res.v0);
}
lean_dec_ref(v_a_1923_);
lean_dec(v_a_1922_);
return v_res_1925_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp(lean_object* v_c_1926_, lean_object* v_a_1927_, lean_object* v_a_1928_, lean_object* v_a_1929_, lean_object* v_a_1930_, lean_object* v_a_1931_, lean_object* v_a_1932_, lean_object* v_a_1933_, lean_object* v_a_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg(v_c_1926_, v_a_1927_, v_a_1935_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___boxed(lean_object* v_c_1940_, lean_object* v_a_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_, lean_object* v_a_1949_, lean_object* v_a_1950_, lean_object* v_a_1951_){
_start:
{
lean_object* v_res_1952_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp(v_c_1940_, v_a_1941_, v_a_1942_, v_a_1943_, v_a_1944_, v_a_1945_, v_a_1946_, v_a_1947_, v_a_1948_, v_a_1949_, v_a_1950_);
v_res_1952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1952_, 0, _res.v0);
}
lean_dec(v_a_1950_);
lean_dec_ref(v_a_1949_);
lean_dec(v_a_1948_);
lean_dec_ref(v_a_1947_);
lean_dec(v_a_1946_);
lean_dec_ref(v_a_1945_);
lean_dec(v_a_1944_);
lean_dec_ref(v_a_1943_);
lean_dec(v_a_1942_);
lean_dec(v_a_1941_);
return v_res_1952_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_denoteExpr___redArg(lean_object* v_c_1953_, lean_object* v_a_1954_, lean_object* v_a_1955_){
_start:
{
lean_object* v_p_1957_; lean_object* v___y_1958_; uint8_t v___y_1959_; 
v_p_1957_ = lean_ctor_get(v_c_1953_, 0);
lean_inc_ref(v_p_1957_);
lean_dec_ref(v_c_1953_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_denoteExpr_x27___redArg(v_p_1957_, v_a_1954_, v_a_1955_);
v___y_1958_ = _res.v0;
v___y_1959_ = _res.v1;
}
if (v___y_1959_ == 0)
{
lean_object* v___x_1960_; lean_object* v___x_1961_; uint8_t v_tag_1962_; 
v___x_1960_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_denoteExpr___redArg___closed__0);
v___x_1961_ = l_Lean_mkIntEq(v___y_1958_, v___x_1960_);
v_tag_1962_ = 0;
struct lean_results_1 _res = {v___x_1961_, v_tag_1962_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1958_, v___y_1959_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_denoteExpr___redArg___boxed(lean_object* v_c_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_){
_start:
{
lean_object* v_res_1967_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_denoteExpr___redArg(v_c_1963_, v_a_1964_, v_a_1965_);
v_res_1967_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1967_, 0, _res.v0);
}
lean_dec_ref(v_a_1965_);
lean_dec(v_a_1964_);
return v_res_1967_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_denoteExpr(lean_object* v_c_1968_, lean_object* v_a_1969_, lean_object* v_a_1970_, lean_object* v_a_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_denoteExpr___redArg(v_c_1968_, v_a_1969_, v_a_1977_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_denoteExpr___boxed(lean_object* v_c_1982_, lean_object* v_a_1983_, lean_object* v_a_1984_, lean_object* v_a_1985_, lean_object* v_a_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_){
_start:
{
lean_object* v_res_1994_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_denoteExpr(v_c_1982_, v_a_1983_, v_a_1984_, v_a_1985_, v_a_1986_, v_a_1987_, v_a_1988_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_);
v_res_1994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1994_, 0, _res.v0);
}
lean_dec(v_a_1992_);
lean_dec_ref(v_a_1991_);
lean_dec(v_a_1990_);
lean_dec_ref(v_a_1989_);
lean_dec(v_a_1988_);
lean_dec_ref(v_a_1987_);
lean_dec(v_a_1986_);
lean_dec_ref(v_a_1985_);
lean_dec(v_a_1984_);
lean_dec(v_a_1983_);
return v_res_1994_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_throwUnexpected___redArg(lean_object* v_c_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_, lean_object* v_a_1998_, lean_object* v_a_1999_, lean_object* v_a_2000_){
_start:
{
lean_object* v___y_2002_; uint8_t v___y_2003_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg(v_c_1995_, v_a_1996_, v_a_1999_);
v___y_2002_ = _res.v0;
v___y_2003_ = _res.v1;
}
if (v___y_2003_ == 0)
{
lean_object* v___x_2004_; lean_object* v___x_2005_; lean_object* v___x_2006_; 
v___x_2004_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected___redArg___closed__1);
v___x_2005_ = l_Lean_indentD(v___y_2002_);
v___x_2006_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2006_, 0, v___x_2004_);
lean_ctor_set(v___x_2006_, 1, v___x_2005_);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0___redArg(v___x_2006_, v_a_1997_, v_a_1998_, v_a_1999_, v_a_2000_);
}
else
{
uint8_t v_tag_2009_; 
v_tag_2009_ = 1;
struct lean_results_1 _res = {v___y_2002_, v_tag_2009_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_throwUnexpected___redArg___boxed(lean_object* v_c_2010_, lean_object* v_a_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_){
_start:
{
lean_object* v_res_2017_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_throwUnexpected___redArg(v_c_2010_, v_a_2011_, v_a_2012_, v_a_2013_, v_a_2014_, v_a_2015_);
v_res_2017_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2017_, 0, _res.v0);
}
lean_dec(v_a_2015_);
lean_dec_ref(v_a_2014_);
lean_dec(v_a_2013_);
lean_dec_ref(v_a_2012_);
lean_dec(v_a_2011_);
return v_res_2017_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_throwUnexpected(lean_object* v_00_u03b1_2018_, lean_object* v_c_2019_, lean_object* v_a_2020_, lean_object* v_a_2021_, lean_object* v_a_2022_, lean_object* v_a_2023_, lean_object* v_a_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_throwUnexpected___redArg(v_c_2019_, v_a_2020_, v_a_2026_, v_a_2027_, v_a_2028_, v_a_2029_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_throwUnexpected___boxed(lean_object* v_00_u03b1_2033_, lean_object* v_c_2034_, lean_object* v_a_2035_, lean_object* v_a_2036_, lean_object* v_a_2037_, lean_object* v_a_2038_, lean_object* v_a_2039_, lean_object* v_a_2040_, lean_object* v_a_2041_, lean_object* v_a_2042_, lean_object* v_a_2043_, lean_object* v_a_2044_, lean_object* v_a_2045_){
_start:
{
lean_object* v_res_2046_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_throwUnexpected(v_00_u03b1_2033_, v_c_2034_, v_a_2035_, v_a_2036_, v_a_2037_, v_a_2038_, v_a_2039_, v_a_2040_, v_a_2041_, v_a_2042_, v_a_2043_, v_a_2044_);
v_res_2046_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2046_, 0, _res.v0);
}
lean_dec(v_a_2044_);
lean_dec_ref(v_a_2043_);
lean_dec(v_a_2042_);
lean_dec_ref(v_a_2041_);
lean_dec(v_a_2040_);
lean_dec_ref(v_a_2039_);
lean_dec(v_a_2038_);
lean_dec_ref(v_a_2037_);
lean_dec(v_a_2036_);
lean_dec(v_a_2035_);
return v_res_2046_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getOccursOf___redArg(lean_object* v_x_2047_, lean_object* v_a_2048_, lean_object* v_a_2049_){
_start:
{
lean_object* v___y_2051_; uint8_t v___y_2052_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_2048_, v_a_2049_);
v___y_2051_ = _res.v0;
v___y_2052_ = _res.v1;
}
if (v___y_2052_ == 0)
{
lean_object* v_occurs_2053_; lean_object* v_size_2054_; lean_object* v___x_2055_; uint8_t v___x_2056_; 
v_occurs_2053_ = lean_ctor_get(v___y_2051_, 12);
lean_inc_ref(v_occurs_2053_);
lean_dec(v___y_2051_);
v_size_2054_ = lean_ctor_get(v_occurs_2053_, 2);
v___x_2055_ = lean_box(1);
v___x_2056_ = lean_nat_dec_lt(v_x_2047_, v_size_2054_);
if (v___x_2056_ == 0)
{
lean_object* v___x_2057_; uint8_t v_tag_2058_; 
lean_dec_ref(v_occurs_2053_);
v___x_2057_ = l_outOfBounds___redArg(v___x_2055_);
v_tag_2058_ = 0;
struct lean_results_1 _res = {v___x_2057_, v_tag_2058_};
return _res;
}
else
{
lean_object* v___x_2059_; uint8_t v_tag_2060_; 
v___x_2059_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2055_, v_occurs_2053_, v_x_2047_);
lean_dec_ref(v_occurs_2053_);
v_tag_2060_ = 0;
struct lean_results_1 _res = {v___x_2059_, v_tag_2060_};
return _res;
}
}
else
{
uint8_t v_tag_2061_; 
v_tag_2061_ = 1;
struct lean_results_1 _res = {v___y_2051_, v_tag_2061_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getOccursOf___redArg___boxed(lean_object* v_x_2062_, lean_object* v_a_2063_, lean_object* v_a_2064_, lean_object* v_a_2065_){
_start:
{
lean_object* v_res_2066_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getOccursOf___redArg(v_x_2062_, v_a_2063_, v_a_2064_);
v_res_2066_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2066_, 0, _res.v0);
}
lean_dec_ref(v_a_2064_);
lean_dec(v_a_2063_);
lean_dec(v_x_2062_);
return v_res_2066_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getOccursOf(lean_object* v_x_2067_, lean_object* v_a_2068_, lean_object* v_a_2069_, lean_object* v_a_2070_, lean_object* v_a_2071_, lean_object* v_a_2072_, lean_object* v_a_2073_, lean_object* v_a_2074_, lean_object* v_a_2075_, lean_object* v_a_2076_, lean_object* v_a_2077_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_getOccursOf___redArg(v_x_2067_, v_a_2068_, v_a_2076_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_getOccursOf___boxed(lean_object* v_x_2081_, lean_object* v_a_2082_, lean_object* v_a_2083_, lean_object* v_a_2084_, lean_object* v_a_2085_, lean_object* v_a_2086_, lean_object* v_a_2087_, lean_object* v_a_2088_, lean_object* v_a_2089_, lean_object* v_a_2090_, lean_object* v_a_2091_, lean_object* v_a_2092_){
_start:
{
lean_object* v_res_2093_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getOccursOf(v_x_2081_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_, v_a_2086_, v_a_2087_, v_a_2088_, v_a_2089_, v_a_2090_, v_a_2091_);
v_res_2093_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2093_, 0, _res.v0);
}
lean_dec(v_a_2091_);
lean_dec_ref(v_a_2090_);
lean_dec(v_a_2089_);
lean_dec_ref(v_a_2088_);
lean_dec(v_a_2087_);
lean_dec_ref(v_a_2086_);
lean_dec(v_a_2085_);
lean_dec_ref(v_a_2084_);
lean_dec(v_a_2083_);
lean_dec(v_a_2082_);
lean_dec(v_x_2081_);
return v_res_2093_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__1___redArg(lean_object* v_k_2094_, lean_object* v_v_2095_, lean_object* v_t_2096_){
_start:
{
if (!lean_is_scalar(v_t_2096_))
{
lean_object* v_size_2097_; lean_object* v_k_2098_; lean_object* v_v_2099_; lean_object* v_l_2100_; lean_object* v_r_2101_; lean_object* v___x_2103_; uint8_t v_isShared_2104_; uint8_t v_isSharedCheck_2364_; 
v_size_2097_ = lean_ctor_get(v_t_2096_, 0);
v_k_2098_ = lean_ctor_get(v_t_2096_, 1);
v_v_2099_ = lean_ctor_get(v_t_2096_, 2);
v_l_2100_ = lean_ctor_get(v_t_2096_, 3);
v_r_2101_ = lean_ctor_get(v_t_2096_, 4);
v_isSharedCheck_2364_ = !lean_is_exclusive(v_t_2096_);
if (v_isSharedCheck_2364_ == 0)
{
v___x_2103_ = v_t_2096_;
v_isShared_2104_ = v_isSharedCheck_2364_;
goto v_resetjp_2102_;
}
else
{
lean_inc(v_r_2101_);
lean_inc(v_l_2100_);
lean_inc(v_v_2099_);
lean_inc(v_k_2098_);
lean_inc(v_size_2097_);
lean_dec(v_t_2096_);
v___x_2103_ = lean_box(0);
v_isShared_2104_ = v_isSharedCheck_2364_;
goto v_resetjp_2102_;
}
v_resetjp_2102_:
{
uint8_t v___x_2105_; 
v___x_2105_ = lean_nat_dec_lt(v_k_2094_, v_k_2098_);
if (v___x_2105_ == 0)
{
uint8_t v___x_2106_; 
v___x_2106_ = lean_nat_dec_eq(v_k_2094_, v_k_2098_);
if (v___x_2106_ == 0)
{
lean_object* v_impl_2107_; lean_object* v___x_2108_; 
lean_dec(v_size_2097_);
v_impl_2107_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__1___redArg(v_k_2094_, v_v_2095_, v_r_2101_);
v___x_2108_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_2100_))
{
lean_object* v_size_2109_; lean_object* v_size_2110_; lean_object* v_k_2111_; lean_object* v_v_2112_; lean_object* v_l_2113_; lean_object* v_r_2114_; lean_object* v___x_2115_; lean_object* v___x_2116_; uint8_t v___x_2117_; 
v_size_2109_ = lean_ctor_get(v_l_2100_, 0);
v_size_2110_ = lean_ctor_get(v_impl_2107_, 0);
v_k_2111_ = lean_ctor_get(v_impl_2107_, 1);
v_v_2112_ = lean_ctor_get(v_impl_2107_, 2);
v_l_2113_ = lean_ctor_get(v_impl_2107_, 3);
lean_inc(v_l_2113_);
v_r_2114_ = lean_ctor_get(v_impl_2107_, 4);
v___x_2115_ = lean_unsigned_to_nat(3u);
v___x_2116_ = lean_nat_mul(v___x_2115_, v_size_2109_);
v___x_2117_ = lean_nat_dec_lt(v___x_2116_, v_size_2110_);
lean_dec(v___x_2116_);
if (v___x_2117_ == 0)
{
lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2121_; 
lean_dec(v_l_2113_);
v___x_2118_ = lean_nat_add(v___x_2108_, v_size_2109_);
v___x_2119_ = lean_nat_add(v___x_2118_, v_size_2110_);
lean_dec(v___x_2118_);
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 4, v_impl_2107_);
lean_ctor_set(v___x_2103_, 0, v___x_2119_);
v___x_2121_ = v___x_2103_;
goto v_reusejp_2120_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v___x_2119_);
lean_ctor_set(v_reuseFailAlloc_2122_, 1, v_k_2098_);
lean_ctor_set(v_reuseFailAlloc_2122_, 2, v_v_2099_);
lean_ctor_set(v_reuseFailAlloc_2122_, 3, v_l_2100_);
lean_ctor_set(v_reuseFailAlloc_2122_, 4, v_impl_2107_);
v___x_2121_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2120_;
}
v_reusejp_2120_:
{
return v___x_2121_;
}
}
else
{
lean_object* v___x_2124_; uint8_t v_isShared_2125_; uint8_t v_isSharedCheck_2177_; 
lean_inc(v_r_2114_);
lean_inc(v_v_2112_);
lean_inc(v_k_2111_);
lean_inc(v_size_2110_);
v_isSharedCheck_2177_ = !lean_is_exclusive(v_impl_2107_);
if (v_isSharedCheck_2177_ == 0)
{
lean_object* v_unused_2178_; lean_object* v_unused_2179_; lean_object* v_unused_2180_; lean_object* v_unused_2181_; lean_object* v_unused_2182_; 
v_unused_2178_ = lean_ctor_get(v_impl_2107_, 4);
lean_dec(v_unused_2178_);
v_unused_2179_ = lean_ctor_get(v_impl_2107_, 3);
lean_dec(v_unused_2179_);
v_unused_2180_ = lean_ctor_get(v_impl_2107_, 2);
lean_dec(v_unused_2180_);
v_unused_2181_ = lean_ctor_get(v_impl_2107_, 1);
lean_dec(v_unused_2181_);
v_unused_2182_ = lean_ctor_get(v_impl_2107_, 0);
lean_dec(v_unused_2182_);
v___x_2124_ = v_impl_2107_;
v_isShared_2125_ = v_isSharedCheck_2177_;
goto v_resetjp_2123_;
}
else
{
lean_dec(v_impl_2107_);
v___x_2124_ = lean_box(0);
v_isShared_2125_ = v_isSharedCheck_2177_;
goto v_resetjp_2123_;
}
v_resetjp_2123_:
{
lean_object* v_size_2126_; lean_object* v_k_2127_; lean_object* v_v_2128_; lean_object* v_l_2129_; lean_object* v_r_2130_; lean_object* v_size_2131_; lean_object* v___x_2132_; lean_object* v___x_2133_; uint8_t v___x_2134_; 
v_size_2126_ = lean_ctor_get(v_l_2113_, 0);
v_k_2127_ = lean_ctor_get(v_l_2113_, 1);
v_v_2128_ = lean_ctor_get(v_l_2113_, 2);
v_l_2129_ = lean_ctor_get(v_l_2113_, 3);
v_r_2130_ = lean_ctor_get(v_l_2113_, 4);
v_size_2131_ = lean_ctor_get(v_r_2114_, 0);
v___x_2132_ = lean_unsigned_to_nat(2u);
v___x_2133_ = lean_nat_mul(v___x_2132_, v_size_2131_);
v___x_2134_ = lean_nat_dec_lt(v_size_2126_, v___x_2133_);
lean_dec(v___x_2133_);
if (v___x_2134_ == 0)
{
lean_object* v___x_2136_; uint8_t v_isShared_2137_; uint8_t v_isSharedCheck_2162_; 
lean_inc(v_r_2130_);
lean_inc(v_l_2129_);
lean_inc(v_v_2128_);
lean_inc(v_k_2127_);
v_isSharedCheck_2162_ = !lean_is_exclusive(v_l_2113_);
if (v_isSharedCheck_2162_ == 0)
{
lean_object* v_unused_2163_; lean_object* v_unused_2164_; lean_object* v_unused_2165_; lean_object* v_unused_2166_; lean_object* v_unused_2167_; 
v_unused_2163_ = lean_ctor_get(v_l_2113_, 4);
lean_dec(v_unused_2163_);
v_unused_2164_ = lean_ctor_get(v_l_2113_, 3);
lean_dec(v_unused_2164_);
v_unused_2165_ = lean_ctor_get(v_l_2113_, 2);
lean_dec(v_unused_2165_);
v_unused_2166_ = lean_ctor_get(v_l_2113_, 1);
lean_dec(v_unused_2166_);
v_unused_2167_ = lean_ctor_get(v_l_2113_, 0);
lean_dec(v_unused_2167_);
v___x_2136_ = v_l_2113_;
v_isShared_2137_ = v_isSharedCheck_2162_;
goto v_resetjp_2135_;
}
else
{
lean_dec(v_l_2113_);
v___x_2136_ = lean_box(0);
v_isShared_2137_ = v_isSharedCheck_2162_;
goto v_resetjp_2135_;
}
v_resetjp_2135_:
{
lean_object* v___x_2138_; lean_object* v___x_2139_; lean_object* v___y_2141_; lean_object* v___y_2142_; lean_object* v___y_2143_; lean_object* v___y_2152_; 
v___x_2138_ = lean_nat_add(v___x_2108_, v_size_2109_);
v___x_2139_ = lean_nat_add(v___x_2138_, v_size_2110_);
lean_dec(v_size_2110_);
if (!lean_is_scalar(v_l_2129_))
{
lean_object* v_size_2160_; 
v_size_2160_ = lean_ctor_get(v_l_2129_, 0);
lean_inc(v_size_2160_);
v___y_2152_ = v_size_2160_;
goto v___jp_2151_;
}
else
{
lean_object* v___x_2161_; 
v___x_2161_ = lean_unsigned_to_nat(0u);
v___y_2152_ = v___x_2161_;
goto v___jp_2151_;
}
v___jp_2140_:
{
lean_object* v___x_2144_; lean_object* v___x_2146_; 
v___x_2144_ = lean_nat_add(v___y_2142_, v___y_2143_);
lean_dec(v___y_2143_);
lean_dec(v___y_2142_);
if (v_isShared_2137_ == 0)
{
lean_ctor_set(v___x_2136_, 4, v_r_2114_);
lean_ctor_set(v___x_2136_, 3, v_r_2130_);
lean_ctor_set(v___x_2136_, 2, v_v_2112_);
lean_ctor_set(v___x_2136_, 1, v_k_2111_);
lean_ctor_set(v___x_2136_, 0, v___x_2144_);
v___x_2146_ = v___x_2136_;
goto v_reusejp_2145_;
}
else
{
lean_object* v_reuseFailAlloc_2150_; 
v_reuseFailAlloc_2150_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2150_, 0, v___x_2144_);
lean_ctor_set(v_reuseFailAlloc_2150_, 1, v_k_2111_);
lean_ctor_set(v_reuseFailAlloc_2150_, 2, v_v_2112_);
lean_ctor_set(v_reuseFailAlloc_2150_, 3, v_r_2130_);
lean_ctor_set(v_reuseFailAlloc_2150_, 4, v_r_2114_);
v___x_2146_ = v_reuseFailAlloc_2150_;
goto v_reusejp_2145_;
}
v_reusejp_2145_:
{
lean_object* v___x_2148_; 
if (v_isShared_2125_ == 0)
{
lean_ctor_set(v___x_2124_, 4, v___x_2146_);
lean_ctor_set(v___x_2124_, 3, v___y_2141_);
lean_ctor_set(v___x_2124_, 2, v_v_2128_);
lean_ctor_set(v___x_2124_, 1, v_k_2127_);
lean_ctor_set(v___x_2124_, 0, v___x_2139_);
v___x_2148_ = v___x_2124_;
goto v_reusejp_2147_;
}
else
{
lean_object* v_reuseFailAlloc_2149_; 
v_reuseFailAlloc_2149_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2149_, 0, v___x_2139_);
lean_ctor_set(v_reuseFailAlloc_2149_, 1, v_k_2127_);
lean_ctor_set(v_reuseFailAlloc_2149_, 2, v_v_2128_);
lean_ctor_set(v_reuseFailAlloc_2149_, 3, v___y_2141_);
lean_ctor_set(v_reuseFailAlloc_2149_, 4, v___x_2146_);
v___x_2148_ = v_reuseFailAlloc_2149_;
goto v_reusejp_2147_;
}
v_reusejp_2147_:
{
return v___x_2148_;
}
}
}
v___jp_2151_:
{
lean_object* v___x_2153_; lean_object* v___x_2155_; 
v___x_2153_ = lean_nat_add(v___x_2138_, v___y_2152_);
lean_dec(v___y_2152_);
lean_dec(v___x_2138_);
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 4, v_l_2129_);
lean_ctor_set(v___x_2103_, 0, v___x_2153_);
v___x_2155_ = v___x_2103_;
goto v_reusejp_2154_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v___x_2153_);
lean_ctor_set(v_reuseFailAlloc_2159_, 1, v_k_2098_);
lean_ctor_set(v_reuseFailAlloc_2159_, 2, v_v_2099_);
lean_ctor_set(v_reuseFailAlloc_2159_, 3, v_l_2100_);
lean_ctor_set(v_reuseFailAlloc_2159_, 4, v_l_2129_);
v___x_2155_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2154_;
}
v_reusejp_2154_:
{
lean_object* v___x_2156_; 
v___x_2156_ = lean_nat_add(v___x_2108_, v_size_2131_);
if (!lean_is_scalar(v_r_2130_))
{
lean_object* v_size_2157_; 
v_size_2157_ = lean_ctor_get(v_r_2130_, 0);
lean_inc(v_size_2157_);
v___y_2141_ = v___x_2155_;
v___y_2142_ = v___x_2156_;
v___y_2143_ = v_size_2157_;
goto v___jp_2140_;
}
else
{
lean_object* v___x_2158_; 
v___x_2158_ = lean_unsigned_to_nat(0u);
v___y_2141_ = v___x_2155_;
v___y_2142_ = v___x_2156_;
v___y_2143_ = v___x_2158_;
goto v___jp_2140_;
}
}
}
}
}
else
{
lean_object* v___x_2168_; lean_object* v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2172_; 
v___x_2168_ = lean_nat_add(v___x_2108_, v_size_2109_);
v___x_2169_ = lean_nat_add(v___x_2168_, v_size_2110_);
lean_dec(v_size_2110_);
v___x_2170_ = lean_nat_add(v___x_2168_, v_size_2126_);
lean_dec(v___x_2168_);
if (v_isShared_2125_ == 0)
{
lean_ctor_set(v___x_2124_, 4, v_l_2113_);
lean_ctor_set(v___x_2124_, 3, v_l_2100_);
lean_ctor_set(v___x_2124_, 2, v_v_2099_);
lean_ctor_set(v___x_2124_, 1, v_k_2098_);
lean_ctor_set(v___x_2124_, 0, v___x_2170_);
v___x_2172_ = v___x_2124_;
goto v_reusejp_2171_;
}
else
{
lean_object* v_reuseFailAlloc_2176_; 
v_reuseFailAlloc_2176_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2176_, 0, v___x_2170_);
lean_ctor_set(v_reuseFailAlloc_2176_, 1, v_k_2098_);
lean_ctor_set(v_reuseFailAlloc_2176_, 2, v_v_2099_);
lean_ctor_set(v_reuseFailAlloc_2176_, 3, v_l_2100_);
lean_ctor_set(v_reuseFailAlloc_2176_, 4, v_l_2113_);
v___x_2172_ = v_reuseFailAlloc_2176_;
goto v_reusejp_2171_;
}
v_reusejp_2171_:
{
lean_object* v___x_2174_; 
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 4, v_r_2114_);
lean_ctor_set(v___x_2103_, 3, v___x_2172_);
lean_ctor_set(v___x_2103_, 2, v_v_2112_);
lean_ctor_set(v___x_2103_, 1, v_k_2111_);
lean_ctor_set(v___x_2103_, 0, v___x_2169_);
v___x_2174_ = v___x_2103_;
goto v_reusejp_2173_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v___x_2169_);
lean_ctor_set(v_reuseFailAlloc_2175_, 1, v_k_2111_);
lean_ctor_set(v_reuseFailAlloc_2175_, 2, v_v_2112_);
lean_ctor_set(v_reuseFailAlloc_2175_, 3, v___x_2172_);
lean_ctor_set(v_reuseFailAlloc_2175_, 4, v_r_2114_);
v___x_2174_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2173_;
}
v_reusejp_2173_:
{
return v___x_2174_;
}
}
}
}
}
}
else
{
lean_object* v_l_2183_; 
v_l_2183_ = lean_ctor_get(v_impl_2107_, 3);
lean_inc(v_l_2183_);
if (!lean_is_scalar(v_l_2183_))
{
lean_object* v_r_2184_; lean_object* v_k_2185_; lean_object* v_v_2186_; lean_object* v___x_2188_; uint8_t v_isShared_2189_; uint8_t v_isSharedCheck_2209_; 
v_r_2184_ = lean_ctor_get(v_impl_2107_, 4);
v_k_2185_ = lean_ctor_get(v_impl_2107_, 1);
v_v_2186_ = lean_ctor_get(v_impl_2107_, 2);
v_isSharedCheck_2209_ = !lean_is_exclusive(v_impl_2107_);
if (v_isSharedCheck_2209_ == 0)
{
lean_object* v_unused_2210_; lean_object* v_unused_2211_; 
v_unused_2210_ = lean_ctor_get(v_impl_2107_, 3);
lean_dec(v_unused_2210_);
v_unused_2211_ = lean_ctor_get(v_impl_2107_, 0);
lean_dec(v_unused_2211_);
v___x_2188_ = v_impl_2107_;
v_isShared_2189_ = v_isSharedCheck_2209_;
goto v_resetjp_2187_;
}
else
{
lean_inc(v_r_2184_);
lean_inc(v_v_2186_);
lean_inc(v_k_2185_);
lean_dec(v_impl_2107_);
v___x_2188_ = lean_box(0);
v_isShared_2189_ = v_isSharedCheck_2209_;
goto v_resetjp_2187_;
}
v_resetjp_2187_:
{
lean_object* v_k_2190_; lean_object* v_v_2191_; lean_object* v___x_2193_; uint8_t v_isShared_2194_; uint8_t v_isSharedCheck_2205_; 
v_k_2190_ = lean_ctor_get(v_l_2183_, 1);
v_v_2191_ = lean_ctor_get(v_l_2183_, 2);
v_isSharedCheck_2205_ = !lean_is_exclusive(v_l_2183_);
if (v_isSharedCheck_2205_ == 0)
{
lean_object* v_unused_2206_; lean_object* v_unused_2207_; lean_object* v_unused_2208_; 
v_unused_2206_ = lean_ctor_get(v_l_2183_, 4);
lean_dec(v_unused_2206_);
v_unused_2207_ = lean_ctor_get(v_l_2183_, 3);
lean_dec(v_unused_2207_);
v_unused_2208_ = lean_ctor_get(v_l_2183_, 0);
lean_dec(v_unused_2208_);
v___x_2193_ = v_l_2183_;
v_isShared_2194_ = v_isSharedCheck_2205_;
goto v_resetjp_2192_;
}
else
{
lean_inc(v_v_2191_);
lean_inc(v_k_2190_);
lean_dec(v_l_2183_);
v___x_2193_ = lean_box(0);
v_isShared_2194_ = v_isSharedCheck_2205_;
goto v_resetjp_2192_;
}
v_resetjp_2192_:
{
lean_object* v___x_2195_; lean_object* v___x_2197_; 
v___x_2195_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_2184_, 2);
if (v_isShared_2194_ == 0)
{
lean_ctor_set(v___x_2193_, 4, v_r_2184_);
lean_ctor_set(v___x_2193_, 3, v_r_2184_);
lean_ctor_set(v___x_2193_, 2, v_v_2099_);
lean_ctor_set(v___x_2193_, 1, v_k_2098_);
lean_ctor_set(v___x_2193_, 0, v___x_2108_);
v___x_2197_ = v___x_2193_;
goto v_reusejp_2196_;
}
else
{
lean_object* v_reuseFailAlloc_2204_; 
v_reuseFailAlloc_2204_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2204_, 0, v___x_2108_);
lean_ctor_set(v_reuseFailAlloc_2204_, 1, v_k_2098_);
lean_ctor_set(v_reuseFailAlloc_2204_, 2, v_v_2099_);
lean_ctor_set(v_reuseFailAlloc_2204_, 3, v_r_2184_);
lean_ctor_set(v_reuseFailAlloc_2204_, 4, v_r_2184_);
v___x_2197_ = v_reuseFailAlloc_2204_;
goto v_reusejp_2196_;
}
v_reusejp_2196_:
{
lean_object* v___x_2199_; 
lean_inc(v_r_2184_);
if (v_isShared_2189_ == 0)
{
lean_ctor_set(v___x_2188_, 3, v_r_2184_);
lean_ctor_set(v___x_2188_, 0, v___x_2108_);
v___x_2199_ = v___x_2188_;
goto v_reusejp_2198_;
}
else
{
lean_object* v_reuseFailAlloc_2203_; 
v_reuseFailAlloc_2203_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2203_, 0, v___x_2108_);
lean_ctor_set(v_reuseFailAlloc_2203_, 1, v_k_2185_);
lean_ctor_set(v_reuseFailAlloc_2203_, 2, v_v_2186_);
lean_ctor_set(v_reuseFailAlloc_2203_, 3, v_r_2184_);
lean_ctor_set(v_reuseFailAlloc_2203_, 4, v_r_2184_);
v___x_2199_ = v_reuseFailAlloc_2203_;
goto v_reusejp_2198_;
}
v_reusejp_2198_:
{
lean_object* v___x_2201_; 
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 4, v___x_2199_);
lean_ctor_set(v___x_2103_, 3, v___x_2197_);
lean_ctor_set(v___x_2103_, 2, v_v_2191_);
lean_ctor_set(v___x_2103_, 1, v_k_2190_);
lean_ctor_set(v___x_2103_, 0, v___x_2195_);
v___x_2201_ = v___x_2103_;
goto v_reusejp_2200_;
}
else
{
lean_object* v_reuseFailAlloc_2202_; 
v_reuseFailAlloc_2202_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2202_, 0, v___x_2195_);
lean_ctor_set(v_reuseFailAlloc_2202_, 1, v_k_2190_);
lean_ctor_set(v_reuseFailAlloc_2202_, 2, v_v_2191_);
lean_ctor_set(v_reuseFailAlloc_2202_, 3, v___x_2197_);
lean_ctor_set(v_reuseFailAlloc_2202_, 4, v___x_2199_);
v___x_2201_ = v_reuseFailAlloc_2202_;
goto v_reusejp_2200_;
}
v_reusejp_2200_:
{
return v___x_2201_;
}
}
}
}
}
}
else
{
lean_object* v_r_2212_; 
v_r_2212_ = lean_ctor_get(v_impl_2107_, 4);
lean_inc(v_r_2212_);
if (!lean_is_scalar(v_r_2212_))
{
lean_object* v_k_2213_; lean_object* v_v_2214_; lean_object* v___x_2216_; uint8_t v_isShared_2217_; uint8_t v_isSharedCheck_2225_; 
v_k_2213_ = lean_ctor_get(v_impl_2107_, 1);
v_v_2214_ = lean_ctor_get(v_impl_2107_, 2);
v_isSharedCheck_2225_ = !lean_is_exclusive(v_impl_2107_);
if (v_isSharedCheck_2225_ == 0)
{
lean_object* v_unused_2226_; lean_object* v_unused_2227_; lean_object* v_unused_2228_; 
v_unused_2226_ = lean_ctor_get(v_impl_2107_, 4);
lean_dec(v_unused_2226_);
v_unused_2227_ = lean_ctor_get(v_impl_2107_, 3);
lean_dec(v_unused_2227_);
v_unused_2228_ = lean_ctor_get(v_impl_2107_, 0);
lean_dec(v_unused_2228_);
v___x_2216_ = v_impl_2107_;
v_isShared_2217_ = v_isSharedCheck_2225_;
goto v_resetjp_2215_;
}
else
{
lean_inc(v_v_2214_);
lean_inc(v_k_2213_);
lean_dec(v_impl_2107_);
v___x_2216_ = lean_box(0);
v_isShared_2217_ = v_isSharedCheck_2225_;
goto v_resetjp_2215_;
}
v_resetjp_2215_:
{
lean_object* v___x_2218_; lean_object* v___x_2220_; 
v___x_2218_ = lean_unsigned_to_nat(3u);
if (v_isShared_2217_ == 0)
{
lean_ctor_set(v___x_2216_, 4, v_l_2183_);
lean_ctor_set(v___x_2216_, 2, v_v_2099_);
lean_ctor_set(v___x_2216_, 1, v_k_2098_);
lean_ctor_set(v___x_2216_, 0, v___x_2108_);
v___x_2220_ = v___x_2216_;
goto v_reusejp_2219_;
}
else
{
lean_object* v_reuseFailAlloc_2224_; 
v_reuseFailAlloc_2224_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2224_, 0, v___x_2108_);
lean_ctor_set(v_reuseFailAlloc_2224_, 1, v_k_2098_);
lean_ctor_set(v_reuseFailAlloc_2224_, 2, v_v_2099_);
lean_ctor_set(v_reuseFailAlloc_2224_, 3, v_l_2183_);
lean_ctor_set(v_reuseFailAlloc_2224_, 4, v_l_2183_);
v___x_2220_ = v_reuseFailAlloc_2224_;
goto v_reusejp_2219_;
}
v_reusejp_2219_:
{
lean_object* v___x_2222_; 
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 4, v_r_2212_);
lean_ctor_set(v___x_2103_, 3, v___x_2220_);
lean_ctor_set(v___x_2103_, 2, v_v_2214_);
lean_ctor_set(v___x_2103_, 1, v_k_2213_);
lean_ctor_set(v___x_2103_, 0, v___x_2218_);
v___x_2222_ = v___x_2103_;
goto v_reusejp_2221_;
}
else
{
lean_object* v_reuseFailAlloc_2223_; 
v_reuseFailAlloc_2223_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2223_, 0, v___x_2218_);
lean_ctor_set(v_reuseFailAlloc_2223_, 1, v_k_2213_);
lean_ctor_set(v_reuseFailAlloc_2223_, 2, v_v_2214_);
lean_ctor_set(v_reuseFailAlloc_2223_, 3, v___x_2220_);
lean_ctor_set(v_reuseFailAlloc_2223_, 4, v_r_2212_);
v___x_2222_ = v_reuseFailAlloc_2223_;
goto v_reusejp_2221_;
}
v_reusejp_2221_:
{
return v___x_2222_;
}
}
}
}
else
{
lean_object* v___x_2229_; lean_object* v___x_2231_; 
v___x_2229_ = lean_unsigned_to_nat(2u);
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 4, v_impl_2107_);
lean_ctor_set(v___x_2103_, 3, v_r_2212_);
lean_ctor_set(v___x_2103_, 0, v___x_2229_);
v___x_2231_ = v___x_2103_;
goto v_reusejp_2230_;
}
else
{
lean_object* v_reuseFailAlloc_2232_; 
v_reuseFailAlloc_2232_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2232_, 0, v___x_2229_);
lean_ctor_set(v_reuseFailAlloc_2232_, 1, v_k_2098_);
lean_ctor_set(v_reuseFailAlloc_2232_, 2, v_v_2099_);
lean_ctor_set(v_reuseFailAlloc_2232_, 3, v_r_2212_);
lean_ctor_set(v_reuseFailAlloc_2232_, 4, v_impl_2107_);
v___x_2231_ = v_reuseFailAlloc_2232_;
goto v_reusejp_2230_;
}
v_reusejp_2230_:
{
return v___x_2231_;
}
}
}
}
}
else
{
lean_object* v___x_2234_; 
lean_dec(v_v_2099_);
lean_dec(v_k_2098_);
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 2, v_v_2095_);
lean_ctor_set(v___x_2103_, 1, v_k_2094_);
v___x_2234_ = v___x_2103_;
goto v_reusejp_2233_;
}
else
{
lean_object* v_reuseFailAlloc_2235_; 
v_reuseFailAlloc_2235_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2235_, 0, v_size_2097_);
lean_ctor_set(v_reuseFailAlloc_2235_, 1, v_k_2094_);
lean_ctor_set(v_reuseFailAlloc_2235_, 2, v_v_2095_);
lean_ctor_set(v_reuseFailAlloc_2235_, 3, v_l_2100_);
lean_ctor_set(v_reuseFailAlloc_2235_, 4, v_r_2101_);
v___x_2234_ = v_reuseFailAlloc_2235_;
goto v_reusejp_2233_;
}
v_reusejp_2233_:
{
return v___x_2234_;
}
}
}
else
{
lean_object* v_impl_2236_; lean_object* v___x_2237_; 
lean_dec(v_size_2097_);
v_impl_2236_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__1___redArg(v_k_2094_, v_v_2095_, v_l_2100_);
v___x_2237_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_2101_))
{
lean_object* v_size_2238_; lean_object* v_size_2239_; lean_object* v_k_2240_; lean_object* v_v_2241_; lean_object* v_l_2242_; lean_object* v_r_2243_; lean_object* v___x_2244_; lean_object* v___x_2245_; uint8_t v___x_2246_; 
v_size_2238_ = lean_ctor_get(v_r_2101_, 0);
v_size_2239_ = lean_ctor_get(v_impl_2236_, 0);
v_k_2240_ = lean_ctor_get(v_impl_2236_, 1);
v_v_2241_ = lean_ctor_get(v_impl_2236_, 2);
v_l_2242_ = lean_ctor_get(v_impl_2236_, 3);
v_r_2243_ = lean_ctor_get(v_impl_2236_, 4);
lean_inc(v_r_2243_);
v___x_2244_ = lean_unsigned_to_nat(3u);
v___x_2245_ = lean_nat_mul(v___x_2244_, v_size_2238_);
v___x_2246_ = lean_nat_dec_lt(v___x_2245_, v_size_2239_);
lean_dec(v___x_2245_);
if (v___x_2246_ == 0)
{
lean_object* v___x_2247_; lean_object* v___x_2248_; lean_object* v___x_2250_; 
lean_dec(v_r_2243_);
v___x_2247_ = lean_nat_add(v___x_2237_, v_size_2239_);
v___x_2248_ = lean_nat_add(v___x_2247_, v_size_2238_);
lean_dec(v___x_2247_);
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 3, v_impl_2236_);
lean_ctor_set(v___x_2103_, 0, v___x_2248_);
v___x_2250_ = v___x_2103_;
goto v_reusejp_2249_;
}
else
{
lean_object* v_reuseFailAlloc_2251_; 
v_reuseFailAlloc_2251_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2251_, 0, v___x_2248_);
lean_ctor_set(v_reuseFailAlloc_2251_, 1, v_k_2098_);
lean_ctor_set(v_reuseFailAlloc_2251_, 2, v_v_2099_);
lean_ctor_set(v_reuseFailAlloc_2251_, 3, v_impl_2236_);
lean_ctor_set(v_reuseFailAlloc_2251_, 4, v_r_2101_);
v___x_2250_ = v_reuseFailAlloc_2251_;
goto v_reusejp_2249_;
}
v_reusejp_2249_:
{
return v___x_2250_;
}
}
else
{
lean_object* v___x_2253_; uint8_t v_isShared_2254_; uint8_t v_isSharedCheck_2308_; 
lean_inc(v_l_2242_);
lean_inc(v_v_2241_);
lean_inc(v_k_2240_);
lean_inc(v_size_2239_);
v_isSharedCheck_2308_ = !lean_is_exclusive(v_impl_2236_);
if (v_isSharedCheck_2308_ == 0)
{
lean_object* v_unused_2309_; lean_object* v_unused_2310_; lean_object* v_unused_2311_; lean_object* v_unused_2312_; lean_object* v_unused_2313_; 
v_unused_2309_ = lean_ctor_get(v_impl_2236_, 4);
lean_dec(v_unused_2309_);
v_unused_2310_ = lean_ctor_get(v_impl_2236_, 3);
lean_dec(v_unused_2310_);
v_unused_2311_ = lean_ctor_get(v_impl_2236_, 2);
lean_dec(v_unused_2311_);
v_unused_2312_ = lean_ctor_get(v_impl_2236_, 1);
lean_dec(v_unused_2312_);
v_unused_2313_ = lean_ctor_get(v_impl_2236_, 0);
lean_dec(v_unused_2313_);
v___x_2253_ = v_impl_2236_;
v_isShared_2254_ = v_isSharedCheck_2308_;
goto v_resetjp_2252_;
}
else
{
lean_dec(v_impl_2236_);
v___x_2253_ = lean_box(0);
v_isShared_2254_ = v_isSharedCheck_2308_;
goto v_resetjp_2252_;
}
v_resetjp_2252_:
{
lean_object* v_size_2255_; lean_object* v_size_2256_; lean_object* v_k_2257_; lean_object* v_v_2258_; lean_object* v_l_2259_; lean_object* v_r_2260_; lean_object* v___x_2261_; lean_object* v___x_2262_; uint8_t v___x_2263_; 
v_size_2255_ = lean_ctor_get(v_l_2242_, 0);
v_size_2256_ = lean_ctor_get(v_r_2243_, 0);
v_k_2257_ = lean_ctor_get(v_r_2243_, 1);
v_v_2258_ = lean_ctor_get(v_r_2243_, 2);
v_l_2259_ = lean_ctor_get(v_r_2243_, 3);
v_r_2260_ = lean_ctor_get(v_r_2243_, 4);
v___x_2261_ = lean_unsigned_to_nat(2u);
v___x_2262_ = lean_nat_mul(v___x_2261_, v_size_2255_);
v___x_2263_ = lean_nat_dec_lt(v_size_2256_, v___x_2262_);
lean_dec(v___x_2262_);
if (v___x_2263_ == 0)
{
lean_object* v___x_2265_; uint8_t v_isShared_2266_; uint8_t v_isSharedCheck_2292_; 
lean_inc(v_r_2260_);
lean_inc(v_l_2259_);
lean_inc(v_v_2258_);
lean_inc(v_k_2257_);
v_isSharedCheck_2292_ = !lean_is_exclusive(v_r_2243_);
if (v_isSharedCheck_2292_ == 0)
{
lean_object* v_unused_2293_; lean_object* v_unused_2294_; lean_object* v_unused_2295_; lean_object* v_unused_2296_; lean_object* v_unused_2297_; 
v_unused_2293_ = lean_ctor_get(v_r_2243_, 4);
lean_dec(v_unused_2293_);
v_unused_2294_ = lean_ctor_get(v_r_2243_, 3);
lean_dec(v_unused_2294_);
v_unused_2295_ = lean_ctor_get(v_r_2243_, 2);
lean_dec(v_unused_2295_);
v_unused_2296_ = lean_ctor_get(v_r_2243_, 1);
lean_dec(v_unused_2296_);
v_unused_2297_ = lean_ctor_get(v_r_2243_, 0);
lean_dec(v_unused_2297_);
v___x_2265_ = v_r_2243_;
v_isShared_2266_ = v_isSharedCheck_2292_;
goto v_resetjp_2264_;
}
else
{
lean_dec(v_r_2243_);
v___x_2265_ = lean_box(0);
v_isShared_2266_ = v_isSharedCheck_2292_;
goto v_resetjp_2264_;
}
v_resetjp_2264_:
{
lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___y_2270_; lean_object* v___y_2271_; lean_object* v___y_2272_; lean_object* v___x_2280_; lean_object* v___y_2282_; 
v___x_2267_ = lean_nat_add(v___x_2237_, v_size_2239_);
lean_dec(v_size_2239_);
v___x_2268_ = lean_nat_add(v___x_2267_, v_size_2238_);
lean_dec(v___x_2267_);
v___x_2280_ = lean_nat_add(v___x_2237_, v_size_2255_);
if (!lean_is_scalar(v_l_2259_))
{
lean_object* v_size_2290_; 
v_size_2290_ = lean_ctor_get(v_l_2259_, 0);
lean_inc(v_size_2290_);
v___y_2282_ = v_size_2290_;
goto v___jp_2281_;
}
else
{
lean_object* v___x_2291_; 
v___x_2291_ = lean_unsigned_to_nat(0u);
v___y_2282_ = v___x_2291_;
goto v___jp_2281_;
}
v___jp_2269_:
{
lean_object* v___x_2273_; lean_object* v___x_2275_; 
v___x_2273_ = lean_nat_add(v___y_2271_, v___y_2272_);
lean_dec(v___y_2272_);
lean_dec(v___y_2271_);
if (v_isShared_2266_ == 0)
{
lean_ctor_set(v___x_2265_, 4, v_r_2101_);
lean_ctor_set(v___x_2265_, 3, v_r_2260_);
lean_ctor_set(v___x_2265_, 2, v_v_2099_);
lean_ctor_set(v___x_2265_, 1, v_k_2098_);
lean_ctor_set(v___x_2265_, 0, v___x_2273_);
v___x_2275_ = v___x_2265_;
goto v_reusejp_2274_;
}
else
{
lean_object* v_reuseFailAlloc_2279_; 
v_reuseFailAlloc_2279_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2279_, 0, v___x_2273_);
lean_ctor_set(v_reuseFailAlloc_2279_, 1, v_k_2098_);
lean_ctor_set(v_reuseFailAlloc_2279_, 2, v_v_2099_);
lean_ctor_set(v_reuseFailAlloc_2279_, 3, v_r_2260_);
lean_ctor_set(v_reuseFailAlloc_2279_, 4, v_r_2101_);
v___x_2275_ = v_reuseFailAlloc_2279_;
goto v_reusejp_2274_;
}
v_reusejp_2274_:
{
lean_object* v___x_2277_; 
if (v_isShared_2254_ == 0)
{
lean_ctor_set(v___x_2253_, 4, v___x_2275_);
lean_ctor_set(v___x_2253_, 3, v___y_2270_);
lean_ctor_set(v___x_2253_, 2, v_v_2258_);
lean_ctor_set(v___x_2253_, 1, v_k_2257_);
lean_ctor_set(v___x_2253_, 0, v___x_2268_);
v___x_2277_ = v___x_2253_;
goto v_reusejp_2276_;
}
else
{
lean_object* v_reuseFailAlloc_2278_; 
v_reuseFailAlloc_2278_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2278_, 0, v___x_2268_);
lean_ctor_set(v_reuseFailAlloc_2278_, 1, v_k_2257_);
lean_ctor_set(v_reuseFailAlloc_2278_, 2, v_v_2258_);
lean_ctor_set(v_reuseFailAlloc_2278_, 3, v___y_2270_);
lean_ctor_set(v_reuseFailAlloc_2278_, 4, v___x_2275_);
v___x_2277_ = v_reuseFailAlloc_2278_;
goto v_reusejp_2276_;
}
v_reusejp_2276_:
{
return v___x_2277_;
}
}
}
v___jp_2281_:
{
lean_object* v___x_2283_; lean_object* v___x_2285_; 
v___x_2283_ = lean_nat_add(v___x_2280_, v___y_2282_);
lean_dec(v___y_2282_);
lean_dec(v___x_2280_);
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 4, v_l_2259_);
lean_ctor_set(v___x_2103_, 3, v_l_2242_);
lean_ctor_set(v___x_2103_, 2, v_v_2241_);
lean_ctor_set(v___x_2103_, 1, v_k_2240_);
lean_ctor_set(v___x_2103_, 0, v___x_2283_);
v___x_2285_ = v___x_2103_;
goto v_reusejp_2284_;
}
else
{
lean_object* v_reuseFailAlloc_2289_; 
v_reuseFailAlloc_2289_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2289_, 0, v___x_2283_);
lean_ctor_set(v_reuseFailAlloc_2289_, 1, v_k_2240_);
lean_ctor_set(v_reuseFailAlloc_2289_, 2, v_v_2241_);
lean_ctor_set(v_reuseFailAlloc_2289_, 3, v_l_2242_);
lean_ctor_set(v_reuseFailAlloc_2289_, 4, v_l_2259_);
v___x_2285_ = v_reuseFailAlloc_2289_;
goto v_reusejp_2284_;
}
v_reusejp_2284_:
{
lean_object* v___x_2286_; 
v___x_2286_ = lean_nat_add(v___x_2237_, v_size_2238_);
if (!lean_is_scalar(v_r_2260_))
{
lean_object* v_size_2287_; 
v_size_2287_ = lean_ctor_get(v_r_2260_, 0);
lean_inc(v_size_2287_);
v___y_2270_ = v___x_2285_;
v___y_2271_ = v___x_2286_;
v___y_2272_ = v_size_2287_;
goto v___jp_2269_;
}
else
{
lean_object* v___x_2288_; 
v___x_2288_ = lean_unsigned_to_nat(0u);
v___y_2270_ = v___x_2285_;
v___y_2271_ = v___x_2286_;
v___y_2272_ = v___x_2288_;
goto v___jp_2269_;
}
}
}
}
}
else
{
lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2303_; 
v___x_2298_ = lean_nat_add(v___x_2237_, v_size_2239_);
lean_dec(v_size_2239_);
v___x_2299_ = lean_nat_add(v___x_2298_, v_size_2238_);
lean_dec(v___x_2298_);
v___x_2300_ = lean_nat_add(v___x_2237_, v_size_2238_);
v___x_2301_ = lean_nat_add(v___x_2300_, v_size_2256_);
lean_dec(v___x_2300_);
if (v_isShared_2254_ == 0)
{
lean_ctor_set(v___x_2253_, 4, v_r_2101_);
lean_ctor_set(v___x_2253_, 3, v_r_2243_);
lean_ctor_set(v___x_2253_, 2, v_v_2099_);
lean_ctor_set(v___x_2253_, 1, v_k_2098_);
lean_ctor_set(v___x_2253_, 0, v___x_2301_);
v___x_2303_ = v___x_2253_;
goto v_reusejp_2302_;
}
else
{
lean_object* v_reuseFailAlloc_2307_; 
v_reuseFailAlloc_2307_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2307_, 0, v___x_2301_);
lean_ctor_set(v_reuseFailAlloc_2307_, 1, v_k_2098_);
lean_ctor_set(v_reuseFailAlloc_2307_, 2, v_v_2099_);
lean_ctor_set(v_reuseFailAlloc_2307_, 3, v_r_2243_);
lean_ctor_set(v_reuseFailAlloc_2307_, 4, v_r_2101_);
v___x_2303_ = v_reuseFailAlloc_2307_;
goto v_reusejp_2302_;
}
v_reusejp_2302_:
{
lean_object* v___x_2305_; 
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 4, v___x_2303_);
lean_ctor_set(v___x_2103_, 3, v_l_2242_);
lean_ctor_set(v___x_2103_, 2, v_v_2241_);
lean_ctor_set(v___x_2103_, 1, v_k_2240_);
lean_ctor_set(v___x_2103_, 0, v___x_2299_);
v___x_2305_ = v___x_2103_;
goto v_reusejp_2304_;
}
else
{
lean_object* v_reuseFailAlloc_2306_; 
v_reuseFailAlloc_2306_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2306_, 0, v___x_2299_);
lean_ctor_set(v_reuseFailAlloc_2306_, 1, v_k_2240_);
lean_ctor_set(v_reuseFailAlloc_2306_, 2, v_v_2241_);
lean_ctor_set(v_reuseFailAlloc_2306_, 3, v_l_2242_);
lean_ctor_set(v_reuseFailAlloc_2306_, 4, v___x_2303_);
v___x_2305_ = v_reuseFailAlloc_2306_;
goto v_reusejp_2304_;
}
v_reusejp_2304_:
{
return v___x_2305_;
}
}
}
}
}
}
else
{
lean_object* v_l_2314_; 
v_l_2314_ = lean_ctor_get(v_impl_2236_, 3);
if (!lean_is_scalar(v_l_2314_))
{
lean_object* v_r_2315_; lean_object* v_k_2316_; lean_object* v_v_2317_; lean_object* v___x_2319_; uint8_t v_isShared_2320_; uint8_t v_isSharedCheck_2328_; 
lean_inc_ref(v_l_2314_);
v_r_2315_ = lean_ctor_get(v_impl_2236_, 4);
v_k_2316_ = lean_ctor_get(v_impl_2236_, 1);
v_v_2317_ = lean_ctor_get(v_impl_2236_, 2);
v_isSharedCheck_2328_ = !lean_is_exclusive(v_impl_2236_);
if (v_isSharedCheck_2328_ == 0)
{
lean_object* v_unused_2329_; lean_object* v_unused_2330_; 
v_unused_2329_ = lean_ctor_get(v_impl_2236_, 3);
lean_dec(v_unused_2329_);
v_unused_2330_ = lean_ctor_get(v_impl_2236_, 0);
lean_dec(v_unused_2330_);
v___x_2319_ = v_impl_2236_;
v_isShared_2320_ = v_isSharedCheck_2328_;
goto v_resetjp_2318_;
}
else
{
lean_inc(v_r_2315_);
lean_inc(v_v_2317_);
lean_inc(v_k_2316_);
lean_dec(v_impl_2236_);
v___x_2319_ = lean_box(0);
v_isShared_2320_ = v_isSharedCheck_2328_;
goto v_resetjp_2318_;
}
v_resetjp_2318_:
{
lean_object* v___x_2321_; lean_object* v___x_2323_; 
v___x_2321_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_2315_);
if (v_isShared_2320_ == 0)
{
lean_ctor_set(v___x_2319_, 3, v_r_2315_);
lean_ctor_set(v___x_2319_, 2, v_v_2099_);
lean_ctor_set(v___x_2319_, 1, v_k_2098_);
lean_ctor_set(v___x_2319_, 0, v___x_2237_);
v___x_2323_ = v___x_2319_;
goto v_reusejp_2322_;
}
else
{
lean_object* v_reuseFailAlloc_2327_; 
v_reuseFailAlloc_2327_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2327_, 0, v___x_2237_);
lean_ctor_set(v_reuseFailAlloc_2327_, 1, v_k_2098_);
lean_ctor_set(v_reuseFailAlloc_2327_, 2, v_v_2099_);
lean_ctor_set(v_reuseFailAlloc_2327_, 3, v_r_2315_);
lean_ctor_set(v_reuseFailAlloc_2327_, 4, v_r_2315_);
v___x_2323_ = v_reuseFailAlloc_2327_;
goto v_reusejp_2322_;
}
v_reusejp_2322_:
{
lean_object* v___x_2325_; 
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 4, v___x_2323_);
lean_ctor_set(v___x_2103_, 3, v_l_2314_);
lean_ctor_set(v___x_2103_, 2, v_v_2317_);
lean_ctor_set(v___x_2103_, 1, v_k_2316_);
lean_ctor_set(v___x_2103_, 0, v___x_2321_);
v___x_2325_ = v___x_2103_;
goto v_reusejp_2324_;
}
else
{
lean_object* v_reuseFailAlloc_2326_; 
v_reuseFailAlloc_2326_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2326_, 0, v___x_2321_);
lean_ctor_set(v_reuseFailAlloc_2326_, 1, v_k_2316_);
lean_ctor_set(v_reuseFailAlloc_2326_, 2, v_v_2317_);
lean_ctor_set(v_reuseFailAlloc_2326_, 3, v_l_2314_);
lean_ctor_set(v_reuseFailAlloc_2326_, 4, v___x_2323_);
v___x_2325_ = v_reuseFailAlloc_2326_;
goto v_reusejp_2324_;
}
v_reusejp_2324_:
{
return v___x_2325_;
}
}
}
}
else
{
lean_object* v_r_2331_; 
v_r_2331_ = lean_ctor_get(v_impl_2236_, 4);
lean_inc(v_r_2331_);
if (!lean_is_scalar(v_r_2331_))
{
lean_object* v_k_2332_; lean_object* v_v_2333_; lean_object* v___x_2335_; uint8_t v_isShared_2336_; uint8_t v_isSharedCheck_2356_; 
lean_inc(v_l_2314_);
v_k_2332_ = lean_ctor_get(v_impl_2236_, 1);
v_v_2333_ = lean_ctor_get(v_impl_2236_, 2);
v_isSharedCheck_2356_ = !lean_is_exclusive(v_impl_2236_);
if (v_isSharedCheck_2356_ == 0)
{
lean_object* v_unused_2357_; lean_object* v_unused_2358_; lean_object* v_unused_2359_; 
v_unused_2357_ = lean_ctor_get(v_impl_2236_, 4);
lean_dec(v_unused_2357_);
v_unused_2358_ = lean_ctor_get(v_impl_2236_, 3);
lean_dec(v_unused_2358_);
v_unused_2359_ = lean_ctor_get(v_impl_2236_, 0);
lean_dec(v_unused_2359_);
v___x_2335_ = v_impl_2236_;
v_isShared_2336_ = v_isSharedCheck_2356_;
goto v_resetjp_2334_;
}
else
{
lean_inc(v_v_2333_);
lean_inc(v_k_2332_);
lean_dec(v_impl_2236_);
v___x_2335_ = lean_box(0);
v_isShared_2336_ = v_isSharedCheck_2356_;
goto v_resetjp_2334_;
}
v_resetjp_2334_:
{
lean_object* v_k_2337_; lean_object* v_v_2338_; lean_object* v___x_2340_; uint8_t v_isShared_2341_; uint8_t v_isSharedCheck_2352_; 
v_k_2337_ = lean_ctor_get(v_r_2331_, 1);
v_v_2338_ = lean_ctor_get(v_r_2331_, 2);
v_isSharedCheck_2352_ = !lean_is_exclusive(v_r_2331_);
if (v_isSharedCheck_2352_ == 0)
{
lean_object* v_unused_2353_; lean_object* v_unused_2354_; lean_object* v_unused_2355_; 
v_unused_2353_ = lean_ctor_get(v_r_2331_, 4);
lean_dec(v_unused_2353_);
v_unused_2354_ = lean_ctor_get(v_r_2331_, 3);
lean_dec(v_unused_2354_);
v_unused_2355_ = lean_ctor_get(v_r_2331_, 0);
lean_dec(v_unused_2355_);
v___x_2340_ = v_r_2331_;
v_isShared_2341_ = v_isSharedCheck_2352_;
goto v_resetjp_2339_;
}
else
{
lean_inc(v_v_2338_);
lean_inc(v_k_2337_);
lean_dec(v_r_2331_);
v___x_2340_ = lean_box(0);
v_isShared_2341_ = v_isSharedCheck_2352_;
goto v_resetjp_2339_;
}
v_resetjp_2339_:
{
lean_object* v___x_2342_; lean_object* v___x_2344_; 
v___x_2342_ = lean_unsigned_to_nat(3u);
if (v_isShared_2341_ == 0)
{
lean_ctor_set(v___x_2340_, 4, v_l_2314_);
lean_ctor_set(v___x_2340_, 3, v_l_2314_);
lean_ctor_set(v___x_2340_, 2, v_v_2333_);
lean_ctor_set(v___x_2340_, 1, v_k_2332_);
lean_ctor_set(v___x_2340_, 0, v___x_2237_);
v___x_2344_ = v___x_2340_;
goto v_reusejp_2343_;
}
else
{
lean_object* v_reuseFailAlloc_2351_; 
v_reuseFailAlloc_2351_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2351_, 0, v___x_2237_);
lean_ctor_set(v_reuseFailAlloc_2351_, 1, v_k_2332_);
lean_ctor_set(v_reuseFailAlloc_2351_, 2, v_v_2333_);
lean_ctor_set(v_reuseFailAlloc_2351_, 3, v_l_2314_);
lean_ctor_set(v_reuseFailAlloc_2351_, 4, v_l_2314_);
v___x_2344_ = v_reuseFailAlloc_2351_;
goto v_reusejp_2343_;
}
v_reusejp_2343_:
{
lean_object* v___x_2346_; 
if (v_isShared_2336_ == 0)
{
lean_ctor_set(v___x_2335_, 4, v_l_2314_);
lean_ctor_set(v___x_2335_, 2, v_v_2099_);
lean_ctor_set(v___x_2335_, 1, v_k_2098_);
lean_ctor_set(v___x_2335_, 0, v___x_2237_);
v___x_2346_ = v___x_2335_;
goto v_reusejp_2345_;
}
else
{
lean_object* v_reuseFailAlloc_2350_; 
v_reuseFailAlloc_2350_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2350_, 0, v___x_2237_);
lean_ctor_set(v_reuseFailAlloc_2350_, 1, v_k_2098_);
lean_ctor_set(v_reuseFailAlloc_2350_, 2, v_v_2099_);
lean_ctor_set(v_reuseFailAlloc_2350_, 3, v_l_2314_);
lean_ctor_set(v_reuseFailAlloc_2350_, 4, v_l_2314_);
v___x_2346_ = v_reuseFailAlloc_2350_;
goto v_reusejp_2345_;
}
v_reusejp_2345_:
{
lean_object* v___x_2348_; 
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 4, v___x_2346_);
lean_ctor_set(v___x_2103_, 3, v___x_2344_);
lean_ctor_set(v___x_2103_, 2, v_v_2338_);
lean_ctor_set(v___x_2103_, 1, v_k_2337_);
lean_ctor_set(v___x_2103_, 0, v___x_2342_);
v___x_2348_ = v___x_2103_;
goto v_reusejp_2347_;
}
else
{
lean_object* v_reuseFailAlloc_2349_; 
v_reuseFailAlloc_2349_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2349_, 0, v___x_2342_);
lean_ctor_set(v_reuseFailAlloc_2349_, 1, v_k_2337_);
lean_ctor_set(v_reuseFailAlloc_2349_, 2, v_v_2338_);
lean_ctor_set(v_reuseFailAlloc_2349_, 3, v___x_2344_);
lean_ctor_set(v_reuseFailAlloc_2349_, 4, v___x_2346_);
v___x_2348_ = v_reuseFailAlloc_2349_;
goto v_reusejp_2347_;
}
v_reusejp_2347_:
{
return v___x_2348_;
}
}
}
}
}
}
else
{
lean_object* v___x_2360_; lean_object* v___x_2362_; 
v___x_2360_ = lean_unsigned_to_nat(2u);
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 4, v_r_2331_);
lean_ctor_set(v___x_2103_, 3, v_impl_2236_);
lean_ctor_set(v___x_2103_, 0, v___x_2360_);
v___x_2362_ = v___x_2103_;
goto v_reusejp_2361_;
}
else
{
lean_object* v_reuseFailAlloc_2363_; 
v_reuseFailAlloc_2363_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2363_, 0, v___x_2360_);
lean_ctor_set(v_reuseFailAlloc_2363_, 1, v_k_2098_);
lean_ctor_set(v_reuseFailAlloc_2363_, 2, v_v_2099_);
lean_ctor_set(v_reuseFailAlloc_2363_, 3, v_impl_2236_);
lean_ctor_set(v_reuseFailAlloc_2363_, 4, v_r_2331_);
v___x_2362_ = v_reuseFailAlloc_2363_;
goto v_reusejp_2361_;
}
v_reusejp_2361_:
{
return v___x_2362_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2365_; lean_object* v___x_2366_; 
v___x_2365_ = lean_unsigned_to_nat(1u);
v___x_2366_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_2366_, 0, v___x_2365_);
lean_ctor_set(v___x_2366_, 1, v_k_2094_);
lean_ctor_set(v___x_2366_, 2, v_v_2095_);
lean_ctor_set(v___x_2366_, 3, v_t_2096_);
lean_ctor_set(v___x_2366_, 4, v_t_2096_);
return v___x_2366_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__0___redArg(lean_object* v_k_2367_, lean_object* v_t_2368_){
_start:
{
if (!lean_is_scalar(v_t_2368_))
{
lean_object* v_k_2369_; lean_object* v_l_2370_; lean_object* v_r_2371_; uint8_t v___x_2372_; 
v_k_2369_ = lean_ctor_get(v_t_2368_, 1);
v_l_2370_ = lean_ctor_get(v_t_2368_, 3);
v_r_2371_ = lean_ctor_get(v_t_2368_, 4);
v___x_2372_ = lean_nat_dec_lt(v_k_2367_, v_k_2369_);
if (v___x_2372_ == 0)
{
uint8_t v___x_2373_; 
v___x_2373_ = lean_nat_dec_eq(v_k_2367_, v_k_2369_);
if (v___x_2373_ == 0)
{
v_t_2368_ = v_r_2371_;
goto _start;
}
else
{
return v___x_2373_;
}
}
else
{
v_t_2368_ = v_l_2370_;
goto _start;
}
}
else
{
uint8_t v___x_2376_; 
v___x_2376_ = 0;
return v___x_2376_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__0___redArg___boxed(lean_object* v_k_2377_, lean_object* v_t_2378_){
_start:
{
uint8_t v_res_2379_; lean_object* v_r_2380_; 
v_res_2379_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__0___redArg(v_k_2377_, v_t_2378_);
lean_dec(v_t_2378_);
lean_dec(v_k_2377_);
v_r_2380_ = lean_box(v_res_2379_);
return v_r_2380_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__2_spec__2(lean_object* v_y_2381_, lean_object* v_x_2382_, size_t v_x_2383_, size_t v_x_2384_){
_start:
{
if (lean_ptr_tag(v_x_2382_) == 0)
{
lean_object* v_cs_2385_; size_t v_j_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; uint8_t v___x_2389_; 
v_cs_2385_ = lean_ctor_get(v_x_2382_, 0);
v_j_2386_ = lean_usize_shift_right(v_x_2383_, v_x_2384_);
v___x_2387_ = lean_usize_to_nat(v_j_2386_);
v___x_2388_ = lean_array_get_size(v_cs_2385_);
v___x_2389_ = lean_nat_dec_lt(v___x_2387_, v___x_2388_);
if (v___x_2389_ == 0)
{
lean_dec(v___x_2387_);
lean_dec(v_y_2381_);
return v_x_2382_;
}
else
{
lean_object* v___x_2391_; uint8_t v_isShared_2392_; uint8_t v_isSharedCheck_2408_; 
lean_inc_ref(v_cs_2385_);
v_isSharedCheck_2408_ = !lean_is_exclusive(v_x_2382_);
if (v_isSharedCheck_2408_ == 0)
{
lean_object* v_unused_2409_; 
v_unused_2409_ = lean_ctor_get(v_x_2382_, 0);
lean_dec(v_unused_2409_);
v___x_2391_ = v_x_2382_;
v_isShared_2392_ = v_isSharedCheck_2408_;
goto v_resetjp_2390_;
}
else
{
lean_dec(v_x_2382_);
v___x_2391_ = lean_box(0);
v_isShared_2392_ = v_isSharedCheck_2408_;
goto v_resetjp_2390_;
}
v_resetjp_2390_:
{
size_t v___x_2393_; size_t v___x_2394_; size_t v___x_2395_; size_t v_i_2396_; size_t v___x_2397_; size_t v_shift_2398_; lean_object* v_xs_2399_; lean_object* v_v_2400_; lean_object* v___x_2401_; lean_object* v_xs_x27_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2406_; 
v___x_2393_ = ((size_t)1ULL);
v___x_2394_ = lean_usize_shift_left(v___x_2393_, v_x_2384_);
v___x_2395_ = lean_usize_sub(v___x_2394_, v___x_2393_);
v_i_2396_ = lean_usize_land(v_x_2383_, v___x_2395_);
v___x_2397_ = ((size_t)5ULL);
v_shift_2398_ = lean_usize_sub(v_x_2384_, v___x_2397_);
v_xs_2399_ = lean_ensure_exclusive_array(v_cs_2385_);
v_v_2400_ = lean_array_fget_borrowed(v_xs_2399_, v___x_2387_);
v___x_2401_ = lean_box(0);
v_xs_x27_2402_ = lean_array_fset_exclusive_no_dec(v_xs_2399_, v___x_2387_, v___x_2401_);
v___x_2403_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__2_spec__2(v_y_2381_, v_v_2400_, v_i_2396_, v_shift_2398_);
v___x_2404_ = lean_array_fset(v_xs_x27_2402_, v___x_2387_, v___x_2403_);
lean_dec(v___x_2387_);
if (v_isShared_2392_ == 0)
{
lean_ctor_set(v___x_2391_, 0, v___x_2404_);
v___x_2406_ = v___x_2391_;
goto v_reusejp_2405_;
}
else
{
lean_object* v_reuseFailAlloc_2407_; 
v_reuseFailAlloc_2407_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2407_, 0, v___x_2404_);
v___x_2406_ = v_reuseFailAlloc_2407_;
goto v_reusejp_2405_;
}
v_reusejp_2405_:
{
return v___x_2406_;
}
}
}
}
else
{
lean_object* v_vs_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; uint8_t v___x_2413_; 
v_vs_2410_ = lean_ctor_get(v_x_2382_, 0);
v___x_2411_ = lean_usize_to_nat(v_x_2383_);
v___x_2412_ = lean_array_get_size(v_vs_2410_);
v___x_2413_ = lean_nat_dec_lt(v___x_2411_, v___x_2412_);
if (v___x_2413_ == 0)
{
lean_dec(v___x_2411_);
lean_dec(v_y_2381_);
return v_x_2382_;
}
else
{
lean_object* v___x_2415_; uint8_t v_isShared_2416_; uint8_t v_isSharedCheck_2429_; 
lean_inc_ref(v_vs_2410_);
v_isSharedCheck_2429_ = !lean_is_exclusive(v_x_2382_);
if (v_isSharedCheck_2429_ == 0)
{
lean_object* v_unused_2430_; 
v_unused_2430_ = lean_ctor_get(v_x_2382_, 0);
lean_dec(v_unused_2430_);
v___x_2415_ = v_x_2382_;
v_isShared_2416_ = v_isSharedCheck_2429_;
goto v_resetjp_2414_;
}
else
{
lean_dec(v_x_2382_);
v___x_2415_ = lean_box(0);
v_isShared_2416_ = v_isSharedCheck_2429_;
goto v_resetjp_2414_;
}
v_resetjp_2414_:
{
lean_object* v_xs_2417_; lean_object* v_v_2418_; lean_object* v___x_2419_; lean_object* v_xs_x27_2420_; lean_object* v___y_2422_; uint8_t v___x_2427_; 
v_xs_2417_ = lean_ensure_exclusive_array(v_vs_2410_);
v_v_2418_ = lean_array_fget_borrowed(v_xs_2417_, v___x_2411_);
v___x_2419_ = lean_box(0);
v_xs_x27_2420_ = lean_array_fset_exclusive_no_dec(v_xs_2417_, v___x_2411_, v___x_2419_);
v___x_2427_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__0___redArg(v_y_2381_, v_v_2418_);
if (v___x_2427_ == 0)
{
lean_object* v___x_2428_; 
v___x_2428_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__1___redArg(v_y_2381_, v___x_2419_, v_v_2418_);
v___y_2422_ = v___x_2428_;
goto v___jp_2421_;
}
else
{
lean_dec(v_y_2381_);
v___y_2422_ = v_v_2418_;
goto v___jp_2421_;
}
v___jp_2421_:
{
lean_object* v___x_2423_; lean_object* v___x_2425_; 
v___x_2423_ = lean_array_fset(v_xs_x27_2420_, v___x_2411_, v___y_2422_);
lean_dec(v___x_2411_);
if (v_isShared_2416_ == 0)
{
lean_ctor_set(v___x_2415_, 0, v___x_2423_);
v___x_2425_ = v___x_2415_;
goto v_reusejp_2424_;
}
else
{
lean_object* v_reuseFailAlloc_2426_; 
v_reuseFailAlloc_2426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2426_, 0, v___x_2423_);
v___x_2425_ = v_reuseFailAlloc_2426_;
goto v_reusejp_2424_;
}
v_reusejp_2424_:
{
return v___x_2425_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__2_spec__2___boxed(lean_object* v_y_2431_, lean_object* v_x_2432_, lean_object* v_x_2433_, lean_object* v_x_2434_){
_start:
{
size_t v_x_3668__boxed_2435_; size_t v_x_3669__boxed_2436_; lean_object* v_res_2437_; 
v_x_3668__boxed_2435_ = lean_unbox_usize(v_x_2433_);
lean_dec(v_x_2433_);
v_x_3669__boxed_2436_ = lean_unbox_usize(v_x_2434_);
lean_dec(v_x_2434_);
v_res_2437_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__2_spec__2(v_y_2431_, v_x_2432_, v_x_3668__boxed_2435_, v_x_3669__boxed_2436_);
return v_res_2437_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__2(lean_object* v_y_2438_, lean_object* v_t_2439_, lean_object* v_i_2440_){
_start:
{
lean_object* v_root_2441_; lean_object* v_tail_2442_; lean_object* v_size_2443_; size_t v_shift_2444_; lean_object* v_tailOff_2445_; lean_object* v___x_2447_; uint8_t v_isShared_2448_; uint8_t v_isSharedCheck_2473_; 
v_root_2441_ = lean_ctor_get(v_t_2439_, 0);
v_tail_2442_ = lean_ctor_get(v_t_2439_, 1);
v_size_2443_ = lean_ctor_get(v_t_2439_, 2);
v_shift_2444_ = lean_ctor_get_usize(v_t_2439_, 4);
v_tailOff_2445_ = lean_ctor_get(v_t_2439_, 3);
v_isSharedCheck_2473_ = !lean_is_exclusive(v_t_2439_);
if (v_isSharedCheck_2473_ == 0)
{
v___x_2447_ = v_t_2439_;
v_isShared_2448_ = v_isSharedCheck_2473_;
goto v_resetjp_2446_;
}
else
{
lean_inc(v_tailOff_2445_);
lean_inc(v_size_2443_);
lean_inc(v_tail_2442_);
lean_inc(v_root_2441_);
lean_dec(v_t_2439_);
v___x_2447_ = lean_box(0);
v_isShared_2448_ = v_isSharedCheck_2473_;
goto v_resetjp_2446_;
}
v_resetjp_2446_:
{
uint8_t v___x_2449_; 
v___x_2449_ = lean_nat_dec_le(v_tailOff_2445_, v_i_2440_);
if (v___x_2449_ == 0)
{
size_t v___x_2450_; lean_object* v___x_2451_; lean_object* v___x_2453_; 
v___x_2450_ = lean_usize_of_nat(v_i_2440_);
v___x_2451_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__2_spec__2(v_y_2438_, v_root_2441_, v___x_2450_, v_shift_2444_);
if (v_isShared_2448_ == 0)
{
lean_ctor_set(v___x_2447_, 0, v___x_2451_);
v___x_2453_ = v___x_2447_;
goto v_reusejp_2452_;
}
else
{
lean_object* v_reuseFailAlloc_2454_; 
v_reuseFailAlloc_2454_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2454_, 0, v___x_2451_);
lean_ctor_set(v_reuseFailAlloc_2454_, 1, v_tail_2442_);
lean_ctor_set(v_reuseFailAlloc_2454_, 2, v_size_2443_);
lean_ctor_set(v_reuseFailAlloc_2454_, 3, v_tailOff_2445_);
lean_ctor_set_usize(v_reuseFailAlloc_2454_, 4, v_shift_2444_);
v___x_2453_ = v_reuseFailAlloc_2454_;
goto v_reusejp_2452_;
}
v_reusejp_2452_:
{
return v___x_2453_;
}
}
else
{
lean_object* v___x_2455_; lean_object* v___x_2456_; uint8_t v___x_2457_; 
v___x_2455_ = lean_nat_sub(v_i_2440_, v_tailOff_2445_);
v___x_2456_ = lean_array_get_size(v_tail_2442_);
v___x_2457_ = lean_nat_dec_lt(v___x_2455_, v___x_2456_);
if (v___x_2457_ == 0)
{
lean_object* v___x_2459_; 
lean_dec(v___x_2455_);
lean_dec(v_y_2438_);
if (v_isShared_2448_ == 0)
{
v___x_2459_ = v___x_2447_;
goto v_reusejp_2458_;
}
else
{
lean_object* v_reuseFailAlloc_2460_; 
v_reuseFailAlloc_2460_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2460_, 0, v_root_2441_);
lean_ctor_set(v_reuseFailAlloc_2460_, 1, v_tail_2442_);
lean_ctor_set(v_reuseFailAlloc_2460_, 2, v_size_2443_);
lean_ctor_set(v_reuseFailAlloc_2460_, 3, v_tailOff_2445_);
lean_ctor_set_usize(v_reuseFailAlloc_2460_, 4, v_shift_2444_);
v___x_2459_ = v_reuseFailAlloc_2460_;
goto v_reusejp_2458_;
}
v_reusejp_2458_:
{
return v___x_2459_;
}
}
else
{
lean_object* v_xs_2461_; lean_object* v_v_2462_; lean_object* v___x_2463_; lean_object* v_xs_x27_2464_; lean_object* v___y_2466_; uint8_t v___x_2471_; 
v_xs_2461_ = lean_ensure_exclusive_array(v_tail_2442_);
v_v_2462_ = lean_array_fget_borrowed(v_xs_2461_, v___x_2455_);
v___x_2463_ = lean_box(0);
v_xs_x27_2464_ = lean_array_fset_exclusive_no_dec(v_xs_2461_, v___x_2455_, v___x_2463_);
v___x_2471_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__0___redArg(v_y_2438_, v_v_2462_);
if (v___x_2471_ == 0)
{
lean_object* v___x_2472_; 
v___x_2472_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__1___redArg(v_y_2438_, v___x_2463_, v_v_2462_);
v___y_2466_ = v___x_2472_;
goto v___jp_2465_;
}
else
{
lean_dec(v_y_2438_);
v___y_2466_ = v_v_2462_;
goto v___jp_2465_;
}
v___jp_2465_:
{
lean_object* v___x_2467_; lean_object* v___x_2469_; 
v___x_2467_ = lean_array_fset(v_xs_x27_2464_, v___x_2455_, v___y_2466_);
lean_dec(v___x_2455_);
if (v_isShared_2448_ == 0)
{
lean_ctor_set(v___x_2447_, 1, v___x_2467_);
v___x_2469_ = v___x_2447_;
goto v_reusejp_2468_;
}
else
{
lean_object* v_reuseFailAlloc_2470_; 
v_reuseFailAlloc_2470_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2470_, 0, v_root_2441_);
lean_ctor_set(v_reuseFailAlloc_2470_, 1, v___x_2467_);
lean_ctor_set(v_reuseFailAlloc_2470_, 2, v_size_2443_);
lean_ctor_set(v_reuseFailAlloc_2470_, 3, v_tailOff_2445_);
lean_ctor_set_usize(v_reuseFailAlloc_2470_, 4, v_shift_2444_);
v___x_2469_ = v_reuseFailAlloc_2470_;
goto v_reusejp_2468_;
}
v_reusejp_2468_:
{
return v___x_2469_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__2___boxed(lean_object* v_y_2474_, lean_object* v_t_2475_, lean_object* v_i_2476_){
_start:
{
lean_object* v_res_2477_; 
v_res_2477_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__2(v_y_2474_, v_t_2475_, v_i_2476_);
lean_dec(v_i_2476_);
return v_res_2477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_addOcc___redArg___lam__0(lean_object* v_y_2478_, lean_object* v_x_2479_, lean_object* v_s_2480_){
_start:
{
lean_object* v_vars_2481_; lean_object* v_varMap_2482_; lean_object* v_varsHistory_2483_; lean_object* v_natToIntMap_2484_; lean_object* v_natDef_2485_; lean_object* v_dvds_2486_; lean_object* v_lowers_2487_; lean_object* v_uppers_2488_; lean_object* v_diseqs_2489_; lean_object* v_elimEqs_2490_; lean_object* v_active_2491_; lean_object* v_elimStack_2492_; lean_object* v_occurs_2493_; lean_object* v_assignment_2494_; lean_object* v_nextCnstrId_2495_; uint8_t v_caseSplits_2496_; lean_object* v_steps_2497_; lean_object* v_penalties_2498_; lean_object* v_numReorderRequests_2499_; lean_object* v_conflict_x3f_2500_; lean_object* v_diseqSplits_2501_; lean_object* v_divMod_2502_; uint8_t v_usedCommRing_2503_; lean_object* v_nonlinearOccs_2504_; lean_object* v___x_2506_; uint8_t v_isShared_2507_; uint8_t v_isSharedCheck_2512_; 
v_vars_2481_ = lean_ctor_get(v_s_2480_, 0);
v_varMap_2482_ = lean_ctor_get(v_s_2480_, 1);
v_varsHistory_2483_ = lean_ctor_get(v_s_2480_, 2);
v_natToIntMap_2484_ = lean_ctor_get(v_s_2480_, 3);
v_natDef_2485_ = lean_ctor_get(v_s_2480_, 4);
v_dvds_2486_ = lean_ctor_get(v_s_2480_, 5);
v_lowers_2487_ = lean_ctor_get(v_s_2480_, 6);
v_uppers_2488_ = lean_ctor_get(v_s_2480_, 7);
v_diseqs_2489_ = lean_ctor_get(v_s_2480_, 8);
v_elimEqs_2490_ = lean_ctor_get(v_s_2480_, 9);
v_active_2491_ = lean_ctor_get(v_s_2480_, 10);
v_elimStack_2492_ = lean_ctor_get(v_s_2480_, 11);
v_occurs_2493_ = lean_ctor_get(v_s_2480_, 12);
v_assignment_2494_ = lean_ctor_get(v_s_2480_, 13);
v_nextCnstrId_2495_ = lean_ctor_get(v_s_2480_, 14);
v_caseSplits_2496_ = lean_ctor_get_uint8(v_s_2480_, sizeof(void*)*22);
v_steps_2497_ = lean_ctor_get(v_s_2480_, 15);
v_penalties_2498_ = lean_ctor_get(v_s_2480_, 16);
v_numReorderRequests_2499_ = lean_ctor_get(v_s_2480_, 17);
v_conflict_x3f_2500_ = lean_ctor_get(v_s_2480_, 18);
v_diseqSplits_2501_ = lean_ctor_get(v_s_2480_, 19);
v_divMod_2502_ = lean_ctor_get(v_s_2480_, 20);
v_usedCommRing_2503_ = lean_ctor_get_uint8(v_s_2480_, sizeof(void*)*22 + 1);
v_nonlinearOccs_2504_ = lean_ctor_get(v_s_2480_, 21);
v_isSharedCheck_2512_ = !lean_is_exclusive(v_s_2480_);
if (v_isSharedCheck_2512_ == 0)
{
v___x_2506_ = v_s_2480_;
v_isShared_2507_ = v_isSharedCheck_2512_;
goto v_resetjp_2505_;
}
else
{
lean_inc(v_nonlinearOccs_2504_);
lean_inc(v_divMod_2502_);
lean_inc(v_diseqSplits_2501_);
lean_inc(v_conflict_x3f_2500_);
lean_inc(v_numReorderRequests_2499_);
lean_inc(v_penalties_2498_);
lean_inc(v_steps_2497_);
lean_inc(v_nextCnstrId_2495_);
lean_inc(v_assignment_2494_);
lean_inc(v_occurs_2493_);
lean_inc(v_elimStack_2492_);
lean_inc(v_active_2491_);
lean_inc(v_elimEqs_2490_);
lean_inc(v_diseqs_2489_);
lean_inc(v_uppers_2488_);
lean_inc(v_lowers_2487_);
lean_inc(v_dvds_2486_);
lean_inc(v_natDef_2485_);
lean_inc(v_natToIntMap_2484_);
lean_inc(v_varsHistory_2483_);
lean_inc(v_varMap_2482_);
lean_inc(v_vars_2481_);
lean_dec(v_s_2480_);
v___x_2506_ = lean_box(0);
v_isShared_2507_ = v_isSharedCheck_2512_;
goto v_resetjp_2505_;
}
v_resetjp_2505_:
{
lean_object* v___x_2508_; lean_object* v___x_2510_; 
v___x_2508_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__2(v_y_2478_, v_occurs_2493_, v_x_2479_);
if (v_isShared_2507_ == 0)
{
lean_ctor_set(v___x_2506_, 12, v___x_2508_);
v___x_2510_ = v___x_2506_;
goto v_reusejp_2509_;
}
else
{
lean_object* v_reuseFailAlloc_2511_; 
v_reuseFailAlloc_2511_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_2511_, 0, v_vars_2481_);
lean_ctor_set(v_reuseFailAlloc_2511_, 1, v_varMap_2482_);
lean_ctor_set(v_reuseFailAlloc_2511_, 2, v_varsHistory_2483_);
lean_ctor_set(v_reuseFailAlloc_2511_, 3, v_natToIntMap_2484_);
lean_ctor_set(v_reuseFailAlloc_2511_, 4, v_natDef_2485_);
lean_ctor_set(v_reuseFailAlloc_2511_, 5, v_dvds_2486_);
lean_ctor_set(v_reuseFailAlloc_2511_, 6, v_lowers_2487_);
lean_ctor_set(v_reuseFailAlloc_2511_, 7, v_uppers_2488_);
lean_ctor_set(v_reuseFailAlloc_2511_, 8, v_diseqs_2489_);
lean_ctor_set(v_reuseFailAlloc_2511_, 9, v_elimEqs_2490_);
lean_ctor_set(v_reuseFailAlloc_2511_, 10, v_active_2491_);
lean_ctor_set(v_reuseFailAlloc_2511_, 11, v_elimStack_2492_);
lean_ctor_set(v_reuseFailAlloc_2511_, 12, v___x_2508_);
lean_ctor_set(v_reuseFailAlloc_2511_, 13, v_assignment_2494_);
lean_ctor_set(v_reuseFailAlloc_2511_, 14, v_nextCnstrId_2495_);
lean_ctor_set(v_reuseFailAlloc_2511_, 15, v_steps_2497_);
lean_ctor_set(v_reuseFailAlloc_2511_, 16, v_penalties_2498_);
lean_ctor_set(v_reuseFailAlloc_2511_, 17, v_numReorderRequests_2499_);
lean_ctor_set(v_reuseFailAlloc_2511_, 18, v_conflict_x3f_2500_);
lean_ctor_set(v_reuseFailAlloc_2511_, 19, v_diseqSplits_2501_);
lean_ctor_set(v_reuseFailAlloc_2511_, 20, v_divMod_2502_);
lean_ctor_set(v_reuseFailAlloc_2511_, 21, v_nonlinearOccs_2504_);
lean_ctor_set_uint8(v_reuseFailAlloc_2511_, sizeof(void*)*22, v_caseSplits_2496_);
lean_ctor_set_uint8(v_reuseFailAlloc_2511_, sizeof(void*)*22 + 1, v_usedCommRing_2503_);
v___x_2510_ = v_reuseFailAlloc_2511_;
goto v_reusejp_2509_;
}
v_reusejp_2509_:
{
return v___x_2510_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_addOcc___redArg___lam__0___boxed(lean_object* v_y_2513_, lean_object* v_x_2514_, lean_object* v_s_2515_){
_start:
{
lean_object* v_res_2516_; 
v_res_2516_ = l_Lean_Meta_Grind_Arith_Cutsat_addOcc___redArg___lam__0(v_y_2513_, v_x_2514_, v_s_2515_);
lean_dec(v_x_2514_);
return v_res_2516_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_addOcc___redArg(lean_object* v_x_2517_, lean_object* v_y_2518_, lean_object* v_a_2519_, lean_object* v_a_2520_){
_start:
{
lean_object* v___f_2522_; lean_object* v___y_2523_; uint8_t v___y_2524_; 
lean_inc(v_x_2517_);
lean_inc(v_y_2518_);
v___f_2522_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_addOcc___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_2522_, 0, v_y_2518_);
lean_closure_set(v___f_2522_, 1, v_x_2517_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getOccursOf___redArg(v_x_2517_, v_a_2519_, v_a_2520_);
v___y_2523_ = _res.v0;
v___y_2524_ = _res.v1;
}
lean_dec(v_x_2517_);
if (v___y_2524_ == 0)
{
uint8_t v___x_2525_; 
v___x_2525_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__0___redArg(v_y_2518_, v___y_2523_);
lean_dec(v___y_2523_);
lean_dec(v_y_2518_);
if (v___x_2525_ == 0)
{
lean_object* v___x_2526_; 
v___x_2526_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2526_, v___f_2522_, v_a_2519_);
}
else
{
lean_object* v___x_2529_; uint8_t v_tag_2530_; 
lean_dec_ref(v___f_2522_);
v___x_2529_ = lean_box(0);
v_tag_2530_ = 0;
struct lean_results_1 _res = {v___x_2529_, v_tag_2530_};
return _res;
}
}
else
{
uint8_t v_tag_2531_; 
lean_dec_ref(v___f_2522_);
lean_dec(v_y_2518_);
v_tag_2531_ = 1;
struct lean_results_1 _res = {v___y_2523_, v_tag_2531_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_addOcc___redArg___boxed(lean_object* v_x_2532_, lean_object* v_y_2533_, lean_object* v_a_2534_, lean_object* v_a_2535_, lean_object* v_a_2536_){
_start:
{
lean_object* v_res_2537_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_addOcc___redArg(v_x_2532_, v_y_2533_, v_a_2534_, v_a_2535_);
v_res_2537_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2537_, 0, _res.v0);
}
lean_dec_ref(v_a_2535_);
lean_dec(v_a_2534_);
return v_res_2537_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_addOcc(lean_object* v_x_2538_, lean_object* v_y_2539_, lean_object* v_a_2540_, lean_object* v_a_2541_, lean_object* v_a_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_, lean_object* v_a_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_addOcc___redArg(v_x_2538_, v_y_2539_, v_a_2540_, v_a_2548_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_addOcc___boxed(lean_object* v_x_2553_, lean_object* v_y_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_, lean_object* v_a_2565_){
_start:
{
lean_object* v_res_2566_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_addOcc(v_x_2553_, v_y_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_, v_a_2560_, v_a_2561_, v_a_2562_, v_a_2563_, v_a_2564_);
v_res_2566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2566_, 0, _res.v0);
}
lean_dec(v_a_2564_);
lean_dec_ref(v_a_2563_);
lean_dec(v_a_2562_);
lean_dec_ref(v_a_2561_);
lean_dec(v_a_2560_);
lean_dec_ref(v_a_2559_);
lean_dec(v_a_2558_);
lean_dec_ref(v_a_2557_);
lean_dec(v_a_2556_);
lean_dec(v_a_2555_);
return v_res_2566_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__0(lean_object* v_00_u03b2_2567_, lean_object* v_k_2568_, lean_object* v_t_2569_){
_start:
{
uint8_t v___x_2570_; 
v___x_2570_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__0___redArg(v_k_2568_, v_t_2569_);
return v___x_2570_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__0___boxed(lean_object* v_00_u03b2_2571_, lean_object* v_k_2572_, lean_object* v_t_2573_){
_start:
{
uint8_t v_res_2574_; lean_object* v_r_2575_; 
v_res_2574_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__0(v_00_u03b2_2571_, v_k_2572_, v_t_2573_);
lean_dec(v_t_2573_);
lean_dec(v_k_2572_);
v_r_2575_ = lean_box(v_res_2574_);
return v_r_2575_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__1(lean_object* v_00_u03b2_2576_, lean_object* v_k_2577_, lean_object* v_v_2578_, lean_object* v_t_2579_, lean_object* v_hl_2580_){
_start:
{
lean_object* v___x_2581_; 
v___x_2581_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Cutsat_addOcc_spec__1___redArg(v_k_2577_, v_v_2578_, v_t_2579_);
return v___x_2581_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_updateOccs_go___redArg(lean_object* v_y_2582_, lean_object* v_p_2583_, lean_object* v_a_2584_, lean_object* v_a_2585_){
_start:
{
if (lean_ptr_tag(v_p_2583_) == 1)
{
lean_object* v_v_2587_; lean_object* v_p_2588_; lean_object* v___y_2589_; uint8_t v___y_2590_; 
v_v_2587_ = lean_ctor_get(v_p_2583_, 1);
lean_inc(v_v_2587_);
v_p_2588_ = lean_ctor_get(v_p_2583_, 2);
lean_inc_ref(v_p_2588_);
lean_dec_ref_known(v_p_2583_, 3);
lean_inc(v_y_2582_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_addOcc___redArg(v_v_2587_, v_y_2582_, v_a_2584_, v_a_2585_);
v___y_2589_ = _res.v0;
v___y_2590_ = _res.v1;
}
if (v___y_2590_ == 0)
{
lean_dec(v___y_2589_);
v_p_2583_ = v_p_2588_;
goto _start;
}
else
{
lean_dec_ref(v_p_2588_);
lean_dec(v_y_2582_);
struct lean_results_1 _res = {v___y_2589_, v___y_2590_};
return _res;
}
}
else
{
lean_object* v___x_2593_; uint8_t v_tag_2594_; 
lean_dec_ref(v_p_2583_);
lean_dec(v_y_2582_);
v___x_2593_ = lean_box(0);
v_tag_2594_ = 0;
struct lean_results_1 _res = {v___x_2593_, v_tag_2594_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_updateOccs_go___redArg___boxed(lean_object* v_y_2595_, lean_object* v_p_2596_, lean_object* v_a_2597_, lean_object* v_a_2598_, lean_object* v_a_2599_){
_start:
{
lean_object* v_res_2600_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_updateOccs_go___redArg(v_y_2595_, v_p_2596_, v_a_2597_, v_a_2598_);
v_res_2600_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2600_, 0, _res.v0);
}
lean_dec_ref(v_a_2598_);
lean_dec(v_a_2597_);
return v_res_2600_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_updateOccs_go(lean_object* v_y_2601_, lean_object* v_p_2602_, lean_object* v_a_2603_, lean_object* v_a_2604_, lean_object* v_a_2605_, lean_object* v_a_2606_, lean_object* v_a_2607_, lean_object* v_a_2608_, lean_object* v_a_2609_, lean_object* v_a_2610_, lean_object* v_a_2611_, lean_object* v_a_2612_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_updateOccs_go___redArg(v_y_2601_, v_p_2602_, v_a_2603_, v_a_2611_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_updateOccs_go___boxed(lean_object* v_y_2616_, lean_object* v_p_2617_, lean_object* v_a_2618_, lean_object* v_a_2619_, lean_object* v_a_2620_, lean_object* v_a_2621_, lean_object* v_a_2622_, lean_object* v_a_2623_, lean_object* v_a_2624_, lean_object* v_a_2625_, lean_object* v_a_2626_, lean_object* v_a_2627_, lean_object* v_a_2628_){
_start:
{
lean_object* v_res_2629_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_updateOccs_go(v_y_2616_, v_p_2617_, v_a_2618_, v_a_2619_, v_a_2620_, v_a_2621_, v_a_2622_, v_a_2623_, v_a_2624_, v_a_2625_, v_a_2626_, v_a_2627_);
v_res_2629_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2629_, 0, _res.v0);
}
lean_dec(v_a_2627_);
lean_dec_ref(v_a_2626_);
lean_dec(v_a_2625_);
lean_dec_ref(v_a_2624_);
lean_dec(v_a_2623_);
lean_dec_ref(v_a_2622_);
lean_dec(v_a_2621_);
lean_dec_ref(v_a_2620_);
lean_dec(v_a_2619_);
lean_dec(v_a_2618_);
return v_res_2629_;
}
}
static lean_object* _init_l_Int_Internal_Linear_Poly_updateOccs___redArg___closed__1(void){
_start:
{
lean_object* v___x_2631_; lean_object* v___x_2632_; 
v___x_2631_ = ((lean_object*)(l_Int_Internal_Linear_Poly_updateOccs___redArg___closed__0));
v___x_2632_ = l_Lean_stringToMessageData(v___x_2631_);
return v___x_2632_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_updateOccs___redArg(lean_object* v_p_2633_, lean_object* v_a_2634_, lean_object* v_a_2635_, lean_object* v_a_2636_, lean_object* v_a_2637_, lean_object* v_a_2638_){
_start:
{
if (lean_ptr_tag(v_p_2633_) == 1)
{
lean_object* v_v_2640_; lean_object* v_p_2641_; 
v_v_2640_ = lean_ctor_get(v_p_2633_, 1);
lean_inc(v_v_2640_);
v_p_2641_ = lean_ctor_get(v_p_2633_, 2);
lean_inc_ref(v_p_2641_);
lean_dec_ref_known(v_p_2633_, 3);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_updateOccs_go___redArg(v_v_2640_, v_p_2641_, v_a_2634_, v_a_2637_);
}
else
{
lean_object* v___x_2644_; 
lean_dec_ref(v_p_2633_);
v___x_2644_ = lean_obj_once(&l_Int_Internal_Linear_Poly_updateOccs___redArg___closed__1, &l_Int_Internal_Linear_Poly_updateOccs___redArg___closed__1_once, _init_l_Int_Internal_Linear_Poly_updateOccs___redArg___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_throwUnexpected_spec__0___redArg(v___x_2644_, v_a_2635_, v_a_2636_, v_a_2637_, v_a_2638_);
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_updateOccs___redArg___boxed(lean_object* v_p_2647_, lean_object* v_a_2648_, lean_object* v_a_2649_, lean_object* v_a_2650_, lean_object* v_a_2651_, lean_object* v_a_2652_, lean_object* v_a_2653_){
_start:
{
lean_object* v_res_2654_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_updateOccs___redArg(v_p_2647_, v_a_2648_, v_a_2649_, v_a_2650_, v_a_2651_, v_a_2652_);
v_res_2654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2654_, 0, _res.v0);
}
lean_dec(v_a_2652_);
lean_dec_ref(v_a_2651_);
lean_dec(v_a_2650_);
lean_dec_ref(v_a_2649_);
lean_dec(v_a_2648_);
return v_res_2654_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_updateOccs(lean_object* v_p_2655_, lean_object* v_a_2656_, lean_object* v_a_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_, lean_object* v_a_2660_, lean_object* v_a_2661_, lean_object* v_a_2662_, lean_object* v_a_2663_, lean_object* v_a_2664_, lean_object* v_a_2665_){
_start:
{
return l_Int_Internal_Linear_Poly_updateOccs___redArg(v_p_2655_, v_a_2656_, v_a_2662_, v_a_2663_, v_a_2664_, v_a_2665_);
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_updateOccs___boxed(lean_object* v_p_2669_, lean_object* v_a_2670_, lean_object* v_a_2671_, lean_object* v_a_2672_, lean_object* v_a_2673_, lean_object* v_a_2674_, lean_object* v_a_2675_, lean_object* v_a_2676_, lean_object* v_a_2677_, lean_object* v_a_2678_, lean_object* v_a_2679_, lean_object* v_a_2680_){
_start:
{
lean_object* v_res_2681_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_updateOccs(v_p_2669_, v_a_2670_, v_a_2671_, v_a_2672_, v_a_2673_, v_a_2674_, v_a_2675_, v_a_2676_, v_a_2677_, v_a_2678_, v_a_2679_);
v_res_2681_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2681_, 0, _res.v0);
}
lean_dec(v_a_2679_);
lean_dec_ref(v_a_2678_);
lean_dec(v_a_2677_);
lean_dec_ref(v_a_2676_);
lean_dec(v_a_2675_);
lean_dec_ref(v_a_2674_);
lean_dec(v_a_2673_);
lean_dec_ref(v_a_2672_);
lean_dec(v_a_2671_);
lean_dec(v_a_2670_);
return v_res_2681_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_eval_x3f_go_spec__0(lean_object* v_a_2682_){
_start:
{
lean_object* v___x_2683_; 
v___x_2683_ = l_Rat_ofInt(v_a_2682_);
return v___x_2683_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_eval_x3f_go(lean_object* v_a_2684_, lean_object* v_v_2685_, lean_object* v_a_2686_){
_start:
{
if (lean_ptr_tag(v_a_2686_) == 0)
{
lean_object* v_k_2687_; lean_object* v___x_2689_; uint8_t v_isShared_2690_; uint8_t v_isSharedCheck_2696_; 
v_k_2687_ = lean_ctor_get(v_a_2686_, 0);
v_isSharedCheck_2696_ = !lean_is_exclusive(v_a_2686_);
if (v_isSharedCheck_2696_ == 0)
{
v___x_2689_ = v_a_2686_;
v_isShared_2690_ = v_isSharedCheck_2696_;
goto v_resetjp_2688_;
}
else
{
lean_inc(v_k_2687_);
lean_dec(v_a_2686_);
v___x_2689_ = lean_box(0);
v_isShared_2690_ = v_isSharedCheck_2696_;
goto v_resetjp_2688_;
}
v_resetjp_2688_:
{
lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2694_; 
v___x_2691_ = l_Rat_ofInt(v_k_2687_);
v___x_2692_ = l_Rat_add(v_v_2685_, v___x_2691_);
if (v_isShared_2690_ == 0)
{
lean_ctor_set_tag(v___x_2689_, 1);
lean_ctor_set(v___x_2689_, 0, v___x_2692_);
v___x_2694_ = v___x_2689_;
goto v_reusejp_2693_;
}
else
{
lean_object* v_reuseFailAlloc_2695_; 
v_reuseFailAlloc_2695_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2695_, 0, v___x_2692_);
v___x_2694_ = v_reuseFailAlloc_2695_;
goto v_reusejp_2693_;
}
v_reusejp_2693_:
{
return v___x_2694_;
}
}
}
else
{
lean_object* v_k_2697_; lean_object* v_v_2698_; lean_object* v_p_2699_; lean_object* v_size_2700_; uint8_t v___x_2701_; 
v_k_2697_ = lean_ctor_get(v_a_2686_, 0);
lean_inc(v_k_2697_);
v_v_2698_ = lean_ctor_get(v_a_2686_, 1);
lean_inc(v_v_2698_);
v_p_2699_ = lean_ctor_get(v_a_2686_, 2);
lean_inc_ref(v_p_2699_);
lean_dec_ref_known(v_a_2686_, 3);
v_size_2700_ = lean_ctor_get(v_a_2684_, 2);
v___x_2701_ = lean_nat_dec_lt(v_v_2698_, v_size_2700_);
if (v___x_2701_ == 0)
{
lean_object* v___x_2702_; 
lean_dec_ref(v_p_2699_);
lean_dec(v_v_2698_);
lean_dec(v_k_2697_);
lean_dec_ref(v_v_2685_);
v___x_2702_ = lean_box(0);
return v___x_2702_;
}
else
{
lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; 
v___x_2703_ = l_instInhabitedRat;
v___x_2704_ = l_Rat_ofInt(v_k_2697_);
v___x_2705_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2703_, v_a_2684_, v_v_2698_);
lean_dec(v_v_2698_);
v___x_2706_ = l_Rat_mul(v___x_2704_, v___x_2705_);
lean_dec_ref(v___x_2704_);
v___x_2707_ = l_Rat_add(v_v_2685_, v___x_2706_);
v_v_2685_ = v___x_2707_;
v_a_2686_ = v_p_2699_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_eval_x3f_go___boxed(lean_object* v_a_2709_, lean_object* v_v_2710_, lean_object* v_a_2711_){
_start:
{
lean_object* v_res_2712_; 
v_res_2712_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_eval_x3f_go(v_a_2709_, v_v_2710_, v_a_2711_);
lean_dec_ref(v_a_2709_);
return v_res_2712_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Int_Internal_Linear_Poly_eval_x3f_spec__0(lean_object* v_a_2713_){
_start:
{
lean_object* v___x_2714_; lean_object* v___x_2715_; 
v___x_2714_ = lean_nat_to_int(v_a_2713_);
v___x_2715_ = l_Rat_ofInt(v___x_2714_);
return v___x_2715_;
}
}
static lean_object* _init_l_Int_Internal_Linear_Poly_eval_x3f___redArg___closed__0(void){
_start:
{
lean_object* v___x_2716_; lean_object* v___x_2717_; 
v___x_2716_ = lean_unsigned_to_nat(0u);
v___x_2717_ = l_Nat_cast___at___00Int_Internal_Linear_Poly_eval_x3f_spec__0(v___x_2716_);
return v___x_2717_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_eval_x3f___redArg(lean_object* v_p_2718_, lean_object* v_a_2719_, lean_object* v_a_2720_){
_start:
{
lean_object* v___y_2722_; uint8_t v___y_2723_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_2719_, v_a_2720_);
v___y_2722_ = _res.v0;
v___y_2723_ = _res.v1;
}
if (v___y_2723_ == 0)
{
lean_object* v_assignment_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; uint8_t v_tag_2727_; 
v_assignment_2724_ = lean_ctor_get(v___y_2722_, 13);
lean_inc_ref(v_assignment_2724_);
lean_dec(v___y_2722_);
v___x_2725_ = lean_obj_once(&l_Int_Internal_Linear_Poly_eval_x3f___redArg___closed__0, &l_Int_Internal_Linear_Poly_eval_x3f___redArg___closed__0_once, _init_l_Int_Internal_Linear_Poly_eval_x3f___redArg___closed__0);
v___x_2726_ = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util_0__Int_Internal_Linear_Poly_eval_x3f_go(v_assignment_2724_, v___x_2725_, v_p_2718_);
lean_dec_ref(v_assignment_2724_);
v_tag_2727_ = 0;
struct lean_results_1 _res = {v___x_2726_, v_tag_2727_};
return _res;
}
else
{
uint8_t v_tag_2728_; 
lean_dec_ref(v_p_2718_);
v_tag_2728_ = 1;
struct lean_results_1 _res = {v___y_2722_, v_tag_2728_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_eval_x3f___redArg___boxed(lean_object* v_p_2729_, lean_object* v_a_2730_, lean_object* v_a_2731_, lean_object* v_a_2732_){
_start:
{
lean_object* v_res_2733_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_eval_x3f___redArg(v_p_2729_, v_a_2730_, v_a_2731_);
v_res_2733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2733_, 0, _res.v0);
}
lean_dec_ref(v_a_2731_);
lean_dec(v_a_2730_);
return v_res_2733_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_eval_x3f(lean_object* v_p_2734_, lean_object* v_a_2735_, lean_object* v_a_2736_, lean_object* v_a_2737_, lean_object* v_a_2738_, lean_object* v_a_2739_, lean_object* v_a_2740_, lean_object* v_a_2741_, lean_object* v_a_2742_, lean_object* v_a_2743_, lean_object* v_a_2744_){
_start:
{
return l_Int_Internal_Linear_Poly_eval_x3f___redArg(v_p_2734_, v_a_2735_, v_a_2743_);
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_eval_x3f___boxed(lean_object* v_p_2748_, lean_object* v_a_2749_, lean_object* v_a_2750_, lean_object* v_a_2751_, lean_object* v_a_2752_, lean_object* v_a_2753_, lean_object* v_a_2754_, lean_object* v_a_2755_, lean_object* v_a_2756_, lean_object* v_a_2757_, lean_object* v_a_2758_, lean_object* v_a_2759_){
_start:
{
lean_object* v_res_2760_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_eval_x3f(v_p_2748_, v_a_2749_, v_a_2750_, v_a_2751_, v_a_2752_, v_a_2753_, v_a_2754_, v_a_2755_, v_a_2756_, v_a_2757_, v_a_2758_);
v_res_2760_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2760_, 0, _res.v0);
}
lean_dec(v_a_2758_);
lean_dec_ref(v_a_2757_);
lean_dec(v_a_2756_);
lean_dec_ref(v_a_2755_);
lean_dec(v_a_2754_);
lean_dec_ref(v_a_2753_);
lean_dec(v_a_2752_);
lean_dec_ref(v_a_2751_);
lean_dec(v_a_2750_);
lean_dec(v_a_2749_);
return v_res_2760_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_isUnsat(lean_object* v_c_2761_){
_start:
{
lean_object* v_p_2762_; uint8_t v___x_2763_; 
v_p_2762_ = lean_ctor_get(v_c_2761_, 0);
v___x_2763_ = l_Int_Internal_Linear_Poly_isUnsatLe(v_p_2762_);
return v___x_2763_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_isUnsat___boxed(lean_object* v_c_2764_){
_start:
{
uint8_t v_res_2765_; lean_object* v_r_2766_; 
v_res_2765_ = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_isUnsat(v_c_2764_);
lean_dec_ref(v_c_2764_);
v_r_2766_ = lean_box(v_res_2765_);
return v_r_2766_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_isUnsat(lean_object* v_c_2767_){
_start:
{
lean_object* v_d_2768_; lean_object* v_p_2769_; uint8_t v___x_2770_; 
v_d_2768_ = lean_ctor_get(v_c_2767_, 0);
lean_inc(v_d_2768_);
v_p_2769_ = lean_ctor_get(v_c_2767_, 1);
lean_inc_ref(v_p_2769_);
lean_dec_ref(v_c_2767_);
v___x_2770_ = l_Int_Internal_Linear_Poly_isUnsatDvd(v_d_2768_, v_p_2769_);
lean_dec_ref(v_p_2769_);
return v___x_2770_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_isUnsat___boxed(lean_object* v_c_2771_){
_start:
{
uint8_t v_res_2772_; lean_object* v_r_2773_; 
v_res_2772_ = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_isUnsat(v_c_2771_);
v_r_2773_ = lean_box(v_res_2772_);
return v_r_2773_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_satisfied___redArg(lean_object* v_c_2774_, lean_object* v_a_2775_, lean_object* v_a_2776_){
_start:
{
lean_object* v_d_2778_; lean_object* v_p_2779_; lean_object* v___y_2780_; uint8_t v___y_2781_; 
v_d_2778_ = lean_ctor_get(v_c_2774_, 0);
lean_inc(v_d_2778_);
v_p_2779_ = lean_ctor_get(v_c_2774_, 1);
lean_inc_ref(v_p_2779_);
lean_dec_ref(v_c_2774_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_eval_x3f___redArg(v_p_2779_, v_a_2775_, v_a_2776_);
v___y_2780_ = _res.v0;
v___y_2781_ = _res.v1;
}
if (v___y_2781_ == 0)
{
if (lean_obj_tag(v___y_2780_) == 1)
{
lean_object* v_val_2782_; lean_object* v_num_2783_; lean_object* v_den_2784_; lean_object* v___x_2785_; uint8_t v___x_2786_; 
v_val_2782_ = lean_ctor_get(v___y_2780_, 0);
lean_inc(v_val_2782_);
lean_dec_ref_known(v___y_2780_, 1);
v_num_2783_ = lean_ctor_get(v_val_2782_, 0);
lean_inc(v_num_2783_);
v_den_2784_ = lean_ctor_get(v_val_2782_, 1);
lean_inc(v_den_2784_);
lean_dec(v_val_2782_);
v___x_2785_ = lean_unsigned_to_nat(1u);
v___x_2786_ = lean_nat_dec_eq(v_den_2784_, v___x_2785_);
lean_dec(v_den_2784_);
if (v___x_2786_ == 0)
{
uint8_t v___x_2787_; uint8_t v_tag_2788_; lean_object* v___x_2789_; 
lean_dec(v_num_2783_);
lean_dec(v_d_2778_);
v___x_2787_ = 0;
v_tag_2788_ = 0;
v___x_2789_ = lean_box(v___x_2787_);
struct lean_results_1 _res = {v___x_2789_, v_tag_2788_};
return _res;
}
else
{
lean_object* v___x_2790_; lean_object* v___x_2791_; uint8_t v___x_2792_; uint8_t v___x_2793_; uint8_t v_tag_2794_; lean_object* v___x_2795_; 
v___x_2790_ = lean_int_emod(v_num_2783_, v_d_2778_);
lean_dec(v_d_2778_);
lean_dec(v_num_2783_);
v___x_2791_ = lean_obj_once(&l_Int_Internal_Linear_Poly_isZero___closed__0, &l_Int_Internal_Linear_Poly_isZero___closed__0_once, _init_l_Int_Internal_Linear_Poly_isZero___closed__0);
v___x_2792_ = lean_int_dec_eq(v___x_2790_, v___x_2791_);
lean_dec(v___x_2790_);
v___x_2793_ = l_Lean_Bool_toLBool(v___x_2792_);
v_tag_2794_ = 0;
v___x_2795_ = lean_box(v___x_2793_);
struct lean_results_1 _res = {v___x_2795_, v_tag_2794_};
return _res;
}
}
else
{
uint8_t v___x_2796_; uint8_t v_tag_2797_; lean_object* v___x_2798_; 
lean_dec(v___y_2780_);
lean_dec(v_d_2778_);
v___x_2796_ = 2;
v_tag_2797_ = 0;
v___x_2798_ = lean_box(v___x_2796_);
struct lean_results_1 _res = {v___x_2798_, v_tag_2797_};
return _res;
}
}
else
{
uint8_t v_tag_2799_; 
lean_dec(v_d_2778_);
v_tag_2799_ = 1;
struct lean_results_1 _res = {v___y_2780_, v_tag_2799_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_satisfied___redArg___boxed(lean_object* v_c_2800_, lean_object* v_a_2801_, lean_object* v_a_2802_, lean_object* v_a_2803_){
_start:
{
lean_object* v_res_2804_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_satisfied___redArg(v_c_2800_, v_a_2801_, v_a_2802_);
v_res_2804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2804_, 0, _res.v0);
}
lean_dec_ref(v_a_2802_);
lean_dec(v_a_2801_);
return v_res_2804_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_satisfied(lean_object* v_c_2805_, lean_object* v_a_2806_, lean_object* v_a_2807_, lean_object* v_a_2808_, lean_object* v_a_2809_, lean_object* v_a_2810_, lean_object* v_a_2811_, lean_object* v_a_2812_, lean_object* v_a_2813_, lean_object* v_a_2814_, lean_object* v_a_2815_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_satisfied___redArg(v_c_2805_, v_a_2806_, v_a_2814_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_satisfied___boxed(lean_object* v_c_2819_, lean_object* v_a_2820_, lean_object* v_a_2821_, lean_object* v_a_2822_, lean_object* v_a_2823_, lean_object* v_a_2824_, lean_object* v_a_2825_, lean_object* v_a_2826_, lean_object* v_a_2827_, lean_object* v_a_2828_, lean_object* v_a_2829_, lean_object* v_a_2830_){
_start:
{
lean_object* v_res_2831_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_satisfied(v_c_2819_, v_a_2820_, v_a_2821_, v_a_2822_, v_a_2823_, v_a_2824_, v_a_2825_, v_a_2826_, v_a_2827_, v_a_2828_, v_a_2829_);
v_res_2831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2831_, 0, _res.v0);
}
lean_dec(v_a_2829_);
lean_dec_ref(v_a_2828_);
lean_dec(v_a_2827_);
lean_dec_ref(v_a_2826_);
lean_dec(v_a_2825_);
lean_dec_ref(v_a_2824_);
lean_dec(v_a_2823_);
lean_dec_ref(v_a_2822_);
lean_dec(v_a_2821_);
lean_dec(v_a_2820_);
return v_res_2831_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_satisfiedLe___redArg(lean_object* v_p_2832_, lean_object* v_a_2833_, lean_object* v_a_2834_){
_start:
{
lean_object* v___y_2836_; uint8_t v___y_2837_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_eval_x3f___redArg(v_p_2832_, v_a_2833_, v_a_2834_);
v___y_2836_ = _res.v0;
v___y_2837_ = _res.v1;
}
if (v___y_2837_ == 0)
{
if (lean_obj_tag(v___y_2836_) == 1)
{
lean_object* v_val_2838_; lean_object* v___x_2839_; uint8_t v___x_2840_; uint8_t v___x_2841_; uint8_t v_tag_2842_; lean_object* v___x_2843_; 
v_val_2838_ = lean_ctor_get(v___y_2836_, 0);
lean_inc(v_val_2838_);
lean_dec_ref_known(v___y_2836_, 1);
v___x_2839_ = lean_obj_once(&l_Int_Internal_Linear_Poly_eval_x3f___redArg___closed__0, &l_Int_Internal_Linear_Poly_eval_x3f___redArg___closed__0_once, _init_l_Int_Internal_Linear_Poly_eval_x3f___redArg___closed__0);
v___x_2840_ = l_Rat_instDecidableLe(v_val_2838_, v___x_2839_);
v___x_2841_ = l_Lean_Bool_toLBool(v___x_2840_);
v_tag_2842_ = 0;
v___x_2843_ = lean_box(v___x_2841_);
struct lean_results_1 _res = {v___x_2843_, v_tag_2842_};
return _res;
}
else
{
uint8_t v___x_2844_; uint8_t v_tag_2845_; lean_object* v___x_2846_; 
lean_dec(v___y_2836_);
v___x_2844_ = 2;
v_tag_2845_ = 0;
v___x_2846_ = lean_box(v___x_2844_);
struct lean_results_1 _res = {v___x_2846_, v_tag_2845_};
return _res;
}
}
else
{
uint8_t v_tag_2847_; 
v_tag_2847_ = 1;
struct lean_results_1 _res = {v___y_2836_, v_tag_2847_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_satisfiedLe___redArg___boxed(lean_object* v_p_2848_, lean_object* v_a_2849_, lean_object* v_a_2850_, lean_object* v_a_2851_){
_start:
{
lean_object* v_res_2852_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_satisfiedLe___redArg(v_p_2848_, v_a_2849_, v_a_2850_);
v_res_2852_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2852_, 0, _res.v0);
}
lean_dec_ref(v_a_2850_);
lean_dec(v_a_2849_);
return v_res_2852_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_satisfiedLe(lean_object* v_p_2853_, lean_object* v_a_2854_, lean_object* v_a_2855_, lean_object* v_a_2856_, lean_object* v_a_2857_, lean_object* v_a_2858_, lean_object* v_a_2859_, lean_object* v_a_2860_, lean_object* v_a_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_){
_start:
{
return l_Int_Internal_Linear_Poly_satisfiedLe___redArg(v_p_2853_, v_a_2854_, v_a_2862_);
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_satisfiedLe___boxed(lean_object* v_p_2867_, lean_object* v_a_2868_, lean_object* v_a_2869_, lean_object* v_a_2870_, lean_object* v_a_2871_, lean_object* v_a_2872_, lean_object* v_a_2873_, lean_object* v_a_2874_, lean_object* v_a_2875_, lean_object* v_a_2876_, lean_object* v_a_2877_, lean_object* v_a_2878_){
_start:
{
lean_object* v_res_2879_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_satisfiedLe(v_p_2867_, v_a_2868_, v_a_2869_, v_a_2870_, v_a_2871_, v_a_2872_, v_a_2873_, v_a_2874_, v_a_2875_, v_a_2876_, v_a_2877_);
v_res_2879_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2879_, 0, _res.v0);
}
lean_dec(v_a_2877_);
lean_dec_ref(v_a_2876_);
lean_dec(v_a_2875_);
lean_dec_ref(v_a_2874_);
lean_dec(v_a_2873_);
lean_dec_ref(v_a_2872_);
lean_dec(v_a_2871_);
lean_dec_ref(v_a_2870_);
lean_dec(v_a_2869_);
lean_dec(v_a_2868_);
return v_res_2879_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_satisfied___redArg(lean_object* v_c_2880_, lean_object* v_a_2881_, lean_object* v_a_2882_){
_start:
{
lean_object* v_p_2884_; 
v_p_2884_ = lean_ctor_get(v_c_2880_, 0);
lean_inc_ref(v_p_2884_);
lean_dec_ref(v_c_2880_);
return l_Int_Internal_Linear_Poly_satisfiedLe___redArg(v_p_2884_, v_a_2881_, v_a_2882_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_satisfied___redArg___boxed(lean_object* v_c_2887_, lean_object* v_a_2888_, lean_object* v_a_2889_, lean_object* v_a_2890_){
_start:
{
lean_object* v_res_2891_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_satisfied___redArg(v_c_2887_, v_a_2888_, v_a_2889_);
v_res_2891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2891_, 0, _res.v0);
}
lean_dec_ref(v_a_2889_);
lean_dec(v_a_2888_);
return v_res_2891_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_satisfied(lean_object* v_c_2892_, lean_object* v_a_2893_, lean_object* v_a_2894_, lean_object* v_a_2895_, lean_object* v_a_2896_, lean_object* v_a_2897_, lean_object* v_a_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_, lean_object* v_a_2901_, lean_object* v_a_2902_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_satisfied___redArg(v_c_2892_, v_a_2893_, v_a_2901_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_satisfied___boxed(lean_object* v_c_2906_, lean_object* v_a_2907_, lean_object* v_a_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_, lean_object* v_a_2911_, lean_object* v_a_2912_, lean_object* v_a_2913_, lean_object* v_a_2914_, lean_object* v_a_2915_, lean_object* v_a_2916_, lean_object* v_a_2917_){
_start:
{
lean_object* v_res_2918_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_satisfied(v_c_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_, v_a_2911_, v_a_2912_, v_a_2913_, v_a_2914_, v_a_2915_, v_a_2916_);
v_res_2918_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2918_, 0, _res.v0);
}
lean_dec(v_a_2916_);
lean_dec_ref(v_a_2915_);
lean_dec(v_a_2914_);
lean_dec_ref(v_a_2913_);
lean_dec(v_a_2912_);
lean_dec_ref(v_a_2911_);
lean_dec(v_a_2910_);
lean_dec_ref(v_a_2909_);
lean_dec(v_a_2908_);
lean_dec(v_a_2907_);
return v_res_2918_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_satisfied___redArg(lean_object* v_c_2919_, lean_object* v_a_2920_, lean_object* v_a_2921_){
_start:
{
lean_object* v_p_2923_; lean_object* v___y_2924_; uint8_t v___y_2925_; 
v_p_2923_ = lean_ctor_get(v_c_2919_, 0);
lean_inc_ref(v_p_2923_);
lean_dec_ref(v_c_2919_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_eval_x3f___redArg(v_p_2923_, v_a_2920_, v_a_2921_);
v___y_2924_ = _res.v0;
v___y_2925_ = _res.v1;
}
if (v___y_2925_ == 0)
{
uint8_t v___y_2927_; 
if (lean_obj_tag(v___y_2924_) == 1)
{
lean_object* v_val_2931_; lean_object* v___x_2932_; uint8_t v___x_2933_; 
v_val_2931_ = lean_ctor_get(v___y_2924_, 0);
lean_inc(v_val_2931_);
lean_dec_ref_known(v___y_2924_, 1);
v___x_2932_ = lean_obj_once(&l_Int_Internal_Linear_Poly_eval_x3f___redArg___closed__0, &l_Int_Internal_Linear_Poly_eval_x3f___redArg___closed__0_once, _init_l_Int_Internal_Linear_Poly_eval_x3f___redArg___closed__0);
v___x_2933_ = l_instDecidableEqRat_decEq(v_val_2931_, v___x_2932_);
lean_dec(v_val_2931_);
if (v___x_2933_ == 0)
{
uint8_t v___x_2934_; 
v___x_2934_ = 1;
v___y_2927_ = v___x_2934_;
goto v___jp_2926_;
}
else
{
uint8_t v___x_2935_; 
v___x_2935_ = 0;
v___y_2927_ = v___x_2935_;
goto v___jp_2926_;
}
}
else
{
uint8_t v___x_2936_; uint8_t v_tag_2937_; lean_object* v___x_2938_; 
lean_dec(v___y_2924_);
v___x_2936_ = 2;
v_tag_2937_ = 0;
v___x_2938_ = lean_box(v___x_2936_);
struct lean_results_1 _res = {v___x_2938_, v_tag_2937_};
return _res;
}
v___jp_2926_:
{
uint8_t v___x_2928_; uint8_t v_tag_2929_; lean_object* v___x_2930_; 
v___x_2928_ = l_Lean_Bool_toLBool(v___y_2927_);
v_tag_2929_ = 0;
v___x_2930_ = lean_box(v___x_2928_);
struct lean_results_1 _res = {v___x_2930_, v_tag_2929_};
return _res;
}
}
else
{
uint8_t v_tag_2939_; 
v_tag_2939_ = 1;
struct lean_results_1 _res = {v___y_2924_, v_tag_2939_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_satisfied___redArg___boxed(lean_object* v_c_2940_, lean_object* v_a_2941_, lean_object* v_a_2942_, lean_object* v_a_2943_){
_start:
{
lean_object* v_res_2944_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_satisfied___redArg(v_c_2940_, v_a_2941_, v_a_2942_);
v_res_2944_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2944_, 0, _res.v0);
}
lean_dec_ref(v_a_2942_);
lean_dec(v_a_2941_);
return v_res_2944_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_satisfied(lean_object* v_c_2945_, lean_object* v_a_2946_, lean_object* v_a_2947_, lean_object* v_a_2948_, lean_object* v_a_2949_, lean_object* v_a_2950_, lean_object* v_a_2951_, lean_object* v_a_2952_, lean_object* v_a_2953_, lean_object* v_a_2954_, lean_object* v_a_2955_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_satisfied___redArg(v_c_2945_, v_a_2946_, v_a_2954_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_satisfied___boxed(lean_object* v_c_2959_, lean_object* v_a_2960_, lean_object* v_a_2961_, lean_object* v_a_2962_, lean_object* v_a_2963_, lean_object* v_a_2964_, lean_object* v_a_2965_, lean_object* v_a_2966_, lean_object* v_a_2967_, lean_object* v_a_2968_, lean_object* v_a_2969_, lean_object* v_a_2970_){
_start:
{
lean_object* v_res_2971_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_satisfied(v_c_2959_, v_a_2960_, v_a_2961_, v_a_2962_, v_a_2963_, v_a_2964_, v_a_2965_, v_a_2966_, v_a_2967_, v_a_2968_, v_a_2969_);
v_res_2971_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2971_, 0, _res.v0);
}
lean_dec(v_a_2969_);
lean_dec_ref(v_a_2968_);
lean_dec(v_a_2967_);
lean_dec_ref(v_a_2966_);
lean_dec(v_a_2965_);
lean_dec_ref(v_a_2964_);
lean_dec(v_a_2963_);
lean_dec_ref(v_a_2962_);
lean_dec(v_a_2961_);
lean_dec(v_a_2960_);
return v_res_2971_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_satisfied___redArg(lean_object* v_c_2972_, lean_object* v_a_2973_, lean_object* v_a_2974_){
_start:
{
lean_object* v_p_2976_; lean_object* v___y_2977_; uint8_t v___y_2978_; 
v_p_2976_ = lean_ctor_get(v_c_2972_, 0);
lean_inc_ref(v_p_2976_);
lean_dec_ref(v_c_2972_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_eval_x3f___redArg(v_p_2976_, v_a_2973_, v_a_2974_);
v___y_2977_ = _res.v0;
v___y_2978_ = _res.v1;
}
if (v___y_2978_ == 0)
{
if (lean_obj_tag(v___y_2977_) == 1)
{
lean_object* v_val_2979_; lean_object* v___x_2980_; uint8_t v___x_2981_; uint8_t v___x_2982_; uint8_t v_tag_2983_; lean_object* v___x_2984_; 
v_val_2979_ = lean_ctor_get(v___y_2977_, 0);
lean_inc(v_val_2979_);
lean_dec_ref_known(v___y_2977_, 1);
v___x_2980_ = lean_obj_once(&l_Int_Internal_Linear_Poly_eval_x3f___redArg___closed__0, &l_Int_Internal_Linear_Poly_eval_x3f___redArg___closed__0_once, _init_l_Int_Internal_Linear_Poly_eval_x3f___redArg___closed__0);
v___x_2981_ = l_instDecidableEqRat_decEq(v_val_2979_, v___x_2980_);
lean_dec(v_val_2979_);
v___x_2982_ = l_Lean_Bool_toLBool(v___x_2981_);
v_tag_2983_ = 0;
v___x_2984_ = lean_box(v___x_2982_);
struct lean_results_1 _res = {v___x_2984_, v_tag_2983_};
return _res;
}
else
{
uint8_t v___x_2985_; uint8_t v_tag_2986_; lean_object* v___x_2987_; 
lean_dec(v___y_2977_);
v___x_2985_ = 2;
v_tag_2986_ = 0;
v___x_2987_ = lean_box(v___x_2985_);
struct lean_results_1 _res = {v___x_2987_, v_tag_2986_};
return _res;
}
}
else
{
uint8_t v_tag_2988_; 
v_tag_2988_ = 1;
struct lean_results_1 _res = {v___y_2977_, v_tag_2988_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_satisfied___redArg___boxed(lean_object* v_c_2989_, lean_object* v_a_2990_, lean_object* v_a_2991_, lean_object* v_a_2992_){
_start:
{
lean_object* v_res_2993_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_satisfied___redArg(v_c_2989_, v_a_2990_, v_a_2991_);
v_res_2993_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2993_, 0, _res.v0);
}
lean_dec_ref(v_a_2991_);
lean_dec(v_a_2990_);
return v_res_2993_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_satisfied(lean_object* v_c_2994_, lean_object* v_a_2995_, lean_object* v_a_2996_, lean_object* v_a_2997_, lean_object* v_a_2998_, lean_object* v_a_2999_, lean_object* v_a_3000_, lean_object* v_a_3001_, lean_object* v_a_3002_, lean_object* v_a_3003_, lean_object* v_a_3004_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_satisfied___redArg(v_c_2994_, v_a_2995_, v_a_3003_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_satisfied___boxed(lean_object* v_c_3008_, lean_object* v_a_3009_, lean_object* v_a_3010_, lean_object* v_a_3011_, lean_object* v_a_3012_, lean_object* v_a_3013_, lean_object* v_a_3014_, lean_object* v_a_3015_, lean_object* v_a_3016_, lean_object* v_a_3017_, lean_object* v_a_3018_, lean_object* v_a_3019_){
_start:
{
lean_object* v_res_3020_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_satisfied(v_c_3008_, v_a_3009_, v_a_3010_, v_a_3011_, v_a_3012_, v_a_3013_, v_a_3014_, v_a_3015_, v_a_3016_, v_a_3017_, v_a_3018_);
v_res_3020_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3020_, 0, _res.v0);
}
lean_dec(v_a_3018_);
lean_dec_ref(v_a_3017_);
lean_dec(v_a_3016_);
lean_dec_ref(v_a_3015_);
lean_dec(v_a_3014_);
lean_dec_ref(v_a_3013_);
lean_dec(v_a_3012_);
lean_dec_ref(v_a_3011_);
lean_dec(v_a_3010_);
lean_dec(v_a_3009_);
return v_res_3020_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_findVarToSubst___redArg(lean_object* v_p_3021_, lean_object* v_a_3022_, lean_object* v_a_3023_){
_start:
{
if (lean_ptr_tag(v_p_3021_) == 0)
{
lean_object* v___x_3025_; uint8_t v_tag_3026_; 
v___x_3025_ = lean_box(0);
v_tag_3026_ = 0;
struct lean_results_1 _res = {v___x_3025_, v_tag_3026_};
return _res;
}
else
{
lean_object* v_k_3027_; lean_object* v_v_3028_; lean_object* v_p_3029_; lean_object* v___x_3030_; lean_object* v___y_3031_; uint8_t v___y_3032_; 
v_k_3027_ = lean_ctor_get(v_p_3021_, 0);
v_v_3028_ = lean_ctor_get(v_p_3021_, 1);
v_p_3029_ = lean_ctor_get(v_p_3021_, 2);
v___x_3030_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_3022_, v_a_3023_);
v___y_3031_ = _res.v0;
v___y_3032_ = _res.v1;
}
if (v___y_3032_ == 0)
{
lean_object* v___y_3034_; lean_object* v_elimEqs_3048_; lean_object* v_size_3049_; uint8_t v___x_3050_; 
v_elimEqs_3048_ = lean_ctor_get(v___y_3031_, 9);
lean_inc_ref(v_elimEqs_3048_);
lean_dec(v___y_3031_);
v_size_3049_ = lean_ctor_get(v_elimEqs_3048_, 2);
v___x_3050_ = lean_nat_dec_lt(v_v_3028_, v_size_3049_);
if (v___x_3050_ == 0)
{
lean_object* v___x_3051_; 
lean_dec_ref(v_elimEqs_3048_);
v___x_3051_ = l_outOfBounds___redArg(v___x_3030_);
v___y_3034_ = v___x_3051_;
goto v___jp_3033_;
}
else
{
lean_object* v___x_3052_; 
v___x_3052_ = l_Lean_PersistentArray_get_x21___redArg(v___x_3030_, v_elimEqs_3048_, v_v_3028_);
lean_dec_ref(v_elimEqs_3048_);
v___y_3034_ = v___x_3052_;
goto v___jp_3033_;
}
v___jp_3033_:
{
if (lean_obj_tag(v___y_3034_) == 1)
{
lean_object* v_val_3035_; lean_object* v___x_3037_; uint8_t v_isShared_3038_; uint8_t v_isSharedCheck_3045_; 
v_val_3035_ = lean_ctor_get(v___y_3034_, 0);
v_isSharedCheck_3045_ = !lean_is_exclusive(v___y_3034_);
if (v_isSharedCheck_3045_ == 0)
{
v___x_3037_ = v___y_3034_;
v_isShared_3038_ = v_isSharedCheck_3045_;
goto v_resetjp_3036_;
}
else
{
lean_inc(v_val_3035_);
lean_dec(v___y_3034_);
v___x_3037_ = lean_box(0);
v_isShared_3038_ = v_isSharedCheck_3045_;
goto v_resetjp_3036_;
}
v_resetjp_3036_:
{
lean_object* v___x_3039_; lean_object* v___x_3040_; lean_object* v___x_3042_; 
lean_inc(v_v_3028_);
v___x_3039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3039_, 0, v_v_3028_);
lean_ctor_set(v___x_3039_, 1, v_val_3035_);
lean_inc(v_k_3027_);
v___x_3040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3040_, 0, v_k_3027_);
lean_ctor_set(v___x_3040_, 1, v___x_3039_);
if (v_isShared_3038_ == 0)
{
lean_ctor_set(v___x_3037_, 0, v___x_3040_);
v___x_3042_ = v___x_3037_;
goto v_reusejp_3041_;
}
else
{
lean_object* v_reuseFailAlloc_3044_; 
v_reuseFailAlloc_3044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3044_, 0, v___x_3040_);
v___x_3042_ = v_reuseFailAlloc_3044_;
goto v_reusejp_3041_;
}
v_reusejp_3041_:
{
uint8_t v_tag_3043_; 
v_tag_3043_ = 0;
struct lean_results_1 _res = {v___x_3042_, v_tag_3043_};
return _res;
}
}
}
else
{
lean_dec(v___y_3034_);
v_p_3021_ = v_p_3029_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3053_; 
v_tag_3053_ = 1;
struct lean_results_1 _res = {v___y_3031_, v_tag_3053_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_findVarToSubst___redArg___boxed(lean_object* v_p_3054_, lean_object* v_a_3055_, lean_object* v_a_3056_, lean_object* v_a_3057_){
_start:
{
lean_object* v_res_3058_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_findVarToSubst___redArg(v_p_3054_, v_a_3055_, v_a_3056_);
v_res_3058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3058_, 0, _res.v0);
}
lean_dec_ref(v_a_3056_);
lean_dec(v_a_3055_);
lean_dec_ref(v_p_3054_);
return v_res_3058_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_findVarToSubst(lean_object* v_p_3059_, lean_object* v_a_3060_, lean_object* v_a_3061_, lean_object* v_a_3062_, lean_object* v_a_3063_, lean_object* v_a_3064_, lean_object* v_a_3065_, lean_object* v_a_3066_, lean_object* v_a_3067_, lean_object* v_a_3068_, lean_object* v_a_3069_){
_start:
{
return l_Int_Internal_Linear_Poly_findVarToSubst___redArg(v_p_3059_, v_a_3060_, v_a_3068_);
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_findVarToSubst___boxed(lean_object* v_p_3073_, lean_object* v_a_3074_, lean_object* v_a_3075_, lean_object* v_a_3076_, lean_object* v_a_3077_, lean_object* v_a_3078_, lean_object* v_a_3079_, lean_object* v_a_3080_, lean_object* v_a_3081_, lean_object* v_a_3082_, lean_object* v_a_3083_, lean_object* v_a_3084_){
_start:
{
lean_object* v_res_3085_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_findVarToSubst(v_p_3073_, v_a_3074_, v_a_3075_, v_a_3076_, v_a_3077_, v_a_3078_, v_a_3079_, v_a_3080_, v_a_3081_, v_a_3082_, v_a_3083_);
v_res_3085_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3085_, 0, _res.v0);
}
lean_dec(v_a_3083_);
lean_dec_ref(v_a_3082_);
lean_dec(v_a_3081_);
lean_dec_ref(v_a_3080_);
lean_dec(v_a_3079_);
lean_dec_ref(v_a_3078_);
lean_dec(v_a_3077_);
lean_dec_ref(v_a_3076_);
lean_dec(v_a_3075_);
lean_dec(v_a_3074_);
lean_dec_ref(v_p_3073_);
return v_res_3085_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_numCases(lean_object* v_pred_3086_){
_start:
{
lean_object* v_c_u2081_3087_; lean_object* v_c_u2082_3088_; uint8_t v_left_3089_; lean_object* v_c_u2083_x3f_3090_; lean_object* v_p_3091_; lean_object* v_p_3092_; lean_object* v_a_3093_; lean_object* v_b_3094_; 
v_c_u2081_3087_ = lean_ctor_get(v_pred_3086_, 0);
v_c_u2082_3088_ = lean_ctor_get(v_pred_3086_, 1);
v_left_3089_ = lean_ctor_get_uint8(v_pred_3086_, sizeof(void*)*3);
v_c_u2083_x3f_3090_ = lean_ctor_get(v_pred_3086_, 2);
v_p_3091_ = lean_ctor_get(v_c_u2081_3087_, 0);
v_p_3092_ = lean_ctor_get(v_c_u2082_3088_, 0);
v_a_3093_ = l_Int_Internal_Linear_Poly_leadCoeff(v_p_3091_);
v_b_3094_ = l_Int_Internal_Linear_Poly_leadCoeff(v_p_3092_);
if (!lean_is_scalar(v_c_u2083_x3f_3090_))
{
lean_object* v_val_3097_; lean_object* v_d_3098_; lean_object* v_p_3099_; lean_object* v_c_3100_; 
v_val_3097_ = lean_ctor_get(v_c_u2083_x3f_3090_, 0);
v_d_3098_ = lean_ctor_get(v_val_3097_, 0);
v_p_3099_ = lean_ctor_get(v_val_3097_, 1);
v_c_3100_ = l_Int_Internal_Linear_Poly_leadCoeff(v_p_3099_);
if (v_left_3089_ == 0)
{
lean_object* v___x_3101_; lean_object* v___x_3102_; lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3105_; 
lean_dec(v_a_3093_);
v___x_3101_ = lean_int_mul(v_b_3094_, v_d_3098_);
v___x_3102_ = l_Int_gcd(v___x_3101_, v_c_3100_);
lean_dec(v_c_3100_);
v___x_3103_ = lean_nat_to_int(v___x_3102_);
v___x_3104_ = lean_int_ediv(v___x_3101_, v___x_3103_);
lean_dec(v___x_3103_);
lean_dec(v___x_3101_);
v___x_3105_ = l_Int_lcm(v_b_3094_, v___x_3104_);
lean_dec(v___x_3104_);
lean_dec(v_b_3094_);
return v___x_3105_;
}
else
{
lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; lean_object* v___x_3110_; 
lean_dec(v_b_3094_);
v___x_3106_ = lean_int_mul(v_a_3093_, v_d_3098_);
v___x_3107_ = l_Int_gcd(v___x_3106_, v_c_3100_);
lean_dec(v_c_3100_);
v___x_3108_ = lean_nat_to_int(v___x_3107_);
v___x_3109_ = lean_int_ediv(v___x_3106_, v___x_3108_);
lean_dec(v___x_3108_);
lean_dec(v___x_3106_);
v___x_3110_ = l_Int_lcm(v_a_3093_, v___x_3109_);
lean_dec(v___x_3109_);
lean_dec(v_a_3093_);
return v___x_3110_;
}
}
else
{
if (v_left_3089_ == 0)
{
lean_object* v___x_3095_; 
lean_dec(v_a_3093_);
v___x_3095_ = lean_nat_abs(v_b_3094_);
lean_dec(v_b_3094_);
return v___x_3095_;
}
else
{
lean_object* v___x_3096_; 
lean_dec(v_b_3094_);
v___x_3096_ = lean_nat_abs(v_a_3093_);
lean_dec(v_a_3093_);
return v___x_3096_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_numCases___boxed(lean_object* v_pred_3111_){
_start:
{
lean_object* v_res_3112_; 
v_res_3112_ = l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_numCases(v_pred_3111_);
lean_dec_ref(v_pred_3111_);
return v_res_3112_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__1(void){
_start:
{
lean_object* v___x_3114_; lean_object* v___x_3115_; 
v___x_3114_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__0));
v___x_3115_ = l_Lean_stringToMessageData(v___x_3114_);
return v___x_3115_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg(lean_object* v_pred_3121_, lean_object* v_a_3122_, lean_object* v_a_3123_){
_start:
{
lean_object* v_c_u2081_3125_; lean_object* v_c_u2082_3126_; lean_object* v_c_u2083_x3f_3127_; lean_object* v___y_3128_; uint8_t v___y_3129_; 
v_c_u2081_3125_ = lean_ctor_get(v_pred_3121_, 0);
lean_inc_ref(v_c_u2081_3125_);
v_c_u2082_3126_ = lean_ctor_get(v_pred_3121_, 1);
lean_inc_ref(v_c_u2082_3126_);
v_c_u2083_x3f_3127_ = lean_ctor_get(v_pred_3121_, 2);
lean_inc(v_c_u2083_x3f_3127_);
lean_dec_ref(v_pred_3121_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(v_c_u2081_3125_, v_a_3122_, v_a_3123_);
v___y_3128_ = _res.v0;
v___y_3129_ = _res.v1;
}
if (v___y_3129_ == 0)
{
lean_object* v___y_3130_; uint8_t v___y_3131_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(v_c_u2082_3126_, v_a_3122_, v_a_3123_);
v___y_3130_ = _res.v0;
v___y_3131_ = _res.v1;
}
if (v___y_3131_ == 0)
{
lean_object* v_____do__lift_3133_; 
if (lean_obj_tag(v_c_u2083_x3f_3127_) == 1)
{
lean_object* v_val_3140_; lean_object* v___y_3141_; uint8_t v___y_3142_; 
v_val_3140_ = lean_ctor_get(v_c_u2083_x3f_3127_, 0);
lean_inc(v_val_3140_);
lean_dec_ref_known(v_c_u2083_x3f_3127_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg(v_val_3140_, v_a_3122_, v_a_3123_);
v___y_3141_ = _res.v0;
v___y_3142_ = _res.v1;
}
if (v___y_3142_ == 0)
{
v_____do__lift_3133_ = v___y_3141_;
goto v___jp_3132_;
}
else
{
lean_dec(v___y_3130_);
lean_dec(v___y_3128_);
struct lean_results_1 _res = {v___y_3141_, v___y_3142_};
return _res;
}
}
else
{
lean_object* v___x_3143_; 
lean_dec(v_c_u2083_x3f_3127_);
v___x_3143_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__4));
v_____do__lift_3133_ = v___x_3143_;
goto v___jp_3132_;
}
v___jp_3132_:
{
lean_object* v___x_3134_; lean_object* v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; uint8_t v_tag_3139_; 
v___x_3134_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__1);
v___x_3135_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3135_, 0, v___y_3128_);
lean_ctor_set(v___x_3135_, 1, v___x_3134_);
v___x_3136_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3136_, 0, v___x_3135_);
lean_ctor_set(v___x_3136_, 1, v___y_3130_);
v___x_3137_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3137_, 0, v___x_3136_);
lean_ctor_set(v___x_3137_, 1, v___x_3134_);
v___x_3138_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3138_, 0, v___x_3137_);
lean_ctor_set(v___x_3138_, 1, v_____do__lift_3133_);
v_tag_3139_ = 0;
struct lean_results_1 _res = {v___x_3138_, v_tag_3139_};
return _res;
}
}
else
{
lean_dec(v___y_3128_);
lean_dec(v_c_u2083_x3f_3127_);
struct lean_results_1 _res = {v___y_3130_, v___y_3131_};
return _res;
}
}
else
{
lean_dec(v_c_u2083_x3f_3127_);
lean_dec_ref(v_c_u2082_3126_);
struct lean_results_1 _res = {v___y_3128_, v___y_3129_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___boxed(lean_object* v_pred_3144_, lean_object* v_a_3145_, lean_object* v_a_3146_, lean_object* v_a_3147_){
_start:
{
lean_object* v_res_3148_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg(v_pred_3144_, v_a_3145_, v_a_3146_);
v_res_3148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3148_, 0, _res.v0);
}
lean_dec_ref(v_a_3146_);
lean_dec(v_a_3145_);
return v_res_3148_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp(lean_object* v_pred_3149_, lean_object* v_a_3150_, lean_object* v_a_3151_, lean_object* v_a_3152_, lean_object* v_a_3153_, lean_object* v_a_3154_, lean_object* v_a_3155_, lean_object* v_a_3156_, lean_object* v_a_3157_, lean_object* v_a_3158_, lean_object* v_a_3159_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg(v_pred_3149_, v_a_3150_, v_a_3158_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___boxed(lean_object* v_pred_3163_, lean_object* v_a_3164_, lean_object* v_a_3165_, lean_object* v_a_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_, lean_object* v_a_3169_, lean_object* v_a_3170_, lean_object* v_a_3171_, lean_object* v_a_3172_, lean_object* v_a_3173_, lean_object* v_a_3174_){
_start:
{
lean_object* v_res_3175_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp(v_pred_3163_, v_a_3164_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_, v_a_3169_, v_a_3170_, v_a_3171_, v_a_3172_, v_a_3173_);
v_res_3175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3175_, 0, _res.v0);
}
lean_dec(v_a_3173_);
lean_dec_ref(v_a_3172_);
lean_dec(v_a_3171_);
lean_dec_ref(v_a_3170_);
lean_dec(v_a_3169_);
lean_dec_ref(v_a_3168_);
lean_dec(v_a_3167_);
lean_dec_ref(v_a_3166_);
lean_dec(v_a_3165_);
lean_dec(v_a_3164_);
return v_res_3175_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_UnsatProof_pp___redArg(lean_object* v_h_3176_, lean_object* v_a_3177_, lean_object* v_a_3178_){
_start:
{
switch(lean_ptr_tag(v_h_3176_))
{
case 0:
{
lean_object* v_c_3180_; 
v_c_3180_ = lean_ctor_get(v_h_3176_, 0);
lean_inc_ref(v_c_3180_);
lean_dec_ref_known(v_h_3176_, 1);
return l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg(v_c_3180_, v_a_3177_, v_a_3178_);
}
case 1:
{
lean_object* v_c_3183_; 
v_c_3183_ = lean_ctor_get(v_h_3176_, 0);
lean_inc_ref(v_c_3183_);
lean_dec_ref_known(v_h_3176_, 1);
return l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(v_c_3183_, v_a_3177_, v_a_3178_);
}
case 2:
{
lean_object* v_c_3186_; 
v_c_3186_ = lean_ctor_get(v_h_3176_, 0);
lean_inc_ref(v_c_3186_);
lean_dec_ref_known(v_h_3176_, 1);
return l_Lean_Meta_Grind_Arith_Cutsat_EqCnstr_pp___redArg(v_c_3186_, v_a_3177_, v_a_3178_);
}
case 3:
{
lean_object* v_c_3189_; 
v_c_3189_ = lean_ctor_get(v_h_3176_, 0);
lean_inc_ref(v_c_3189_);
lean_dec_ref_known(v_h_3176_, 1);
return l_Lean_Meta_Grind_Arith_Cutsat_DiseqCnstr_pp___redArg(v_c_3189_, v_a_3177_, v_a_3178_);
}
case 4:
{
lean_object* v_c_u2081_3192_; lean_object* v_c_u2082_3193_; lean_object* v_c_u2083_3194_; lean_object* v___y_3195_; uint8_t v___y_3196_; 
v_c_u2081_3192_ = lean_ctor_get(v_h_3176_, 0);
lean_inc_ref(v_c_u2081_3192_);
v_c_u2082_3193_ = lean_ctor_get(v_h_3176_, 1);
lean_inc_ref(v_c_u2082_3193_);
v_c_u2083_3194_ = lean_ctor_get(v_h_3176_, 2);
lean_inc_ref(v_c_u2083_3194_);
lean_dec_ref_known(v_h_3176_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(v_c_u2081_3192_, v_a_3177_, v_a_3178_);
v___y_3195_ = _res.v0;
v___y_3196_ = _res.v1;
}
if (v___y_3196_ == 0)
{
lean_object* v___y_3197_; uint8_t v___y_3198_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_LeCnstr_pp___redArg(v_c_u2082_3193_, v_a_3177_, v_a_3178_);
v___y_3197_ = _res.v0;
v___y_3198_ = _res.v1;
}
if (v___y_3198_ == 0)
{
lean_object* v___y_3199_; uint8_t v___y_3200_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_DvdCnstr_pp___redArg(v_c_u2083_3194_, v_a_3177_, v_a_3178_);
v___y_3199_ = _res.v0;
v___y_3200_ = _res.v1;
}
if (v___y_3200_ == 0)
{
lean_object* v___x_3201_; lean_object* v___x_3202_; lean_object* v___x_3203_; lean_object* v___x_3204_; lean_object* v___x_3205_; uint8_t v_tag_3206_; 
v___x_3201_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_CooperSplitPred_pp___redArg___closed__1);
v___x_3202_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3202_, 0, v___y_3195_);
lean_ctor_set(v___x_3202_, 1, v___x_3201_);
v___x_3203_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3203_, 0, v___x_3202_);
lean_ctor_set(v___x_3203_, 1, v___y_3197_);
v___x_3204_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3204_, 0, v___x_3203_);
lean_ctor_set(v___x_3204_, 1, v___x_3201_);
v___x_3205_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3205_, 0, v___x_3204_);
lean_ctor_set(v___x_3205_, 1, v___y_3199_);
v_tag_3206_ = 0;
struct lean_results_1 _res = {v___x_3205_, v_tag_3206_};
return _res;
}
else
{
lean_dec(v___y_3197_);
lean_dec(v___y_3195_);
struct lean_results_1 _res = {v___y_3199_, v___y_3200_};
return _res;
}
}
else
{
lean_dec(v___y_3195_);
lean_dec_ref(v_c_u2083_3194_);
struct lean_results_1 _res = {v___y_3197_, v___y_3198_};
return _res;
}
}
else
{
lean_dec_ref(v_c_u2083_3194_);
lean_dec_ref(v_c_u2082_3193_);
struct lean_results_1 _res = {v___y_3195_, v___y_3196_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_UnsatProof_pp___redArg___boxed(lean_object* v_h_3207_, lean_object* v_a_3208_, lean_object* v_a_3209_, lean_object* v_a_3210_){
_start:
{
lean_object* v_res_3211_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_UnsatProof_pp___redArg(v_h_3207_, v_a_3208_, v_a_3209_);
v_res_3211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3211_, 0, _res.v0);
}
lean_dec_ref(v_a_3209_);
lean_dec(v_a_3208_);
return v_res_3211_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_UnsatProof_pp(lean_object* v_h_3212_, lean_object* v_a_3213_, lean_object* v_a_3214_, lean_object* v_a_3215_, lean_object* v_a_3216_, lean_object* v_a_3217_, lean_object* v_a_3218_, lean_object* v_a_3219_, lean_object* v_a_3220_, lean_object* v_a_3221_, lean_object* v_a_3222_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_UnsatProof_pp___redArg(v_h_3212_, v_a_3213_, v_a_3221_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_UnsatProof_pp___boxed(lean_object* v_h_3226_, lean_object* v_a_3227_, lean_object* v_a_3228_, lean_object* v_a_3229_, lean_object* v_a_3230_, lean_object* v_a_3231_, lean_object* v_a_3232_, lean_object* v_a_3233_, lean_object* v_a_3234_, lean_object* v_a_3235_, lean_object* v_a_3236_, lean_object* v_a_3237_){
_start:
{
lean_object* v_res_3238_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_UnsatProof_pp(v_h_3226_, v_a_3227_, v_a_3228_, v_a_3229_, v_a_3230_, v_a_3231_, v_a_3232_, v_a_3233_, v_a_3234_, v_a_3235_, v_a_3236_);
v_res_3238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3238_, 0, _res.v0);
}
lean_dec(v_a_3236_);
lean_dec_ref(v_a_3235_);
lean_dec(v_a_3234_);
lean_dec_ref(v_a_3233_);
lean_dec(v_a_3232_);
lean_dec_ref(v_a_3231_);
lean_dec(v_a_3230_);
lean_dec_ref(v_a_3229_);
lean_dec(v_a_3228_);
lean_dec(v_a_3227_);
return v_res_3238_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Arith_Int_Simp(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Arith_Int_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Arith_Int_Simp(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Arith_Int_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
}
#ifdef __cplusplus
}
#endif
