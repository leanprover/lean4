// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Cutsat.Types import Lean.Meta.Tactic.Grind.Arith.Cutsat.Util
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
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t l_Int_Internal_Linear_Poly_isSorted(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_eliminated___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getOccursOf___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Int_Internal_Linear_Poly_coeff(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
static lean_once_cell_t l_Int_Internal_Linear_Poly_checkCoeffs___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_Poly_checkCoeffs___closed__0;
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_checkCoeffs(lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_checkCoeffs___boxed(lean_object*);
static lean_once_cell_t l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv"};
static const lean_object* l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0 = (const lean_object*)&l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0_value;
static const lean_string_object l_Int_Internal_Linear_Poly_checkNoElimVars___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Int.Internal.Linear.Poly.checkNoElimVars"};
static const lean_object* l_Int_Internal_Linear_Poly_checkNoElimVars___closed__1 = (const lean_object*)&l_Int_Internal_Linear_Poly_checkNoElimVars___closed__1_value;
static const lean_string_object l_Int_Internal_Linear_Poly_checkNoElimVars___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 111, .m_capacity = 111, .m_length = 110, .m_data = "assertion violation: !( __do_lift._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv.3889168869._hygCtx._hyg.35.0 )\n  "};
static const lean_object* l_Int_Internal_Linear_Poly_checkNoElimVars___closed__2 = (const lean_object*)&l_Int_Internal_Linear_Poly_checkNoElimVars___closed__2_value;
static lean_once_cell_t l_Int_Internal_Linear_Poly_checkNoElimVars___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_Poly_checkNoElimVars___closed__3;
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_checkNoElimVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_checkNoElimVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 89, .m_capacity = 89, .m_length = 88, .m_data = "_private.Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv.0.Int.Internal.Linear.Poly.checkOccs.go"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 122, .m_capacity = 122, .m_length = 121, .m_data = "assertion violation: ( __do_lift._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv.990649928._hygCtx._hyg.67.0 ).contains y\n    "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_checkOccs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_checkOccs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Int_Internal_Linear_Poly_checkCnstrOf___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Int.Internal.Linear.Poly.checkCnstrOf"};
static const lean_object* l_Int_Internal_Linear_Poly_checkCnstrOf___closed__0 = (const lean_object*)&l_Int_Internal_Linear_Poly_checkCnstrOf___closed__0_value;
static const lean_string_object l_Int_Internal_Linear_Poly_checkCnstrOf___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "assertion violation: x == y\n\n"};
static const lean_object* l_Int_Internal_Linear_Poly_checkCnstrOf___closed__1 = (const lean_object*)&l_Int_Internal_Linear_Poly_checkCnstrOf___closed__1_value;
static lean_once_cell_t l_Int_Internal_Linear_Poly_checkCnstrOf___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_Poly_checkCnstrOf___closed__2;
static const lean_string_object l_Int_Internal_Linear_Poly_checkCnstrOf___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Int_Internal_Linear_Poly_checkCnstrOf___closed__3 = (const lean_object*)&l_Int_Internal_Linear_Poly_checkCnstrOf___closed__3_value;
static lean_once_cell_t l_Int_Internal_Linear_Poly_checkCnstrOf___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_Poly_checkCnstrOf___closed__4;
static const lean_string_object l_Int_Internal_Linear_Poly_checkCnstrOf___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "assertion violation: p.isSorted\n  "};
static const lean_object* l_Int_Internal_Linear_Poly_checkCnstrOf___closed__5 = (const lean_object*)&l_Int_Internal_Linear_Poly_checkCnstrOf___closed__5_value;
static lean_once_cell_t l_Int_Internal_Linear_Poly_checkCnstrOf___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_Poly_checkCnstrOf___closed__6;
static const lean_string_object l_Int_Internal_Linear_Poly_checkCnstrOf___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "assertion violation: p.checkCoeffs\n  "};
static const lean_object* l_Int_Internal_Linear_Poly_checkCnstrOf___closed__7 = (const lean_object*)&l_Int_Internal_Linear_Poly_checkCnstrOf___closed__7_value;
static lean_once_cell_t l_Int_Internal_Linear_Poly_checkCnstrOf___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Int_Internal_Linear_Poly_checkCnstrOf___closed__8;
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_checkCnstrOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_checkCnstrOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Lean.Meta.Grind.Arith.Cutsat.checkLeCnstrs"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "assertion violation: isLower == (a < 0)\n    "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__2;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__3_spec__5(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__3_spec__5___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__3(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__5_spec__11(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__5_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__5(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__9_spec__11(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__9_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__9(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__8(lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__8___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Meta.Grind.Arith.Cutsat.checkLowers"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "assertion violation: s.lowers.size == s.vars.size\n  "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkLowers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "Lean.Meta.Grind.Arith.Cutsat.checkUppers"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "assertion violation: s.uppers.size == s.vars.size\n  "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkUppers(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__0;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Lean.Meta.Grind.Arith.Cutsat.checkDvds"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "assertion violation: c.d > 1\n    "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__2_spec__5(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_checkDvds___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "assertion violation: s.vars.size == s.dvds.size\n  "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkDvds___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_checkDvds___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_checkDvds___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkDvds___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkDvds(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkDvds___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "Lean.Meta.Grind.Arith.Cutsat.checkVars"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__1;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "assertion violation: isSameExpr expr expr'\n    "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "assertion violation: s.vars.size == num\n  "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__1;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 52, .m_capacity = 52, .m_length = 51, .m_data = "assertion violation: s.active.size == s.vars.size\n\n"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__3___boxed(lean_object**);
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "Lean.Meta.Grind.Arith.Cutsat.checkElimEqs"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "assertion violation: c.p.isSorted\n      "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__2;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "assertion violation: c.p.checkCoeffs\n      "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__3_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__4;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "assertion violation: s.elimStack.contains x\n      "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__5_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__6;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "assertion violation: c.p.coeff x != 0\n    "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__7_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__2_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "assertion violation: s.elimEqs.size == s.vars.size\n  "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "Lean.Meta.Grind.Arith.Cutsat.checkElimStack"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 108, .m_capacity = 108, .m_length = 107, .m_data = "assertion violation: ( __do_lift._@.Lean.Meta.Tactic.Grind.Arith.Cutsat.Inv.109525974._hygCtx._hyg.28.0 )\n\n"};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___closed__1_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkElimStack(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkElimStack___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1_spec__4___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2_spec__4___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__8_spec__10(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__8_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__8(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__7(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__4_spec__10(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__4_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__4(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "Lean.Meta.Grind.Arith.Cutsat.checkDiseqCnstrs"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "assertion violation: s.vars.size == s.diseqs.size\n  "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___closed__1_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Int_Internal_Linear_Poly_checkCoeffs___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lean_unsigned_to_nat(0u);
v___x_2_ = lean_nat_to_int(v___x_1_);
return v___x_2_;
}
}
LEAN_EXPORT uint8_t l_Int_Internal_Linear_Poly_checkCoeffs(lean_object* v_x_3_){
_start:
{
if (lean_ptr_tag(v_x_3_) == 0)
{
uint8_t v___x_4_; 
v___x_4_ = 1;
return v___x_4_;
}
else
{
lean_object* v_k_5_; lean_object* v_p_6_; lean_object* v___x_7_; uint8_t v___x_8_; 
v_k_5_ = lean_ctor_get(v_x_3_, 0);
v_p_6_ = lean_ctor_get(v_x_3_, 2);
v___x_7_ = lean_obj_once(&l_Int_Internal_Linear_Poly_checkCoeffs___closed__0, &l_Int_Internal_Linear_Poly_checkCoeffs___closed__0_once, _init_l_Int_Internal_Linear_Poly_checkCoeffs___closed__0);
v___x_8_ = lean_int_dec_eq(v_k_5_, v___x_7_);
if (v___x_8_ == 0)
{
v_x_3_ = v_p_6_;
goto _start;
}
else
{
uint8_t v___x_10_; 
v___x_10_ = 0;
return v___x_10_;
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_checkCoeffs___boxed(lean_object* v_x_11_){
_start:
{
uint8_t v_res_12_; lean_object* v_r_13_; 
v_res_12_ = l_Int_Internal_Linear_Poly_checkCoeffs(v_x_11_);
lean_dec_ref(v_x_11_);
v_r_13_ = lean_box(v_res_12_);
return v_r_13_;
}
}
static lean_object* _init_l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0___closed__0(void){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = l_Lean_Meta_Grind_instInhabitedGoalM___redArg();
return v___x_14_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(lean_object* v_msg_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_){
_start:
{
lean_object* v___x_27_; lean_object* v___x_1038__overap_28_; lean_object* v___x_29_; 
v___x_27_ = lean_obj_once(&l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0___closed__0, &l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0___closed__0_once, _init_l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0___closed__0);
v___x_1038__overap_28_ = lean_panic_fn_borrowed(v___x_27_, v_msg_15_);
lean_inc(v___y_25_);
lean_inc_ref(v___y_24_);
lean_inc(v___y_23_);
lean_inc_ref(v___y_22_);
lean_inc(v___y_21_);
lean_inc_ref(v___y_20_);
lean_inc(v___y_19_);
lean_inc_ref(v___y_18_);
lean_inc(v___y_17_);
lean_inc(v___y_16_);
v___x_29_ = lean_apply_11(v___x_1038__overap_28_, v___y_16_, v___y_17_, v___y_18_, v___y_19_, v___y_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_29_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_29_);
lean_dec_ref(v___x_29_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0___boxed(lean_object* v_msg_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
lean_object* v_res_42_; 
{
struct lean_results_1 _res = l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v_msg_30_, v___y_31_, v___y_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_, v___y_37_, v___y_38_, v___y_39_, v___y_40_);
v_res_42_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_42_, 0, _res.v0);
}
lean_dec(v___y_40_);
lean_dec_ref(v___y_39_);
lean_dec(v___y_38_);
lean_dec_ref(v___y_37_);
lean_dec(v___y_36_);
lean_dec_ref(v___y_35_);
lean_dec(v___y_34_);
lean_dec_ref(v___y_33_);
lean_dec(v___y_32_);
lean_dec(v___y_31_);
return v_res_42_;
}
}
static lean_object* _init_l_Int_Internal_Linear_Poly_checkNoElimVars___closed__3(void){
_start:
{
lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_46_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__2));
v___x_47_ = lean_unsigned_to_nat(2u);
v___x_48_ = lean_unsigned_to_nat(23u);
v___x_49_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__1));
v___x_50_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_51_ = l_mkPanicMessageWithDecl(v___x_50_, v___x_49_, v___x_48_, v___x_47_, v___x_46_);
return v___x_51_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_checkNoElimVars(lean_object* v_p_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_){
_start:
{
if (lean_ptr_tag(v_p_52_) == 1)
{
lean_object* v_v_64_; lean_object* v_p_65_; lean_object* v___y_66_; uint8_t v___y_67_; 
v_v_64_ = lean_ctor_get(v_p_52_, 1);
v_p_65_ = lean_ctor_get(v_p_52_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_eliminated___redArg(v_v_64_, v_a_53_, v_a_61_);
v___y_66_ = _res.v0;
v___y_67_ = _res.v1;
}
if (v___y_67_ == 0)
{
uint8_t v___x_68_; 
v___x_68_ = lean_unbox(v___y_66_);
lean_dec(v___y_66_);
if (v___x_68_ == 0)
{
v_p_52_ = v_p_65_;
goto _start;
}
else
{
lean_object* v___x_71_; 
v___x_71_ = lean_obj_once(&l_Int_Internal_Linear_Poly_checkNoElimVars___closed__3, &l_Int_Internal_Linear_Poly_checkNoElimVars___closed__3_once, _init_l_Int_Internal_Linear_Poly_checkNoElimVars___closed__3);
return l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_71_, v_a_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_);
}
}
else
{
uint8_t v_tag_74_; 
v_tag_74_ = 1;
struct lean_results_1 _res = {v___y_66_, v_tag_74_};
return _res;
}
}
else
{
lean_object* v___x_75_; uint8_t v_tag_76_; 
v___x_75_ = lean_box(0);
v_tag_76_ = 0;
struct lean_results_1 _res = {v___x_75_, v_tag_76_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_checkNoElimVars___boxed(lean_object* v_p_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_){
_start:
{
lean_object* v_res_89_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkNoElimVars(v_p_77_, v_a_78_, v_a_79_, v_a_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_);
v_res_89_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_89_, 0, _res.v0);
}
lean_dec(v_a_87_);
lean_dec_ref(v_a_86_);
lean_dec(v_a_85_);
lean_dec_ref(v_a_84_);
lean_dec(v_a_83_);
lean_dec_ref(v_a_82_);
lean_dec(v_a_81_);
lean_dec_ref(v_a_80_);
lean_dec(v_a_79_);
lean_dec(v_a_78_);
lean_dec_ref(v_p_77_);
return v_res_89_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go_spec__0___redArg(lean_object* v_k_90_, lean_object* v_t_91_){
_start:
{
if (!lean_is_scalar(v_t_91_))
{
lean_object* v_k_92_; lean_object* v_l_93_; lean_object* v_r_94_; uint8_t v___x_95_; 
v_k_92_ = lean_ctor_get(v_t_91_, 1);
v_l_93_ = lean_ctor_get(v_t_91_, 3);
v_r_94_ = lean_ctor_get(v_t_91_, 4);
v___x_95_ = lean_nat_dec_lt(v_k_90_, v_k_92_);
if (v___x_95_ == 0)
{
uint8_t v___x_96_; 
v___x_96_ = lean_nat_dec_eq(v_k_90_, v_k_92_);
if (v___x_96_ == 0)
{
v_t_91_ = v_r_94_;
goto _start;
}
else
{
return v___x_96_;
}
}
else
{
v_t_91_ = v_l_93_;
goto _start;
}
}
else
{
uint8_t v___x_99_; 
v___x_99_ = 0;
return v___x_99_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go_spec__0___redArg___boxed(lean_object* v_k_100_, lean_object* v_t_101_){
_start:
{
uint8_t v_res_102_; lean_object* v_r_103_; 
v_res_102_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go_spec__0___redArg(v_k_100_, v_t_101_);
lean_dec(v_t_101_);
lean_dec(v_k_100_);
v_r_103_ = lean_box(v_res_102_);
return v_r_103_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___closed__2(void){
_start:
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_106_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___closed__1));
v___x_107_ = lean_unsigned_to_nat(4u);
v___x_108_ = lean_unsigned_to_nat(30u);
v___x_109_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___closed__0));
v___x_110_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_111_ = l_mkPanicMessageWithDecl(v___x_110_, v___x_109_, v___x_108_, v___x_107_, v___x_106_);
return v___x_111_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go(lean_object* v_y_112_, lean_object* v_p_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_){
_start:
{
if (lean_ptr_tag(v_p_113_) == 1)
{
lean_object* v_v_125_; lean_object* v_p_126_; lean_object* v___y_127_; uint8_t v___y_128_; 
v_v_125_ = lean_ctor_get(v_p_113_, 1);
v_p_126_ = lean_ctor_get(v_p_113_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getOccursOf___redArg(v_v_125_, v_a_114_, v_a_122_);
v___y_127_ = _res.v0;
v___y_128_ = _res.v1;
}
if (v___y_128_ == 0)
{
uint8_t v___x_129_; 
v___x_129_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go_spec__0___redArg(v_y_112_, v___y_127_);
lean_dec(v___y_127_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; 
v___x_130_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___closed__2);
return l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_130_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_);
}
else
{
v_p_113_ = v_p_126_;
goto _start;
}
}
else
{
uint8_t v_tag_135_; 
v_tag_135_ = 1;
struct lean_results_1 _res = {v___y_127_, v_tag_135_};
return _res;
}
}
else
{
lean_object* v___x_136_; uint8_t v_tag_137_; 
v___x_136_ = lean_box(0);
v_tag_137_ = 0;
struct lean_results_1 _res = {v___x_136_, v_tag_137_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go___boxed(lean_object* v_y_138_, lean_object* v_p_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_){
_start:
{
lean_object* v_res_151_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go(v_y_138_, v_p_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_, v_a_149_);
v_res_151_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_151_, 0, _res.v0);
}
lean_dec(v_a_149_);
lean_dec_ref(v_a_148_);
lean_dec(v_a_147_);
lean_dec_ref(v_a_146_);
lean_dec(v_a_145_);
lean_dec_ref(v_a_144_);
lean_dec(v_a_143_);
lean_dec_ref(v_a_142_);
lean_dec(v_a_141_);
lean_dec(v_a_140_);
lean_dec_ref(v_p_139_);
lean_dec(v_y_138_);
return v_res_151_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go_spec__0(lean_object* v_00_u03b2_152_, lean_object* v_k_153_, lean_object* v_t_154_){
_start:
{
uint8_t v___x_155_; 
v___x_155_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go_spec__0___redArg(v_k_153_, v_t_154_);
return v___x_155_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go_spec__0___boxed(lean_object* v_00_u03b2_156_, lean_object* v_k_157_, lean_object* v_t_158_){
_start:
{
uint8_t v_res_159_; lean_object* v_r_160_; 
v_res_159_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go_spec__0(v_00_u03b2_156_, v_k_157_, v_t_158_);
lean_dec(v_t_158_);
lean_dec(v_k_157_);
v_r_160_ = lean_box(v_res_159_);
return v_r_160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_checkOccs(lean_object* v_p_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_){
_start:
{
if (lean_ptr_tag(v_p_161_) == 1)
{
lean_object* v_v_173_; lean_object* v_p_174_; 
v_v_173_ = lean_ctor_get(v_p_161_, 1);
v_p_174_ = lean_ctor_get(v_p_161_, 2);
return l___private_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv_0__Int_Internal_Linear_Poly_checkOccs_go(v_v_173_, v_p_174_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_, v_a_167_, v_a_168_, v_a_169_, v_a_170_, v_a_171_);
}
else
{
lean_object* v___x_177_; uint8_t v_tag_178_; 
v___x_177_ = lean_box(0);
v_tag_178_ = 0;
struct lean_results_1 _res = {v___x_177_, v_tag_178_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_checkOccs___boxed(lean_object* v_p_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_){
_start:
{
lean_object* v_res_191_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkOccs(v_p_179_, v_a_180_, v_a_181_, v_a_182_, v_a_183_, v_a_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_, v_a_189_);
v_res_191_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_191_, 0, _res.v0);
}
lean_dec(v_a_189_);
lean_dec_ref(v_a_188_);
lean_dec(v_a_187_);
lean_dec_ref(v_a_186_);
lean_dec(v_a_185_);
lean_dec_ref(v_a_184_);
lean_dec(v_a_183_);
lean_dec_ref(v_a_182_);
lean_dec(v_a_181_);
lean_dec(v_a_180_);
lean_dec_ref(v_p_179_);
return v_res_191_;
}
}
static lean_object* _init_l_Int_Internal_Linear_Poly_checkCnstrOf___closed__2(void){
_start:
{
lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_194_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkCnstrOf___closed__1));
v___x_195_ = lean_unsigned_to_nat(2u);
v___x_196_ = lean_unsigned_to_nat(41u);
v___x_197_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkCnstrOf___closed__0));
v___x_198_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_199_ = l_mkPanicMessageWithDecl(v___x_198_, v___x_197_, v___x_196_, v___x_195_, v___x_194_);
return v___x_199_;
}
}
static lean_object* _init_l_Int_Internal_Linear_Poly_checkCnstrOf___closed__4(void){
_start:
{
lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_201_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkCnstrOf___closed__3));
v___x_202_ = lean_unsigned_to_nat(24u);
v___x_203_ = lean_unsigned_to_nat(40u);
v___x_204_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkCnstrOf___closed__0));
v___x_205_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_206_ = l_mkPanicMessageWithDecl(v___x_205_, v___x_204_, v___x_203_, v___x_202_, v___x_201_);
return v___x_206_;
}
}
static lean_object* _init_l_Int_Internal_Linear_Poly_checkCnstrOf___closed__6(void){
_start:
{
lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_208_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkCnstrOf___closed__5));
v___x_209_ = lean_unsigned_to_nat(2u);
v___x_210_ = lean_unsigned_to_nat(35u);
v___x_211_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkCnstrOf___closed__0));
v___x_212_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_213_ = l_mkPanicMessageWithDecl(v___x_212_, v___x_211_, v___x_210_, v___x_209_, v___x_208_);
return v___x_213_;
}
}
static lean_object* _init_l_Int_Internal_Linear_Poly_checkCnstrOf___closed__8(void){
_start:
{
lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; 
v___x_215_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkCnstrOf___closed__7));
v___x_216_ = lean_unsigned_to_nat(2u);
v___x_217_ = lean_unsigned_to_nat(36u);
v___x_218_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkCnstrOf___closed__0));
v___x_219_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_220_ = l_mkPanicMessageWithDecl(v___x_219_, v___x_218_, v___x_217_, v___x_216_, v___x_215_);
return v___x_220_;
}
}
LEAN_EXPORT struct lean_results_1 l_Int_Internal_Linear_Poly_checkCnstrOf(lean_object* v_p_221_, lean_object* v_x_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_){
_start:
{
lean_object* v___y_235_; lean_object* v___y_236_; lean_object* v___y_237_; lean_object* v___y_238_; lean_object* v___y_239_; lean_object* v___y_240_; lean_object* v___y_241_; lean_object* v___y_242_; lean_object* v___y_243_; lean_object* v___y_244_; uint8_t v___x_255_; 
v___x_255_ = l_Int_Internal_Linear_Poly_isSorted(v_p_221_);
if (v___x_255_ == 0)
{
lean_object* v___x_256_; 
v___x_256_ = lean_obj_once(&l_Int_Internal_Linear_Poly_checkCnstrOf___closed__6, &l_Int_Internal_Linear_Poly_checkCnstrOf___closed__6_once, _init_l_Int_Internal_Linear_Poly_checkCnstrOf___closed__6);
return l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_256_, v_a_223_, v_a_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
}
else
{
uint8_t v___x_259_; 
v___x_259_ = l_Int_Internal_Linear_Poly_checkCoeffs(v_p_221_);
if (v___x_259_ == 0)
{
lean_object* v___x_260_; 
v___x_260_ = lean_obj_once(&l_Int_Internal_Linear_Poly_checkCnstrOf___closed__8, &l_Int_Internal_Linear_Poly_checkCnstrOf___closed__8_once, _init_l_Int_Internal_Linear_Poly_checkCnstrOf___closed__8);
return l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_260_, v_a_223_, v_a_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
}
else
{
lean_object* v___y_263_; uint8_t v___y_264_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_inconsistent___redArg(v_a_223_, v_a_231_);
v___y_263_ = _res.v0;
v___y_264_ = _res.v1;
}
if (v___y_264_ == 0)
{
uint8_t v___x_265_; 
v___x_265_ = lean_unbox(v___y_263_);
lean_dec(v___y_263_);
if (v___x_265_ == 0)
{
lean_object* v___y_266_; uint8_t v___y_267_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkNoElimVars(v_p_221_, v_a_223_, v_a_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_266_ = _res.v0;
v___y_267_ = _res.v1;
}
if (v___y_267_ == 0)
{
lean_object* v___y_268_; uint8_t v___y_269_; 
lean_dec(v___y_266_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkOccs(v_p_221_, v_a_223_, v_a_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
if (v___y_269_ == 0)
{
lean_dec(v___y_268_);
v___y_235_ = v_a_223_;
v___y_236_ = v_a_224_;
v___y_237_ = v_a_225_;
v___y_238_ = v_a_226_;
v___y_239_ = v_a_227_;
v___y_240_ = v_a_228_;
v___y_241_ = v_a_229_;
v___y_242_ = v_a_230_;
v___y_243_ = v_a_231_;
v___y_244_ = v_a_232_;
goto v___jp_234_;
}
else
{
struct lean_results_1 _res = {v___y_268_, v___y_269_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_266_, v___y_267_};
return _res;
}
}
else
{
v___y_235_ = v_a_223_;
v___y_236_ = v_a_224_;
v___y_237_ = v_a_225_;
v___y_238_ = v_a_226_;
v___y_239_ = v_a_227_;
v___y_240_ = v_a_228_;
v___y_241_ = v_a_229_;
v___y_242_ = v_a_230_;
v___y_243_ = v_a_231_;
v___y_244_ = v_a_232_;
goto v___jp_234_;
}
}
else
{
uint8_t v_tag_270_; 
v_tag_270_ = 1;
struct lean_results_1 _res = {v___y_263_, v_tag_270_};
return _res;
}
}
}
v___jp_234_:
{
if (lean_ptr_tag(v_p_221_) == 1)
{
lean_object* v_v_245_; uint8_t v___x_246_; 
v_v_245_ = lean_ctor_get(v_p_221_, 1);
v___x_246_ = lean_nat_dec_eq(v_x_222_, v_v_245_);
if (v___x_246_ == 0)
{
lean_object* v___x_247_; 
v___x_247_ = lean_obj_once(&l_Int_Internal_Linear_Poly_checkCnstrOf___closed__2, &l_Int_Internal_Linear_Poly_checkCnstrOf___closed__2_once, _init_l_Int_Internal_Linear_Poly_checkCnstrOf___closed__2);
return l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_247_, v___y_235_, v___y_236_, v___y_237_, v___y_238_, v___y_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_);
}
else
{
lean_object* v___x_250_; uint8_t v_tag_251_; 
v___x_250_ = lean_box(0);
v_tag_251_ = 0;
struct lean_results_1 _res = {v___x_250_, v_tag_251_};
return _res;
}
}
else
{
lean_object* v___x_252_; 
v___x_252_ = lean_obj_once(&l_Int_Internal_Linear_Poly_checkCnstrOf___closed__4, &l_Int_Internal_Linear_Poly_checkCnstrOf___closed__4_once, _init_l_Int_Internal_Linear_Poly_checkCnstrOf___closed__4);
return l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_252_, v___y_235_, v___y_236_, v___y_237_, v___y_238_, v___y_239_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_);
}
}
}
}
LEAN_EXPORT lean_object* l_Int_Internal_Linear_Poly_checkCnstrOf___boxed(lean_object* v_p_271_, lean_object* v_x_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_){
_start:
{
lean_object* v_res_284_; 
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkCnstrOf(v_p_271_, v_x_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_, v_a_277_, v_a_278_, v_a_279_, v_a_280_, v_a_281_, v_a_282_);
v_res_284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_284_, 0, _res.v0);
}
lean_dec(v_a_282_);
lean_dec_ref(v_a_281_);
lean_dec(v_a_280_);
lean_dec_ref(v_a_279_);
lean_dec(v_a_278_);
lean_dec_ref(v_a_277_);
lean_dec(v_a_276_);
lean_dec_ref(v_a_275_);
lean_dec(v_a_274_);
lean_dec(v_a_273_);
lean_dec(v_x_272_);
lean_dec_ref(v_p_271_);
return v_res_284_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__0(lean_object* v_msg_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_){
_start:
{
lean_object* v___x_297_; lean_object* v___x_2888__overap_298_; lean_object* v___x_299_; 
v___x_297_ = lean_obj_once(&l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0___closed__0, &l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0___closed__0_once, _init_l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0___closed__0);
v___x_2888__overap_298_ = lean_panic_fn_borrowed(v___x_297_, v_msg_285_);
lean_inc(v___y_295_);
lean_inc_ref(v___y_294_);
lean_inc(v___y_293_);
lean_inc_ref(v___y_292_);
lean_inc(v___y_291_);
lean_inc_ref(v___y_290_);
lean_inc(v___y_289_);
lean_inc_ref(v___y_288_);
lean_inc(v___y_287_);
lean_inc(v___y_286_);
v___x_299_ = lean_apply_11(v___x_2888__overap_298_, v___y_286_, v___y_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_, v___y_292_, v___y_293_, v___y_294_, v___y_295_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_299_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_299_);
lean_dec_ref(v___x_299_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__0___boxed(lean_object* v_msg_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_, lean_object* v___y_311_){
_start:
{
lean_object* v_res_312_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__0(v_msg_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_, v___y_309_, v___y_310_);
v_res_312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_312_, 0, _res.v0);
}
lean_dec(v___y_310_);
lean_dec_ref(v___y_309_);
lean_dec(v___y_308_);
lean_dec_ref(v___y_307_);
lean_dec(v___y_306_);
lean_dec_ref(v___y_305_);
lean_dec(v___y_304_);
lean_dec_ref(v___y_303_);
lean_dec(v___y_302_);
lean_dec(v___y_301_);
return v_res_312_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__2(void){
_start:
{
lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_315_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__1));
v___x_316_ = lean_unsigned_to_nat(6u);
v___x_317_ = lean_unsigned_to_nat(49u);
v___x_318_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__0));
v___x_319_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_320_ = l_mkPanicMessageWithDecl(v___x_319_, v___x_318_, v___x_317_, v___x_316_, v___x_315_);
return v___x_320_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__3(void){
_start:
{
lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; 
v___x_321_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkCnstrOf___closed__3));
v___x_322_ = lean_unsigned_to_nat(30u);
v___x_323_ = lean_unsigned_to_nat(48u);
v___x_324_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__0));
v___x_325_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_326_ = l_mkPanicMessageWithDecl(v___x_325_, v___x_324_, v___x_323_, v___x_322_, v___x_321_);
return v___x_326_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5(lean_object* v_____s_327_, uint8_t v_isLower_328_, lean_object* v_as_329_, size_t v_sz_330_, size_t v_i_331_, lean_object* v_b_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_){
_start:
{
uint8_t v___x_344_; 
v___x_344_ = lean_usize_dec_lt(v_i_331_, v_sz_330_);
if (v___x_344_ == 0)
{
uint8_t v_tag_345_; 
v_tag_345_ = 0;
struct lean_results_1 _res = {v_b_332_, v_tag_345_};
return _res;
}
else
{
lean_object* v_snd_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_389_; 
v_snd_346_ = lean_ctor_get(v_b_332_, 1);
v_isSharedCheck_389_ = !lean_is_exclusive(v_b_332_);
if (v_isSharedCheck_389_ == 0)
{
lean_object* v_unused_390_; 
v_unused_390_ = lean_ctor_get(v_b_332_, 0);
lean_dec(v_unused_390_);
v___x_348_ = v_b_332_;
v_isShared_349_ = v_isSharedCheck_389_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_snd_346_);
lean_dec(v_b_332_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_389_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v_a_350_; lean_object* v_p_351_; lean_object* v___x_352_; lean_object* v_a_354_; lean_object* v___x_362_; lean_object* v___y_363_; uint8_t v___y_364_; 
v_a_350_ = lean_array_uget_borrowed(v_as_329_, v_i_331_);
v_p_351_ = lean_ctor_get(v_a_350_, 0);
v___x_352_ = lean_box(0);
v___x_362_ = lean_box(0);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkCnstrOf(v_p_351_, v_____s_327_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_);
v___y_363_ = _res.v0;
v___y_364_ = _res.v1;
}
if (v___y_364_ == 0)
{
lean_dec(v___y_363_);
if (lean_ptr_tag(v_p_351_) == 1)
{
lean_object* v_k_381_; lean_object* v___x_382_; uint8_t v___x_383_; 
v_k_381_ = lean_ctor_get(v_p_351_, 0);
v___x_382_ = lean_obj_once(&l_Int_Internal_Linear_Poly_checkCoeffs___closed__0, &l_Int_Internal_Linear_Poly_checkCoeffs___closed__0_once, _init_l_Int_Internal_Linear_Poly_checkCoeffs___closed__0);
v___x_383_ = lean_int_dec_lt(v_k_381_, v___x_382_);
if (v___x_383_ == 0)
{
if (v_isLower_328_ == 0)
{
lean_dec(v_snd_346_);
v_a_354_ = v___x_362_;
goto v___jp_353_;
}
else
{
goto v___jp_365_;
}
}
else
{
if (v_isLower_328_ == 0)
{
goto v___jp_365_;
}
else
{
lean_dec(v_snd_346_);
v_a_354_ = v___x_362_;
goto v___jp_353_;
}
}
}
else
{
lean_object* v___x_384_; lean_object* v___y_385_; uint8_t v___y_386_; 
lean_dec(v_snd_346_);
v___x_384_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_384_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_);
v___y_385_ = _res.v0;
v___y_386_ = _res.v1;
}
if (v___y_386_ == 0)
{
lean_dec(v___y_385_);
v_a_354_ = v___x_362_;
goto v___jp_353_;
}
else
{
uint8_t v_tag_387_; 
lean_del_object(v___x_348_);
v_tag_387_ = 1;
struct lean_results_1 _res = {v___y_385_, v_tag_387_};
return _res;
}
}
v___jp_365_:
{
lean_object* v___x_366_; lean_object* v___y_367_; uint8_t v___y_368_; 
v___x_366_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__2);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__0(v___x_366_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_);
v___y_367_ = _res.v0;
v___y_368_ = _res.v1;
}
if (v___y_368_ == 0)
{
if (lean_obj_tag(v___y_367_) == 0)
{
lean_object* v_a_369_; lean_object* v___x_371_; uint8_t v_isShared_372_; uint8_t v_isSharedCheck_378_; 
lean_del_object(v___x_348_);
v_a_369_ = lean_ctor_get(v___y_367_, 0);
v_isSharedCheck_378_ = !lean_is_exclusive(v___y_367_);
if (v_isSharedCheck_378_ == 0)
{
v___x_371_ = v___y_367_;
v_isShared_372_ = v_isSharedCheck_378_;
goto v_resetjp_370_;
}
else
{
lean_inc(v_a_369_);
lean_dec(v___y_367_);
v___x_371_ = lean_box(0);
v_isShared_372_ = v_isSharedCheck_378_;
goto v_resetjp_370_;
}
v_resetjp_370_:
{
lean_object* v___x_374_; 
if (v_isShared_372_ == 0)
{
lean_ctor_set_tag(v___x_371_, 1);
v___x_374_ = v___x_371_;
goto v_reusejp_373_;
}
else
{
lean_object* v_reuseFailAlloc_377_; 
v_reuseFailAlloc_377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_377_, 0, v_a_369_);
v___x_374_ = v_reuseFailAlloc_377_;
goto v_reusejp_373_;
}
v_reusejp_373_:
{
lean_object* v___x_375_; uint8_t v_tag_376_; 
v___x_375_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_375_, 0, v___x_374_);
lean_ctor_set(v___x_375_, 1, v_snd_346_);
v_tag_376_ = 0;
struct lean_results_1 _res = {v___x_375_, v_tag_376_};
return _res;
}
}
}
else
{
lean_object* v_a_379_; 
lean_dec(v_snd_346_);
v_a_379_ = lean_ctor_get(v___y_367_, 0);
lean_inc(v_a_379_);
lean_dec_ref_known(v___y_367_, 1);
v_a_354_ = v_a_379_;
goto v___jp_353_;
}
}
else
{
uint8_t v_tag_380_; 
lean_del_object(v___x_348_);
lean_dec(v_snd_346_);
v_tag_380_ = 1;
struct lean_results_1 _res = {v___y_367_, v_tag_380_};
return _res;
}
}
}
else
{
uint8_t v_tag_388_; 
lean_del_object(v___x_348_);
lean_dec(v_snd_346_);
v_tag_388_ = 1;
struct lean_results_1 _res = {v___y_363_, v_tag_388_};
return _res;
}
v___jp_353_:
{
lean_object* v___x_356_; 
if (v_isShared_349_ == 0)
{
lean_ctor_set(v___x_348_, 1, v_a_354_);
lean_ctor_set(v___x_348_, 0, v___x_352_);
v___x_356_ = v___x_348_;
goto v_reusejp_355_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v___x_352_);
lean_ctor_set(v_reuseFailAlloc_361_, 1, v_a_354_);
v___x_356_ = v_reuseFailAlloc_361_;
goto v_reusejp_355_;
}
v_reusejp_355_:
{
size_t v___x_357_; size_t v___x_358_; 
v___x_357_ = ((size_t)1ULL);
v___x_358_ = lean_usize_add(v_i_331_, v___x_357_);
v_i_331_ = v___x_358_;
v_b_332_ = v___x_356_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___boxed(lean_object** _args){
lean_object* v_____s_391_ = _args[0];
lean_object* v_isLower_392_ = _args[1];
lean_object* v_as_393_ = _args[2];
lean_object* v_sz_394_ = _args[3];
lean_object* v_i_395_ = _args[4];
lean_object* v_b_396_ = _args[5];
lean_object* v___y_397_ = _args[6];
lean_object* v___y_398_ = _args[7];
lean_object* v___y_399_ = _args[8];
lean_object* v___y_400_ = _args[9];
lean_object* v___y_401_ = _args[10];
lean_object* v___y_402_ = _args[11];
lean_object* v___y_403_ = _args[12];
lean_object* v___y_404_ = _args[13];
lean_object* v___y_405_ = _args[14];
lean_object* v___y_406_ = _args[15];
lean_object* v___y_407_ = _args[16];
_start:
{
uint8_t v_isLower_boxed_408_; size_t v_sz_boxed_409_; size_t v_i_boxed_410_; lean_object* v_res_411_; 
v_isLower_boxed_408_ = lean_unbox(v_isLower_392_);
v_sz_boxed_409_ = lean_unbox_usize(v_sz_394_);
lean_dec(v_sz_394_);
v_i_boxed_410_ = lean_unbox_usize(v_i_395_);
lean_dec(v_i_395_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5(v_____s_391_, v_isLower_boxed_408_, v_as_393_, v_sz_boxed_409_, v_i_boxed_410_, v_b_396_, v___y_397_, v___y_398_, v___y_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_);
v_res_411_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_411_, 0, _res.v0);
}
lean_dec(v___y_406_);
lean_dec_ref(v___y_405_);
lean_dec(v___y_404_);
lean_dec_ref(v___y_403_);
lean_dec(v___y_402_);
lean_dec_ref(v___y_401_);
lean_dec(v___y_400_);
lean_dec_ref(v___y_399_);
lean_dec(v___y_398_);
lean_dec(v___y_397_);
lean_dec_ref(v_as_393_);
lean_dec(v_____s_391_);
return v_res_411_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2(lean_object* v_____s_412_, uint8_t v_isLower_413_, lean_object* v_as_414_, size_t v_sz_415_, size_t v_i_416_, lean_object* v_b_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_, lean_object* v___y_422_, lean_object* v___y_423_, lean_object* v___y_424_, lean_object* v___y_425_, lean_object* v___y_426_, lean_object* v___y_427_){
_start:
{
uint8_t v___x_429_; 
v___x_429_ = lean_usize_dec_lt(v_i_416_, v_sz_415_);
if (v___x_429_ == 0)
{
uint8_t v_tag_430_; 
v_tag_430_ = 0;
struct lean_results_1 _res = {v_b_417_, v_tag_430_};
return _res;
}
else
{
lean_object* v_snd_431_; lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_474_; 
v_snd_431_ = lean_ctor_get(v_b_417_, 1);
v_isSharedCheck_474_ = !lean_is_exclusive(v_b_417_);
if (v_isSharedCheck_474_ == 0)
{
lean_object* v_unused_475_; 
v_unused_475_ = lean_ctor_get(v_b_417_, 0);
lean_dec(v_unused_475_);
v___x_433_ = v_b_417_;
v_isShared_434_ = v_isSharedCheck_474_;
goto v_resetjp_432_;
}
else
{
lean_inc(v_snd_431_);
lean_dec(v_b_417_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_474_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v_a_435_; lean_object* v_p_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v_a_440_; lean_object* v___y_448_; uint8_t v___y_449_; 
v_a_435_ = lean_array_uget_borrowed(v_as_414_, v_i_416_);
v_p_436_ = lean_ctor_get(v_a_435_, 0);
v___x_437_ = lean_box(0);
v___x_438_ = lean_box(0);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkCnstrOf(v_p_436_, v_____s_412_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_, v___y_427_);
v___y_448_ = _res.v0;
v___y_449_ = _res.v1;
}
if (v___y_449_ == 0)
{
lean_dec(v___y_448_);
if (lean_ptr_tag(v_p_436_) == 1)
{
lean_object* v_k_466_; lean_object* v___x_467_; uint8_t v___x_468_; 
v_k_466_ = lean_ctor_get(v_p_436_, 0);
v___x_467_ = lean_obj_once(&l_Int_Internal_Linear_Poly_checkCoeffs___closed__0, &l_Int_Internal_Linear_Poly_checkCoeffs___closed__0_once, _init_l_Int_Internal_Linear_Poly_checkCoeffs___closed__0);
v___x_468_ = lean_int_dec_lt(v_k_466_, v___x_467_);
if (v___x_468_ == 0)
{
if (v_isLower_413_ == 0)
{
lean_dec(v_snd_431_);
v_a_440_ = v___x_437_;
goto v___jp_439_;
}
else
{
goto v___jp_450_;
}
}
else
{
if (v_isLower_413_ == 0)
{
goto v___jp_450_;
}
else
{
lean_dec(v_snd_431_);
v_a_440_ = v___x_437_;
goto v___jp_439_;
}
}
}
else
{
lean_object* v___x_469_; lean_object* v___y_470_; uint8_t v___y_471_; 
lean_dec(v_snd_431_);
v___x_469_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_469_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_, v___y_427_);
v___y_470_ = _res.v0;
v___y_471_ = _res.v1;
}
if (v___y_471_ == 0)
{
lean_dec(v___y_470_);
v_a_440_ = v___x_437_;
goto v___jp_439_;
}
else
{
uint8_t v_tag_472_; 
lean_del_object(v___x_433_);
v_tag_472_ = 1;
struct lean_results_1 _res = {v___y_470_, v_tag_472_};
return _res;
}
}
v___jp_450_:
{
lean_object* v___x_451_; lean_object* v___y_452_; uint8_t v___y_453_; 
v___x_451_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__2);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__0(v___x_451_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_, v___y_427_);
v___y_452_ = _res.v0;
v___y_453_ = _res.v1;
}
if (v___y_453_ == 0)
{
if (lean_obj_tag(v___y_452_) == 0)
{
lean_object* v_a_454_; lean_object* v___x_456_; uint8_t v_isShared_457_; uint8_t v_isSharedCheck_463_; 
lean_del_object(v___x_433_);
v_a_454_ = lean_ctor_get(v___y_452_, 0);
v_isSharedCheck_463_ = !lean_is_exclusive(v___y_452_);
if (v_isSharedCheck_463_ == 0)
{
v___x_456_ = v___y_452_;
v_isShared_457_ = v_isSharedCheck_463_;
goto v_resetjp_455_;
}
else
{
lean_inc(v_a_454_);
lean_dec(v___y_452_);
v___x_456_ = lean_box(0);
v_isShared_457_ = v_isSharedCheck_463_;
goto v_resetjp_455_;
}
v_resetjp_455_:
{
lean_object* v___x_459_; 
if (v_isShared_457_ == 0)
{
lean_ctor_set_tag(v___x_456_, 1);
v___x_459_ = v___x_456_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_a_454_);
v___x_459_ = v_reuseFailAlloc_462_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
lean_object* v___x_460_; uint8_t v_tag_461_; 
v___x_460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_460_, 0, v___x_459_);
lean_ctor_set(v___x_460_, 1, v_snd_431_);
v_tag_461_ = 0;
struct lean_results_1 _res = {v___x_460_, v_tag_461_};
return _res;
}
}
}
else
{
lean_object* v_a_464_; 
lean_dec(v_snd_431_);
v_a_464_ = lean_ctor_get(v___y_452_, 0);
lean_inc(v_a_464_);
lean_dec_ref_known(v___y_452_, 1);
v_a_440_ = v_a_464_;
goto v___jp_439_;
}
}
else
{
uint8_t v_tag_465_; 
lean_del_object(v___x_433_);
lean_dec(v_snd_431_);
v_tag_465_ = 1;
struct lean_results_1 _res = {v___y_452_, v_tag_465_};
return _res;
}
}
}
else
{
uint8_t v_tag_473_; 
lean_del_object(v___x_433_);
lean_dec(v_snd_431_);
v_tag_473_ = 1;
struct lean_results_1 _res = {v___y_448_, v_tag_473_};
return _res;
}
v___jp_439_:
{
lean_object* v___x_442_; 
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 1, v_a_440_);
lean_ctor_set(v___x_433_, 0, v___x_438_);
v___x_442_ = v___x_433_;
goto v_reusejp_441_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v___x_438_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v_a_440_);
v___x_442_ = v_reuseFailAlloc_447_;
goto v_reusejp_441_;
}
v_reusejp_441_:
{
size_t v___x_443_; size_t v___x_444_; 
v___x_443_ = ((size_t)1ULL);
v___x_444_ = lean_usize_add(v_i_416_, v___x_443_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5(v_____s_412_, v_isLower_413_, v_as_414_, v_sz_415_, v___x_444_, v___x_442_, v___y_418_, v___y_419_, v___y_420_, v___y_421_, v___y_422_, v___y_423_, v___y_424_, v___y_425_, v___y_426_, v___y_427_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2___boxed(lean_object** _args){
lean_object* v_____s_476_ = _args[0];
lean_object* v_isLower_477_ = _args[1];
lean_object* v_as_478_ = _args[2];
lean_object* v_sz_479_ = _args[3];
lean_object* v_i_480_ = _args[4];
lean_object* v_b_481_ = _args[5];
lean_object* v___y_482_ = _args[6];
lean_object* v___y_483_ = _args[7];
lean_object* v___y_484_ = _args[8];
lean_object* v___y_485_ = _args[9];
lean_object* v___y_486_ = _args[10];
lean_object* v___y_487_ = _args[11];
lean_object* v___y_488_ = _args[12];
lean_object* v___y_489_ = _args[13];
lean_object* v___y_490_ = _args[14];
lean_object* v___y_491_ = _args[15];
lean_object* v___y_492_ = _args[16];
_start:
{
uint8_t v_isLower_boxed_493_; size_t v_sz_boxed_494_; size_t v_i_boxed_495_; lean_object* v_res_496_; 
v_isLower_boxed_493_ = lean_unbox(v_isLower_477_);
v_sz_boxed_494_ = lean_unbox_usize(v_sz_479_);
lean_dec(v_sz_479_);
v_i_boxed_495_ = lean_unbox_usize(v_i_480_);
lean_dec(v_i_480_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2(v_____s_476_, v_isLower_boxed_493_, v_as_478_, v_sz_boxed_494_, v_i_boxed_495_, v_b_481_, v___y_482_, v___y_483_, v___y_484_, v___y_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_);
v_res_496_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_496_, 0, _res.v0);
}
lean_dec(v___y_491_);
lean_dec_ref(v___y_490_);
lean_dec(v___y_489_);
lean_dec_ref(v___y_488_);
lean_dec(v___y_487_);
lean_dec_ref(v___y_486_);
lean_dec(v___y_485_);
lean_dec_ref(v___y_484_);
lean_dec(v___y_483_);
lean_dec(v___y_482_);
lean_dec_ref(v_as_478_);
lean_dec(v_____s_476_);
return v_res_496_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__3_spec__5(lean_object* v_____s_497_, uint8_t v_isLower_498_, lean_object* v_as_499_, size_t v_sz_500_, size_t v_i_501_, lean_object* v_b_502_, lean_object* v___y_503_, lean_object* v___y_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_){
_start:
{
uint8_t v___x_514_; 
v___x_514_ = lean_usize_dec_lt(v_i_501_, v_sz_500_);
if (v___x_514_ == 0)
{
uint8_t v_tag_515_; 
v_tag_515_ = 0;
struct lean_results_1 _res = {v_b_502_, v_tag_515_};
return _res;
}
else
{
lean_object* v_snd_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_552_; 
v_snd_516_ = lean_ctor_get(v_b_502_, 1);
v_isSharedCheck_552_ = !lean_is_exclusive(v_b_502_);
if (v_isSharedCheck_552_ == 0)
{
lean_object* v_unused_553_; 
v_unused_553_ = lean_ctor_get(v_b_502_, 0);
lean_dec(v_unused_553_);
v___x_518_ = v_b_502_;
v_isShared_519_ = v_isSharedCheck_552_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_snd_516_);
lean_dec(v_b_502_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_552_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v_a_520_; lean_object* v_p_521_; lean_object* v___x_522_; lean_object* v_a_524_; lean_object* v___x_532_; lean_object* v___y_533_; uint8_t v___y_534_; 
v_a_520_ = lean_array_uget_borrowed(v_as_499_, v_i_501_);
v_p_521_ = lean_ctor_get(v_a_520_, 0);
v___x_522_ = lean_box(0);
v___x_532_ = lean_box(0);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkCnstrOf(v_p_521_, v_____s_497_, v___y_503_, v___y_504_, v___y_505_, v___y_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_);
v___y_533_ = _res.v0;
v___y_534_ = _res.v1;
}
if (v___y_534_ == 0)
{
lean_dec(v___y_533_);
if (lean_ptr_tag(v_p_521_) == 1)
{
lean_object* v_k_544_; lean_object* v___x_545_; uint8_t v___x_546_; 
v_k_544_ = lean_ctor_get(v_p_521_, 0);
v___x_545_ = lean_obj_once(&l_Int_Internal_Linear_Poly_checkCoeffs___closed__0, &l_Int_Internal_Linear_Poly_checkCoeffs___closed__0_once, _init_l_Int_Internal_Linear_Poly_checkCoeffs___closed__0);
v___x_546_ = lean_int_dec_lt(v_k_544_, v___x_545_);
if (v___x_546_ == 0)
{
if (v_isLower_498_ == 0)
{
lean_dec(v_snd_516_);
v_a_524_ = v___x_532_;
goto v___jp_523_;
}
else
{
goto v___jp_535_;
}
}
else
{
if (v_isLower_498_ == 0)
{
goto v___jp_535_;
}
else
{
lean_dec(v_snd_516_);
v_a_524_ = v___x_532_;
goto v___jp_523_;
}
}
}
else
{
lean_object* v___x_547_; lean_object* v___y_548_; uint8_t v___y_549_; 
lean_dec(v_snd_516_);
v___x_547_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_547_, v___y_503_, v___y_504_, v___y_505_, v___y_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_);
v___y_548_ = _res.v0;
v___y_549_ = _res.v1;
}
if (v___y_549_ == 0)
{
lean_dec(v___y_548_);
v_a_524_ = v___x_532_;
goto v___jp_523_;
}
else
{
uint8_t v_tag_550_; 
lean_del_object(v___x_518_);
v_tag_550_ = 1;
struct lean_results_1 _res = {v___y_548_, v_tag_550_};
return _res;
}
}
v___jp_535_:
{
lean_object* v___x_536_; lean_object* v___y_537_; uint8_t v___y_538_; 
v___x_536_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__2);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__0(v___x_536_, v___y_503_, v___y_504_, v___y_505_, v___y_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_);
v___y_537_ = _res.v0;
v___y_538_ = _res.v1;
}
if (v___y_538_ == 0)
{
if (lean_obj_tag(v___y_537_) == 0)
{
lean_object* v___x_539_; lean_object* v___x_540_; uint8_t v_tag_541_; 
lean_del_object(v___x_518_);
v___x_539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_539_, 0, v___y_537_);
v___x_540_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_540_, 0, v___x_539_);
lean_ctor_set(v___x_540_, 1, v_snd_516_);
v_tag_541_ = 0;
struct lean_results_1 _res = {v___x_540_, v_tag_541_};
return _res;
}
else
{
lean_object* v_a_542_; 
lean_dec(v_snd_516_);
v_a_542_ = lean_ctor_get(v___y_537_, 0);
lean_inc(v_a_542_);
lean_dec_ref_known(v___y_537_, 1);
v_a_524_ = v_a_542_;
goto v___jp_523_;
}
}
else
{
uint8_t v_tag_543_; 
lean_del_object(v___x_518_);
lean_dec(v_snd_516_);
v_tag_543_ = 1;
struct lean_results_1 _res = {v___y_537_, v_tag_543_};
return _res;
}
}
}
else
{
uint8_t v_tag_551_; 
lean_del_object(v___x_518_);
lean_dec(v_snd_516_);
v_tag_551_ = 1;
struct lean_results_1 _res = {v___y_533_, v_tag_551_};
return _res;
}
v___jp_523_:
{
lean_object* v___x_526_; 
if (v_isShared_519_ == 0)
{
lean_ctor_set(v___x_518_, 1, v_a_524_);
lean_ctor_set(v___x_518_, 0, v___x_522_);
v___x_526_ = v___x_518_;
goto v_reusejp_525_;
}
else
{
lean_object* v_reuseFailAlloc_531_; 
v_reuseFailAlloc_531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_531_, 0, v___x_522_);
lean_ctor_set(v_reuseFailAlloc_531_, 1, v_a_524_);
v___x_526_ = v_reuseFailAlloc_531_;
goto v_reusejp_525_;
}
v_reusejp_525_:
{
size_t v___x_527_; size_t v___x_528_; 
v___x_527_ = ((size_t)1ULL);
v___x_528_ = lean_usize_add(v_i_501_, v___x_527_);
v_i_501_ = v___x_528_;
v_b_502_ = v___x_526_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__3_spec__5___boxed(lean_object** _args){
lean_object* v_____s_554_ = _args[0];
lean_object* v_isLower_555_ = _args[1];
lean_object* v_as_556_ = _args[2];
lean_object* v_sz_557_ = _args[3];
lean_object* v_i_558_ = _args[4];
lean_object* v_b_559_ = _args[5];
lean_object* v___y_560_ = _args[6];
lean_object* v___y_561_ = _args[7];
lean_object* v___y_562_ = _args[8];
lean_object* v___y_563_ = _args[9];
lean_object* v___y_564_ = _args[10];
lean_object* v___y_565_ = _args[11];
lean_object* v___y_566_ = _args[12];
lean_object* v___y_567_ = _args[13];
lean_object* v___y_568_ = _args[14];
lean_object* v___y_569_ = _args[15];
lean_object* v___y_570_ = _args[16];
_start:
{
uint8_t v_isLower_boxed_571_; size_t v_sz_boxed_572_; size_t v_i_boxed_573_; lean_object* v_res_574_; 
v_isLower_boxed_571_ = lean_unbox(v_isLower_555_);
v_sz_boxed_572_ = lean_unbox_usize(v_sz_557_);
lean_dec(v_sz_557_);
v_i_boxed_573_ = lean_unbox_usize(v_i_558_);
lean_dec(v_i_558_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__3_spec__5(v_____s_554_, v_isLower_boxed_571_, v_as_556_, v_sz_boxed_572_, v_i_boxed_573_, v_b_559_, v___y_560_, v___y_561_, v___y_562_, v___y_563_, v___y_564_, v___y_565_, v___y_566_, v___y_567_, v___y_568_, v___y_569_);
v_res_574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_574_, 0, _res.v0);
}
lean_dec(v___y_569_);
lean_dec_ref(v___y_568_);
lean_dec(v___y_567_);
lean_dec_ref(v___y_566_);
lean_dec(v___y_565_);
lean_dec_ref(v___y_564_);
lean_dec(v___y_563_);
lean_dec_ref(v___y_562_);
lean_dec(v___y_561_);
lean_dec(v___y_560_);
lean_dec_ref(v_as_556_);
lean_dec(v_____s_554_);
return v_res_574_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__3(lean_object* v_____s_575_, uint8_t v_isLower_576_, lean_object* v_as_577_, size_t v_sz_578_, size_t v_i_579_, lean_object* v_b_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_){
_start:
{
uint8_t v___x_592_; 
v___x_592_ = lean_usize_dec_lt(v_i_579_, v_sz_578_);
if (v___x_592_ == 0)
{
uint8_t v_tag_593_; 
v_tag_593_ = 0;
struct lean_results_1 _res = {v_b_580_, v_tag_593_};
return _res;
}
else
{
lean_object* v_snd_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_630_; 
v_snd_594_ = lean_ctor_get(v_b_580_, 1);
v_isSharedCheck_630_ = !lean_is_exclusive(v_b_580_);
if (v_isSharedCheck_630_ == 0)
{
lean_object* v_unused_631_; 
v_unused_631_ = lean_ctor_get(v_b_580_, 0);
lean_dec(v_unused_631_);
v___x_596_ = v_b_580_;
v_isShared_597_ = v_isSharedCheck_630_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_snd_594_);
lean_dec(v_b_580_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_630_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v_a_598_; lean_object* v_p_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v_a_603_; lean_object* v___y_611_; uint8_t v___y_612_; 
v_a_598_ = lean_array_uget_borrowed(v_as_577_, v_i_579_);
v_p_599_ = lean_ctor_get(v_a_598_, 0);
v___x_600_ = lean_box(0);
v___x_601_ = lean_box(0);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkCnstrOf(v_p_599_, v_____s_575_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
v___y_611_ = _res.v0;
v___y_612_ = _res.v1;
}
if (v___y_612_ == 0)
{
lean_dec(v___y_611_);
if (lean_ptr_tag(v_p_599_) == 1)
{
lean_object* v_k_622_; lean_object* v___x_623_; uint8_t v___x_624_; 
v_k_622_ = lean_ctor_get(v_p_599_, 0);
v___x_623_ = lean_obj_once(&l_Int_Internal_Linear_Poly_checkCoeffs___closed__0, &l_Int_Internal_Linear_Poly_checkCoeffs___closed__0_once, _init_l_Int_Internal_Linear_Poly_checkCoeffs___closed__0);
v___x_624_ = lean_int_dec_lt(v_k_622_, v___x_623_);
if (v___x_624_ == 0)
{
if (v_isLower_576_ == 0)
{
lean_dec(v_snd_594_);
v_a_603_ = v___x_600_;
goto v___jp_602_;
}
else
{
goto v___jp_613_;
}
}
else
{
if (v_isLower_576_ == 0)
{
goto v___jp_613_;
}
else
{
lean_dec(v_snd_594_);
v_a_603_ = v___x_600_;
goto v___jp_602_;
}
}
}
else
{
lean_object* v___x_625_; lean_object* v___y_626_; uint8_t v___y_627_; 
lean_dec(v_snd_594_);
v___x_625_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_625_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
v___y_626_ = _res.v0;
v___y_627_ = _res.v1;
}
if (v___y_627_ == 0)
{
lean_dec(v___y_626_);
v_a_603_ = v___x_600_;
goto v___jp_602_;
}
else
{
uint8_t v_tag_628_; 
lean_del_object(v___x_596_);
v_tag_628_ = 1;
struct lean_results_1 _res = {v___y_626_, v_tag_628_};
return _res;
}
}
v___jp_613_:
{
lean_object* v___x_614_; lean_object* v___y_615_; uint8_t v___y_616_; 
v___x_614_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2_spec__5___closed__2);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__0(v___x_614_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
v___y_615_ = _res.v0;
v___y_616_ = _res.v1;
}
if (v___y_616_ == 0)
{
if (lean_obj_tag(v___y_615_) == 0)
{
lean_object* v___x_617_; lean_object* v___x_618_; uint8_t v_tag_619_; 
lean_del_object(v___x_596_);
v___x_617_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_617_, 0, v___y_615_);
v___x_618_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_618_, 0, v___x_617_);
lean_ctor_set(v___x_618_, 1, v_snd_594_);
v_tag_619_ = 0;
struct lean_results_1 _res = {v___x_618_, v_tag_619_};
return _res;
}
else
{
lean_object* v_a_620_; 
lean_dec(v_snd_594_);
v_a_620_ = lean_ctor_get(v___y_615_, 0);
lean_inc(v_a_620_);
lean_dec_ref_known(v___y_615_, 1);
v_a_603_ = v_a_620_;
goto v___jp_602_;
}
}
else
{
uint8_t v_tag_621_; 
lean_del_object(v___x_596_);
lean_dec(v_snd_594_);
v_tag_621_ = 1;
struct lean_results_1 _res = {v___y_615_, v_tag_621_};
return _res;
}
}
}
else
{
uint8_t v_tag_629_; 
lean_del_object(v___x_596_);
lean_dec(v_snd_594_);
v_tag_629_ = 1;
struct lean_results_1 _res = {v___y_611_, v_tag_629_};
return _res;
}
v___jp_602_:
{
lean_object* v___x_605_; 
if (v_isShared_597_ == 0)
{
lean_ctor_set(v___x_596_, 1, v_a_603_);
lean_ctor_set(v___x_596_, 0, v___x_601_);
v___x_605_ = v___x_596_;
goto v_reusejp_604_;
}
else
{
lean_object* v_reuseFailAlloc_610_; 
v_reuseFailAlloc_610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_610_, 0, v___x_601_);
lean_ctor_set(v_reuseFailAlloc_610_, 1, v_a_603_);
v___x_605_ = v_reuseFailAlloc_610_;
goto v_reusejp_604_;
}
v_reusejp_604_:
{
size_t v___x_606_; size_t v___x_607_; 
v___x_606_ = ((size_t)1ULL);
v___x_607_ = lean_usize_add(v_i_579_, v___x_606_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__3_spec__5(v_____s_575_, v_isLower_576_, v_as_577_, v_sz_578_, v___x_607_, v___x_605_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_);
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__3___boxed(lean_object** _args){
lean_object* v_____s_632_ = _args[0];
lean_object* v_isLower_633_ = _args[1];
lean_object* v_as_634_ = _args[2];
lean_object* v_sz_635_ = _args[3];
lean_object* v_i_636_ = _args[4];
lean_object* v_b_637_ = _args[5];
lean_object* v___y_638_ = _args[6];
lean_object* v___y_639_ = _args[7];
lean_object* v___y_640_ = _args[8];
lean_object* v___y_641_ = _args[9];
lean_object* v___y_642_ = _args[10];
lean_object* v___y_643_ = _args[11];
lean_object* v___y_644_ = _args[12];
lean_object* v___y_645_ = _args[13];
lean_object* v___y_646_ = _args[14];
lean_object* v___y_647_ = _args[15];
lean_object* v___y_648_ = _args[16];
_start:
{
uint8_t v_isLower_boxed_649_; size_t v_sz_boxed_650_; size_t v_i_boxed_651_; lean_object* v_res_652_; 
v_isLower_boxed_649_ = lean_unbox(v_isLower_633_);
v_sz_boxed_650_ = lean_unbox_usize(v_sz_635_);
lean_dec(v_sz_635_);
v_i_boxed_651_ = lean_unbox_usize(v_i_636_);
lean_dec(v_i_636_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__3(v_____s_632_, v_isLower_boxed_649_, v_as_634_, v_sz_boxed_650_, v_i_boxed_651_, v_b_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_, v___y_645_, v___y_646_, v___y_647_);
v_res_652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_652_, 0, _res.v0);
}
lean_dec(v___y_647_);
lean_dec_ref(v___y_646_);
lean_dec(v___y_645_);
lean_dec_ref(v___y_644_);
lean_dec(v___y_643_);
lean_dec_ref(v___y_642_);
lean_dec(v___y_641_);
lean_dec_ref(v___y_640_);
lean_dec(v___y_639_);
lean_dec(v___y_638_);
lean_dec_ref(v_as_634_);
lean_dec(v_____s_632_);
return v_res_652_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1(lean_object* v_init_653_, lean_object* v_____s_654_, uint8_t v_isLower_655_, lean_object* v_n_656_, lean_object* v_b_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_, lean_object* v___y_665_, lean_object* v___y_666_, lean_object* v___y_667_){
_start:
{
if (lean_ptr_tag(v_n_656_) == 0)
{
lean_object* v_cs_669_; lean_object* v___x_670_; lean_object* v___x_671_; size_t v_sz_672_; size_t v___x_673_; lean_object* v___y_674_; uint8_t v___y_675_; 
v_cs_669_ = lean_ctor_get(v_n_656_, 0);
v___x_670_ = lean_box(0);
v___x_671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_671_, 0, v___x_670_);
lean_ctor_set(v___x_671_, 1, v_b_657_);
v_sz_672_ = lean_array_size(v_cs_669_);
v___x_673_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__2(v_init_653_, v_____s_654_, v_isLower_655_, v_cs_669_, v_sz_672_, v___x_673_, v___x_671_, v___y_658_, v___y_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_, v___y_666_, v___y_667_);
v___y_674_ = _res.v0;
v___y_675_ = _res.v1;
}
if (v___y_675_ == 0)
{
lean_object* v_fst_676_; 
v_fst_676_ = lean_ctor_get(v___y_674_, 0);
if (!lean_is_scalar(v_fst_676_))
{
lean_object* v_val_680_; uint8_t v_tag_681_; 
lean_inc_ref(v_fst_676_);
lean_dec(v___y_674_);
v_val_680_ = lean_ctor_get(v_fst_676_, 0);
lean_inc(v_val_680_);
lean_dec_ref_known(v_fst_676_, 1);
v_tag_681_ = 0;
struct lean_results_1 _res = {v_val_680_, v_tag_681_};
return _res;
}
else
{
lean_object* v_snd_677_; lean_object* v___x_678_; uint8_t v_tag_679_; 
v_snd_677_ = lean_ctor_get(v___y_674_, 1);
lean_inc(v_snd_677_);
lean_dec(v___y_674_);
v___x_678_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_678_, 0, v_snd_677_);
v_tag_679_ = 0;
struct lean_results_1 _res = {v___x_678_, v_tag_679_};
return _res;
}
}
else
{
uint8_t v_tag_682_; 
v_tag_682_ = 1;
struct lean_results_1 _res = {v___y_674_, v_tag_682_};
return _res;
}
}
else
{
lean_object* v_vs_683_; lean_object* v___x_684_; lean_object* v___x_685_; size_t v_sz_686_; size_t v___x_687_; lean_object* v___y_688_; uint8_t v___y_689_; 
v_vs_683_ = lean_ctor_get(v_n_656_, 0);
v___x_684_ = lean_box(0);
v___x_685_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_685_, 0, v___x_684_);
lean_ctor_set(v___x_685_, 1, v_b_657_);
v_sz_686_ = lean_array_size(v_vs_683_);
v___x_687_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__3(v_____s_654_, v_isLower_655_, v_vs_683_, v_sz_686_, v___x_687_, v___x_685_, v___y_658_, v___y_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_, v___y_664_, v___y_665_, v___y_666_, v___y_667_);
v___y_688_ = _res.v0;
v___y_689_ = _res.v1;
}
if (v___y_689_ == 0)
{
lean_object* v_fst_690_; 
v_fst_690_ = lean_ctor_get(v___y_688_, 0);
if (!lean_is_scalar(v_fst_690_))
{
lean_object* v_val_694_; uint8_t v_tag_695_; 
lean_inc_ref(v_fst_690_);
lean_dec(v___y_688_);
v_val_694_ = lean_ctor_get(v_fst_690_, 0);
lean_inc(v_val_694_);
lean_dec_ref_known(v_fst_690_, 1);
v_tag_695_ = 0;
struct lean_results_1 _res = {v_val_694_, v_tag_695_};
return _res;
}
else
{
lean_object* v_snd_691_; lean_object* v___x_692_; uint8_t v_tag_693_; 
v_snd_691_ = lean_ctor_get(v___y_688_, 1);
lean_inc(v_snd_691_);
lean_dec(v___y_688_);
v___x_692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_692_, 0, v_snd_691_);
v_tag_693_ = 0;
struct lean_results_1 _res = {v___x_692_, v_tag_693_};
return _res;
}
}
else
{
uint8_t v_tag_696_; 
v_tag_696_ = 1;
struct lean_results_1 _res = {v___y_688_, v_tag_696_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__2(lean_object* v_init_697_, lean_object* v_____s_698_, uint8_t v_isLower_699_, lean_object* v_as_700_, size_t v_sz_701_, size_t v_i_702_, lean_object* v_b_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_, lean_object* v___y_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_){
_start:
{
uint8_t v___x_715_; 
v___x_715_ = lean_usize_dec_lt(v_i_702_, v_sz_701_);
if (v___x_715_ == 0)
{
uint8_t v_tag_716_; 
v_tag_716_ = 0;
struct lean_results_1 _res = {v_b_703_, v_tag_716_};
return _res;
}
else
{
lean_object* v_snd_717_; lean_object* v___x_719_; uint8_t v_isShared_720_; uint8_t v_isSharedCheck_739_; 
v_snd_717_ = lean_ctor_get(v_b_703_, 1);
v_isSharedCheck_739_ = !lean_is_exclusive(v_b_703_);
if (v_isSharedCheck_739_ == 0)
{
lean_object* v_unused_740_; 
v_unused_740_ = lean_ctor_get(v_b_703_, 0);
lean_dec(v_unused_740_);
v___x_719_ = v_b_703_;
v_isShared_720_ = v_isSharedCheck_739_;
goto v_resetjp_718_;
}
else
{
lean_inc(v_snd_717_);
lean_dec(v_b_703_);
v___x_719_ = lean_box(0);
v_isShared_720_ = v_isSharedCheck_739_;
goto v_resetjp_718_;
}
v_resetjp_718_:
{
lean_object* v___x_721_; lean_object* v_a_722_; lean_object* v___y_723_; uint8_t v___y_724_; 
v___x_721_ = lean_box(0);
v_a_722_ = lean_array_uget_borrowed(v_as_700_, v_i_702_);
lean_inc(v_snd_717_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1(v_init_697_, v_____s_698_, v_isLower_699_, v_a_722_, v_snd_717_, v___y_704_, v___y_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_, v___y_710_, v___y_711_, v___y_712_, v___y_713_);
v___y_723_ = _res.v0;
v___y_724_ = _res.v1;
}
if (v___y_724_ == 0)
{
if (lean_obj_tag(v___y_723_) == 0)
{
lean_object* v___x_725_; lean_object* v___x_727_; 
v___x_725_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_725_, 0, v___y_723_);
if (v_isShared_720_ == 0)
{
lean_ctor_set(v___x_719_, 0, v___x_725_);
v___x_727_ = v___x_719_;
goto v_reusejp_726_;
}
else
{
lean_object* v_reuseFailAlloc_729_; 
v_reuseFailAlloc_729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_729_, 0, v___x_725_);
lean_ctor_set(v_reuseFailAlloc_729_, 1, v_snd_717_);
v___x_727_ = v_reuseFailAlloc_729_;
goto v_reusejp_726_;
}
v_reusejp_726_:
{
uint8_t v_tag_728_; 
v_tag_728_ = 0;
struct lean_results_1 _res = {v___x_727_, v_tag_728_};
return _res;
}
}
else
{
lean_object* v_a_730_; lean_object* v___x_732_; 
lean_dec(v_snd_717_);
v_a_730_ = lean_ctor_get(v___y_723_, 0);
lean_inc(v_a_730_);
lean_dec_ref_known(v___y_723_, 1);
if (v_isShared_720_ == 0)
{
lean_ctor_set(v___x_719_, 1, v_a_730_);
lean_ctor_set(v___x_719_, 0, v___x_721_);
v___x_732_ = v___x_719_;
goto v_reusejp_731_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v___x_721_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v_a_730_);
v___x_732_ = v_reuseFailAlloc_737_;
goto v_reusejp_731_;
}
v_reusejp_731_:
{
size_t v___x_733_; size_t v___x_734_; 
v___x_733_ = ((size_t)1ULL);
v___x_734_ = lean_usize_add(v_i_702_, v___x_733_);
v_i_702_ = v___x_734_;
v_b_703_ = v___x_732_;
goto _start;
}
}
}
else
{
uint8_t v_tag_738_; 
lean_del_object(v___x_719_);
lean_dec(v_snd_717_);
v_tag_738_ = 1;
struct lean_results_1 _res = {v___y_723_, v_tag_738_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__2___boxed(lean_object** _args){
lean_object* v_init_741_ = _args[0];
lean_object* v_____s_742_ = _args[1];
lean_object* v_isLower_743_ = _args[2];
lean_object* v_as_744_ = _args[3];
lean_object* v_sz_745_ = _args[4];
lean_object* v_i_746_ = _args[5];
lean_object* v_b_747_ = _args[6];
lean_object* v___y_748_ = _args[7];
lean_object* v___y_749_ = _args[8];
lean_object* v___y_750_ = _args[9];
lean_object* v___y_751_ = _args[10];
lean_object* v___y_752_ = _args[11];
lean_object* v___y_753_ = _args[12];
lean_object* v___y_754_ = _args[13];
lean_object* v___y_755_ = _args[14];
lean_object* v___y_756_ = _args[15];
lean_object* v___y_757_ = _args[16];
lean_object* v___y_758_ = _args[17];
_start:
{
uint8_t v_isLower_boxed_759_; size_t v_sz_boxed_760_; size_t v_i_boxed_761_; lean_object* v_res_762_; 
v_isLower_boxed_759_ = lean_unbox(v_isLower_743_);
v_sz_boxed_760_ = lean_unbox_usize(v_sz_745_);
lean_dec(v_sz_745_);
v_i_boxed_761_ = lean_unbox_usize(v_i_746_);
lean_dec(v_i_746_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1_spec__2(v_init_741_, v_____s_742_, v_isLower_boxed_759_, v_as_744_, v_sz_boxed_760_, v_i_boxed_761_, v_b_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_, v___y_752_, v___y_753_, v___y_754_, v___y_755_, v___y_756_, v___y_757_);
v_res_762_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_762_, 0, _res.v0);
}
lean_dec(v___y_757_);
lean_dec_ref(v___y_756_);
lean_dec(v___y_755_);
lean_dec_ref(v___y_754_);
lean_dec(v___y_753_);
lean_dec_ref(v___y_752_);
lean_dec(v___y_751_);
lean_dec_ref(v___y_750_);
lean_dec(v___y_749_);
lean_dec(v___y_748_);
lean_dec_ref(v_as_744_);
lean_dec(v_____s_742_);
return v_res_762_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1___boxed(lean_object* v_init_763_, lean_object* v_____s_764_, lean_object* v_isLower_765_, lean_object* v_n_766_, lean_object* v_b_767_, lean_object* v___y_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_){
_start:
{
uint8_t v_isLower_boxed_779_; lean_object* v_res_780_; 
v_isLower_boxed_779_ = lean_unbox(v_isLower_765_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1(v_init_763_, v_____s_764_, v_isLower_boxed_779_, v_n_766_, v_b_767_, v___y_768_, v___y_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_, v___y_774_, v___y_775_, v___y_776_, v___y_777_);
v_res_780_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_780_, 0, _res.v0);
}
lean_dec(v___y_777_);
lean_dec_ref(v___y_776_);
lean_dec(v___y_775_);
lean_dec_ref(v___y_774_);
lean_dec(v___y_773_);
lean_dec_ref(v___y_772_);
lean_dec(v___y_771_);
lean_dec_ref(v___y_770_);
lean_dec(v___y_769_);
lean_dec(v___y_768_);
lean_dec_ref(v_n_766_);
lean_dec(v_____s_764_);
return v_res_780_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1(lean_object* v_____s_781_, uint8_t v_isLower_782_, lean_object* v_t_783_, lean_object* v_init_784_, lean_object* v___y_785_, lean_object* v___y_786_, lean_object* v___y_787_, lean_object* v___y_788_, lean_object* v___y_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_){
_start:
{
lean_object* v_root_796_; lean_object* v_tail_797_; lean_object* v___y_798_; uint8_t v___y_799_; 
v_root_796_ = lean_ctor_get(v_t_783_, 0);
v_tail_797_ = lean_ctor_get(v_t_783_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__1(v_init_784_, v_____s_781_, v_isLower_782_, v_root_796_, v_init_784_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_);
v___y_798_ = _res.v0;
v___y_799_ = _res.v1;
}
if (v___y_799_ == 0)
{
if (lean_obj_tag(v___y_798_) == 0)
{
lean_object* v_a_800_; uint8_t v_tag_801_; 
v_a_800_ = lean_ctor_get(v___y_798_, 0);
lean_inc(v_a_800_);
lean_dec_ref_known(v___y_798_, 1);
v_tag_801_ = 0;
struct lean_results_1 _res = {v_a_800_, v_tag_801_};
return _res;
}
else
{
lean_object* v_a_802_; lean_object* v___x_803_; lean_object* v___x_804_; size_t v_sz_805_; size_t v___x_806_; lean_object* v___y_807_; uint8_t v___y_808_; 
v_a_802_ = lean_ctor_get(v___y_798_, 0);
lean_inc(v_a_802_);
lean_dec_ref_known(v___y_798_, 1);
v___x_803_ = lean_box(0);
v___x_804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_804_, 0, v___x_803_);
lean_ctor_set(v___x_804_, 1, v_a_802_);
v_sz_805_ = lean_array_size(v_tail_797_);
v___x_806_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1_spec__2(v_____s_781_, v_isLower_782_, v_tail_797_, v_sz_805_, v___x_806_, v___x_804_, v___y_785_, v___y_786_, v___y_787_, v___y_788_, v___y_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_);
v___y_807_ = _res.v0;
v___y_808_ = _res.v1;
}
if (v___y_808_ == 0)
{
lean_object* v_fst_809_; 
v_fst_809_ = lean_ctor_get(v___y_807_, 0);
if (!lean_is_scalar(v_fst_809_))
{
lean_object* v_val_812_; uint8_t v_tag_813_; 
lean_inc_ref(v_fst_809_);
lean_dec(v___y_807_);
v_val_812_ = lean_ctor_get(v_fst_809_, 0);
lean_inc(v_val_812_);
lean_dec_ref_known(v_fst_809_, 1);
v_tag_813_ = 0;
struct lean_results_1 _res = {v_val_812_, v_tag_813_};
return _res;
}
else
{
lean_object* v_snd_810_; uint8_t v_tag_811_; 
v_snd_810_ = lean_ctor_get(v___y_807_, 1);
lean_inc(v_snd_810_);
lean_dec(v___y_807_);
v_tag_811_ = 0;
struct lean_results_1 _res = {v_snd_810_, v_tag_811_};
return _res;
}
}
else
{
uint8_t v_tag_814_; 
v_tag_814_ = 1;
struct lean_results_1 _res = {v___y_807_, v_tag_814_};
return _res;
}
}
}
else
{
uint8_t v_tag_815_; 
v_tag_815_ = 1;
struct lean_results_1 _res = {v___y_798_, v_tag_815_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1___boxed(lean_object* v_____s_816_, lean_object* v_isLower_817_, lean_object* v_t_818_, lean_object* v_init_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_, lean_object* v___y_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_){
_start:
{
uint8_t v_isLower_boxed_831_; lean_object* v_res_832_; 
v_isLower_boxed_831_ = lean_unbox(v_isLower_817_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1(v_____s_816_, v_isLower_boxed_831_, v_t_818_, v_init_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_, v___y_824_, v___y_825_, v___y_826_, v___y_827_, v___y_828_, v___y_829_);
v_res_832_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_832_, 0, _res.v0);
}
lean_dec(v___y_829_);
lean_dec_ref(v___y_828_);
lean_dec(v___y_827_);
lean_dec_ref(v___y_826_);
lean_dec(v___y_825_);
lean_dec_ref(v___y_824_);
lean_dec(v___y_823_);
lean_dec_ref(v___y_822_);
lean_dec(v___y_821_);
lean_dec(v___y_820_);
lean_dec_ref(v_t_818_);
lean_dec(v_____s_816_);
return v_res_832_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__5_spec__11(uint8_t v_isLower_833_, lean_object* v_as_834_, size_t v_sz_835_, size_t v_i_836_, lean_object* v_b_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_, lean_object* v___y_844_, lean_object* v___y_845_, lean_object* v___y_846_, lean_object* v___y_847_){
_start:
{
uint8_t v___x_849_; 
v___x_849_ = lean_usize_dec_lt(v_i_836_, v_sz_835_);
if (v___x_849_ == 0)
{
uint8_t v_tag_850_; 
v_tag_850_ = 0;
struct lean_results_1 _res = {v_b_837_, v_tag_850_};
return _res;
}
else
{
lean_object* v_snd_851_; lean_object* v___x_853_; uint8_t v_isShared_854_; uint8_t v_isSharedCheck_870_; 
v_snd_851_ = lean_ctor_get(v_b_837_, 1);
v_isSharedCheck_870_ = !lean_is_exclusive(v_b_837_);
if (v_isSharedCheck_870_ == 0)
{
lean_object* v_unused_871_; 
v_unused_871_ = lean_ctor_get(v_b_837_, 0);
lean_dec(v_unused_871_);
v___x_853_ = v_b_837_;
v_isShared_854_ = v_isSharedCheck_870_;
goto v_resetjp_852_;
}
else
{
lean_inc(v_snd_851_);
lean_dec(v_b_837_);
v___x_853_ = lean_box(0);
v_isShared_854_ = v_isSharedCheck_870_;
goto v_resetjp_852_;
}
v_resetjp_852_:
{
lean_object* v___x_855_; lean_object* v_a_856_; lean_object* v___x_857_; lean_object* v___y_858_; uint8_t v___y_859_; 
v___x_855_ = lean_box(0);
v_a_856_ = lean_array_uget_borrowed(v_as_834_, v_i_836_);
v___x_857_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1(v_snd_851_, v_isLower_833_, v_a_856_, v___x_857_, v___y_838_, v___y_839_, v___y_840_, v___y_841_, v___y_842_, v___y_843_, v___y_844_, v___y_845_, v___y_846_, v___y_847_);
v___y_858_ = _res.v0;
v___y_859_ = _res.v1;
}
if (v___y_859_ == 0)
{
lean_object* v___x_860_; lean_object* v___x_861_; lean_object* v___x_863_; 
lean_dec(v___y_858_);
v___x_860_ = lean_unsigned_to_nat(1u);
v___x_861_ = lean_nat_add(v_snd_851_, v___x_860_);
lean_dec(v_snd_851_);
if (v_isShared_854_ == 0)
{
lean_ctor_set(v___x_853_, 1, v___x_861_);
lean_ctor_set(v___x_853_, 0, v___x_855_);
v___x_863_ = v___x_853_;
goto v_reusejp_862_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_868_, 1, v___x_861_);
v___x_863_ = v_reuseFailAlloc_868_;
goto v_reusejp_862_;
}
v_reusejp_862_:
{
size_t v___x_864_; size_t v___x_865_; 
v___x_864_ = ((size_t)1ULL);
v___x_865_ = lean_usize_add(v_i_836_, v___x_864_);
v_i_836_ = v___x_865_;
v_b_837_ = v___x_863_;
goto _start;
}
}
else
{
uint8_t v_tag_869_; 
lean_del_object(v___x_853_);
lean_dec(v_snd_851_);
v_tag_869_ = 1;
struct lean_results_1 _res = {v___y_858_, v_tag_869_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__5_spec__11___boxed(lean_object* v_isLower_872_, lean_object* v_as_873_, lean_object* v_sz_874_, lean_object* v_i_875_, lean_object* v_b_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_){
_start:
{
uint8_t v_isLower_boxed_888_; size_t v_sz_boxed_889_; size_t v_i_boxed_890_; lean_object* v_res_891_; 
v_isLower_boxed_888_ = lean_unbox(v_isLower_872_);
v_sz_boxed_889_ = lean_unbox_usize(v_sz_874_);
lean_dec(v_sz_874_);
v_i_boxed_890_ = lean_unbox_usize(v_i_875_);
lean_dec(v_i_875_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__5_spec__11(v_isLower_boxed_888_, v_as_873_, v_sz_boxed_889_, v_i_boxed_890_, v_b_876_, v___y_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_);
v_res_891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_891_, 0, _res.v0);
}
lean_dec(v___y_886_);
lean_dec_ref(v___y_885_);
lean_dec(v___y_884_);
lean_dec_ref(v___y_883_);
lean_dec(v___y_882_);
lean_dec_ref(v___y_881_);
lean_dec(v___y_880_);
lean_dec_ref(v___y_879_);
lean_dec(v___y_878_);
lean_dec(v___y_877_);
lean_dec_ref(v_as_873_);
return v_res_891_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__5(uint8_t v_isLower_892_, lean_object* v_as_893_, size_t v_sz_894_, size_t v_i_895_, lean_object* v_b_896_, lean_object* v___y_897_, lean_object* v___y_898_, lean_object* v___y_899_, lean_object* v___y_900_, lean_object* v___y_901_, lean_object* v___y_902_, lean_object* v___y_903_, lean_object* v___y_904_, lean_object* v___y_905_, lean_object* v___y_906_){
_start:
{
uint8_t v___x_908_; 
v___x_908_ = lean_usize_dec_lt(v_i_895_, v_sz_894_);
if (v___x_908_ == 0)
{
uint8_t v_tag_909_; 
v_tag_909_ = 0;
struct lean_results_1 _res = {v_b_896_, v_tag_909_};
return _res;
}
else
{
lean_object* v_snd_910_; lean_object* v___x_912_; uint8_t v_isShared_913_; uint8_t v_isSharedCheck_929_; 
v_snd_910_ = lean_ctor_get(v_b_896_, 1);
v_isSharedCheck_929_ = !lean_is_exclusive(v_b_896_);
if (v_isSharedCheck_929_ == 0)
{
lean_object* v_unused_930_; 
v_unused_930_ = lean_ctor_get(v_b_896_, 0);
lean_dec(v_unused_930_);
v___x_912_ = v_b_896_;
v_isShared_913_ = v_isSharedCheck_929_;
goto v_resetjp_911_;
}
else
{
lean_inc(v_snd_910_);
lean_dec(v_b_896_);
v___x_912_ = lean_box(0);
v_isShared_913_ = v_isSharedCheck_929_;
goto v_resetjp_911_;
}
v_resetjp_911_:
{
lean_object* v___x_914_; lean_object* v_a_915_; lean_object* v___x_916_; lean_object* v___y_917_; uint8_t v___y_918_; 
v___x_914_ = lean_box(0);
v_a_915_ = lean_array_uget_borrowed(v_as_893_, v_i_895_);
v___x_916_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1(v_snd_910_, v_isLower_892_, v_a_915_, v___x_916_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_);
v___y_917_ = _res.v0;
v___y_918_ = _res.v1;
}
if (v___y_918_ == 0)
{
lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_922_; 
lean_dec(v___y_917_);
v___x_919_ = lean_unsigned_to_nat(1u);
v___x_920_ = lean_nat_add(v_snd_910_, v___x_919_);
lean_dec(v_snd_910_);
if (v_isShared_913_ == 0)
{
lean_ctor_set(v___x_912_, 1, v___x_920_);
lean_ctor_set(v___x_912_, 0, v___x_914_);
v___x_922_ = v___x_912_;
goto v_reusejp_921_;
}
else
{
lean_object* v_reuseFailAlloc_927_; 
v_reuseFailAlloc_927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_927_, 0, v___x_914_);
lean_ctor_set(v_reuseFailAlloc_927_, 1, v___x_920_);
v___x_922_ = v_reuseFailAlloc_927_;
goto v_reusejp_921_;
}
v_reusejp_921_:
{
size_t v___x_923_; size_t v___x_924_; 
v___x_923_ = ((size_t)1ULL);
v___x_924_ = lean_usize_add(v_i_895_, v___x_923_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__5_spec__11(v_isLower_892_, v_as_893_, v_sz_894_, v___x_924_, v___x_922_, v___y_897_, v___y_898_, v___y_899_, v___y_900_, v___y_901_, v___y_902_, v___y_903_, v___y_904_, v___y_905_, v___y_906_);
}
}
else
{
uint8_t v_tag_928_; 
lean_del_object(v___x_912_);
lean_dec(v_snd_910_);
v_tag_928_ = 1;
struct lean_results_1 _res = {v___y_917_, v_tag_928_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__5___boxed(lean_object* v_isLower_931_, lean_object* v_as_932_, lean_object* v_sz_933_, lean_object* v_i_934_, lean_object* v_b_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_){
_start:
{
uint8_t v_isLower_boxed_947_; size_t v_sz_boxed_948_; size_t v_i_boxed_949_; lean_object* v_res_950_; 
v_isLower_boxed_947_ = lean_unbox(v_isLower_931_);
v_sz_boxed_948_ = lean_unbox_usize(v_sz_933_);
lean_dec(v_sz_933_);
v_i_boxed_949_ = lean_unbox_usize(v_i_934_);
lean_dec(v_i_934_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__5(v_isLower_boxed_947_, v_as_932_, v_sz_boxed_948_, v_i_boxed_949_, v_b_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_);
v_res_950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_950_, 0, _res.v0);
}
lean_dec(v___y_945_);
lean_dec_ref(v___y_944_);
lean_dec(v___y_943_);
lean_dec_ref(v___y_942_);
lean_dec(v___y_941_);
lean_dec_ref(v___y_940_);
lean_dec(v___y_939_);
lean_dec_ref(v___y_938_);
lean_dec(v___y_937_);
lean_dec(v___y_936_);
lean_dec_ref(v_as_932_);
return v_res_950_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__9_spec__11(uint8_t v_isLower_951_, lean_object* v_as_952_, size_t v_sz_953_, size_t v_i_954_, lean_object* v_b_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_, lean_object* v___y_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_){
_start:
{
uint8_t v___x_967_; 
v___x_967_ = lean_usize_dec_lt(v_i_954_, v_sz_953_);
if (v___x_967_ == 0)
{
uint8_t v_tag_968_; 
v_tag_968_ = 0;
struct lean_results_1 _res = {v_b_955_, v_tag_968_};
return _res;
}
else
{
lean_object* v_snd_969_; lean_object* v___x_971_; uint8_t v_isShared_972_; uint8_t v_isSharedCheck_988_; 
v_snd_969_ = lean_ctor_get(v_b_955_, 1);
v_isSharedCheck_988_ = !lean_is_exclusive(v_b_955_);
if (v_isSharedCheck_988_ == 0)
{
lean_object* v_unused_989_; 
v_unused_989_ = lean_ctor_get(v_b_955_, 0);
lean_dec(v_unused_989_);
v___x_971_ = v_b_955_;
v_isShared_972_ = v_isSharedCheck_988_;
goto v_resetjp_970_;
}
else
{
lean_inc(v_snd_969_);
lean_dec(v_b_955_);
v___x_971_ = lean_box(0);
v_isShared_972_ = v_isSharedCheck_988_;
goto v_resetjp_970_;
}
v_resetjp_970_:
{
lean_object* v___x_973_; lean_object* v_a_974_; lean_object* v___x_975_; lean_object* v___y_976_; uint8_t v___y_977_; 
v___x_973_ = lean_box(0);
v_a_974_ = lean_array_uget_borrowed(v_as_952_, v_i_954_);
v___x_975_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1(v_snd_969_, v_isLower_951_, v_a_974_, v___x_975_, v___y_956_, v___y_957_, v___y_958_, v___y_959_, v___y_960_, v___y_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_);
v___y_976_ = _res.v0;
v___y_977_ = _res.v1;
}
if (v___y_977_ == 0)
{
lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_981_; 
lean_dec(v___y_976_);
v___x_978_ = lean_unsigned_to_nat(1u);
v___x_979_ = lean_nat_add(v_snd_969_, v___x_978_);
lean_dec(v_snd_969_);
if (v_isShared_972_ == 0)
{
lean_ctor_set(v___x_971_, 1, v___x_979_);
lean_ctor_set(v___x_971_, 0, v___x_973_);
v___x_981_ = v___x_971_;
goto v_reusejp_980_;
}
else
{
lean_object* v_reuseFailAlloc_986_; 
v_reuseFailAlloc_986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_986_, 0, v___x_973_);
lean_ctor_set(v_reuseFailAlloc_986_, 1, v___x_979_);
v___x_981_ = v_reuseFailAlloc_986_;
goto v_reusejp_980_;
}
v_reusejp_980_:
{
size_t v___x_982_; size_t v___x_983_; 
v___x_982_ = ((size_t)1ULL);
v___x_983_ = lean_usize_add(v_i_954_, v___x_982_);
v_i_954_ = v___x_983_;
v_b_955_ = v___x_981_;
goto _start;
}
}
else
{
uint8_t v_tag_987_; 
lean_del_object(v___x_971_);
lean_dec(v_snd_969_);
v_tag_987_ = 1;
struct lean_results_1 _res = {v___y_976_, v_tag_987_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__9_spec__11___boxed(lean_object* v_isLower_990_, lean_object* v_as_991_, lean_object* v_sz_992_, lean_object* v_i_993_, lean_object* v_b_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_){
_start:
{
uint8_t v_isLower_boxed_1006_; size_t v_sz_boxed_1007_; size_t v_i_boxed_1008_; lean_object* v_res_1009_; 
v_isLower_boxed_1006_ = lean_unbox(v_isLower_990_);
v_sz_boxed_1007_ = lean_unbox_usize(v_sz_992_);
lean_dec(v_sz_992_);
v_i_boxed_1008_ = lean_unbox_usize(v_i_993_);
lean_dec(v_i_993_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__9_spec__11(v_isLower_boxed_1006_, v_as_991_, v_sz_boxed_1007_, v_i_boxed_1008_, v_b_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_);
v_res_1009_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1009_, 0, _res.v0);
}
lean_dec(v___y_1004_);
lean_dec_ref(v___y_1003_);
lean_dec(v___y_1002_);
lean_dec_ref(v___y_1001_);
lean_dec(v___y_1000_);
lean_dec_ref(v___y_999_);
lean_dec(v___y_998_);
lean_dec_ref(v___y_997_);
lean_dec(v___y_996_);
lean_dec(v___y_995_);
lean_dec_ref(v_as_991_);
return v_res_1009_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__9(uint8_t v_isLower_1010_, lean_object* v_as_1011_, size_t v_sz_1012_, size_t v_i_1013_, lean_object* v_b_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_, lean_object* v___y_1022_, lean_object* v___y_1023_, lean_object* v___y_1024_){
_start:
{
uint8_t v___x_1026_; 
v___x_1026_ = lean_usize_dec_lt(v_i_1013_, v_sz_1012_);
if (v___x_1026_ == 0)
{
uint8_t v_tag_1027_; 
v_tag_1027_ = 0;
struct lean_results_1 _res = {v_b_1014_, v_tag_1027_};
return _res;
}
else
{
lean_object* v_snd_1028_; lean_object* v___x_1030_; uint8_t v_isShared_1031_; uint8_t v_isSharedCheck_1047_; 
v_snd_1028_ = lean_ctor_get(v_b_1014_, 1);
v_isSharedCheck_1047_ = !lean_is_exclusive(v_b_1014_);
if (v_isSharedCheck_1047_ == 0)
{
lean_object* v_unused_1048_; 
v_unused_1048_ = lean_ctor_get(v_b_1014_, 0);
lean_dec(v_unused_1048_);
v___x_1030_ = v_b_1014_;
v_isShared_1031_ = v_isSharedCheck_1047_;
goto v_resetjp_1029_;
}
else
{
lean_inc(v_snd_1028_);
lean_dec(v_b_1014_);
v___x_1030_ = lean_box(0);
v_isShared_1031_ = v_isSharedCheck_1047_;
goto v_resetjp_1029_;
}
v_resetjp_1029_:
{
lean_object* v___x_1032_; lean_object* v_a_1033_; lean_object* v___x_1034_; lean_object* v___y_1035_; uint8_t v___y_1036_; 
v___x_1032_ = lean_box(0);
v_a_1033_ = lean_array_uget_borrowed(v_as_1011_, v_i_1013_);
v___x_1034_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__1(v_snd_1028_, v_isLower_1010_, v_a_1033_, v___x_1034_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_);
v___y_1035_ = _res.v0;
v___y_1036_ = _res.v1;
}
if (v___y_1036_ == 0)
{
lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1040_; 
lean_dec(v___y_1035_);
v___x_1037_ = lean_unsigned_to_nat(1u);
v___x_1038_ = lean_nat_add(v_snd_1028_, v___x_1037_);
lean_dec(v_snd_1028_);
if (v_isShared_1031_ == 0)
{
lean_ctor_set(v___x_1030_, 1, v___x_1038_);
lean_ctor_set(v___x_1030_, 0, v___x_1032_);
v___x_1040_ = v___x_1030_;
goto v_reusejp_1039_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v___x_1032_);
lean_ctor_set(v_reuseFailAlloc_1045_, 1, v___x_1038_);
v___x_1040_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1039_;
}
v_reusejp_1039_:
{
size_t v___x_1041_; size_t v___x_1042_; 
v___x_1041_ = ((size_t)1ULL);
v___x_1042_ = lean_usize_add(v_i_1013_, v___x_1041_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__9_spec__11(v_isLower_1010_, v_as_1011_, v_sz_1012_, v___x_1042_, v___x_1040_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_, v___y_1022_, v___y_1023_, v___y_1024_);
}
}
else
{
uint8_t v_tag_1046_; 
lean_del_object(v___x_1030_);
lean_dec(v_snd_1028_);
v_tag_1046_ = 1;
struct lean_results_1 _res = {v___y_1035_, v_tag_1046_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__9___boxed(lean_object* v_isLower_1049_, lean_object* v_as_1050_, lean_object* v_sz_1051_, lean_object* v_i_1052_, lean_object* v_b_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_){
_start:
{
uint8_t v_isLower_boxed_1065_; size_t v_sz_boxed_1066_; size_t v_i_boxed_1067_; lean_object* v_res_1068_; 
v_isLower_boxed_1065_ = lean_unbox(v_isLower_1049_);
v_sz_boxed_1066_ = lean_unbox_usize(v_sz_1051_);
lean_dec(v_sz_1051_);
v_i_boxed_1067_ = lean_unbox_usize(v_i_1052_);
lean_dec(v_i_1052_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__9(v_isLower_boxed_1065_, v_as_1050_, v_sz_boxed_1066_, v_i_boxed_1067_, v_b_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_, v___y_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_);
v_res_1068_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1068_, 0, _res.v0);
}
lean_dec(v___y_1063_);
lean_dec_ref(v___y_1062_);
lean_dec(v___y_1061_);
lean_dec_ref(v___y_1060_);
lean_dec(v___y_1059_);
lean_dec_ref(v___y_1058_);
lean_dec(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec(v___y_1055_);
lean_dec(v___y_1054_);
lean_dec_ref(v_as_1050_);
return v_res_1068_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4(lean_object* v_init_1069_, uint8_t v_isLower_1070_, lean_object* v_n_1071_, lean_object* v_b_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_){
_start:
{
if (lean_ptr_tag(v_n_1071_) == 0)
{
lean_object* v_cs_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; size_t v_sz_1087_; size_t v___x_1088_; lean_object* v___y_1089_; uint8_t v___y_1090_; 
v_cs_1084_ = lean_ctor_get(v_n_1071_, 0);
v___x_1085_ = lean_box(0);
v___x_1086_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1086_, 0, v___x_1085_);
lean_ctor_set(v___x_1086_, 1, v_b_1072_);
v_sz_1087_ = lean_array_size(v_cs_1084_);
v___x_1088_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__8(v_init_1069_, v_isLower_1070_, v_cs_1084_, v_sz_1087_, v___x_1088_, v___x_1086_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_);
v___y_1089_ = _res.v0;
v___y_1090_ = _res.v1;
}
if (v___y_1090_ == 0)
{
lean_object* v_fst_1091_; 
v_fst_1091_ = lean_ctor_get(v___y_1089_, 0);
if (!lean_is_scalar(v_fst_1091_))
{
lean_object* v_val_1095_; uint8_t v_tag_1096_; 
lean_inc_ref(v_fst_1091_);
lean_dec(v___y_1089_);
v_val_1095_ = lean_ctor_get(v_fst_1091_, 0);
lean_inc(v_val_1095_);
lean_dec_ref_known(v_fst_1091_, 1);
v_tag_1096_ = 0;
struct lean_results_1 _res = {v_val_1095_, v_tag_1096_};
return _res;
}
else
{
lean_object* v_snd_1092_; lean_object* v___x_1093_; uint8_t v_tag_1094_; 
v_snd_1092_ = lean_ctor_get(v___y_1089_, 1);
lean_inc(v_snd_1092_);
lean_dec(v___y_1089_);
v___x_1093_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1093_, 0, v_snd_1092_);
v_tag_1094_ = 0;
struct lean_results_1 _res = {v___x_1093_, v_tag_1094_};
return _res;
}
}
else
{
uint8_t v_tag_1097_; 
v_tag_1097_ = 1;
struct lean_results_1 _res = {v___y_1089_, v_tag_1097_};
return _res;
}
}
else
{
lean_object* v_vs_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; size_t v_sz_1101_; size_t v___x_1102_; lean_object* v___y_1103_; uint8_t v___y_1104_; 
v_vs_1098_ = lean_ctor_get(v_n_1071_, 0);
v___x_1099_ = lean_box(0);
v___x_1100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1100_, 0, v___x_1099_);
lean_ctor_set(v___x_1100_, 1, v_b_1072_);
v_sz_1101_ = lean_array_size(v_vs_1098_);
v___x_1102_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__9(v_isLower_1070_, v_vs_1098_, v_sz_1101_, v___x_1102_, v___x_1100_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_);
v___y_1103_ = _res.v0;
v___y_1104_ = _res.v1;
}
if (v___y_1104_ == 0)
{
lean_object* v_fst_1105_; 
v_fst_1105_ = lean_ctor_get(v___y_1103_, 0);
if (!lean_is_scalar(v_fst_1105_))
{
lean_object* v_val_1109_; uint8_t v_tag_1110_; 
lean_inc_ref(v_fst_1105_);
lean_dec(v___y_1103_);
v_val_1109_ = lean_ctor_get(v_fst_1105_, 0);
lean_inc(v_val_1109_);
lean_dec_ref_known(v_fst_1105_, 1);
v_tag_1110_ = 0;
struct lean_results_1 _res = {v_val_1109_, v_tag_1110_};
return _res;
}
else
{
lean_object* v_snd_1106_; lean_object* v___x_1107_; uint8_t v_tag_1108_; 
v_snd_1106_ = lean_ctor_get(v___y_1103_, 1);
lean_inc(v_snd_1106_);
lean_dec(v___y_1103_);
v___x_1107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1107_, 0, v_snd_1106_);
v_tag_1108_ = 0;
struct lean_results_1 _res = {v___x_1107_, v_tag_1108_};
return _res;
}
}
else
{
uint8_t v_tag_1111_; 
v_tag_1111_ = 1;
struct lean_results_1 _res = {v___y_1103_, v_tag_1111_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__8(lean_object* v_init_1112_, uint8_t v_isLower_1113_, lean_object* v_as_1114_, size_t v_sz_1115_, size_t v_i_1116_, lean_object* v_b_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_){
_start:
{
uint8_t v___x_1129_; 
v___x_1129_ = lean_usize_dec_lt(v_i_1116_, v_sz_1115_);
if (v___x_1129_ == 0)
{
uint8_t v_tag_1130_; 
v_tag_1130_ = 0;
struct lean_results_1 _res = {v_b_1117_, v_tag_1130_};
return _res;
}
else
{
lean_object* v_snd_1131_; lean_object* v___x_1133_; uint8_t v_isShared_1134_; uint8_t v_isSharedCheck_1153_; 
v_snd_1131_ = lean_ctor_get(v_b_1117_, 1);
v_isSharedCheck_1153_ = !lean_is_exclusive(v_b_1117_);
if (v_isSharedCheck_1153_ == 0)
{
lean_object* v_unused_1154_; 
v_unused_1154_ = lean_ctor_get(v_b_1117_, 0);
lean_dec(v_unused_1154_);
v___x_1133_ = v_b_1117_;
v_isShared_1134_ = v_isSharedCheck_1153_;
goto v_resetjp_1132_;
}
else
{
lean_inc(v_snd_1131_);
lean_dec(v_b_1117_);
v___x_1133_ = lean_box(0);
v_isShared_1134_ = v_isSharedCheck_1153_;
goto v_resetjp_1132_;
}
v_resetjp_1132_:
{
lean_object* v___x_1135_; lean_object* v_a_1136_; lean_object* v___y_1137_; uint8_t v___y_1138_; 
v___x_1135_ = lean_box(0);
v_a_1136_ = lean_array_uget_borrowed(v_as_1114_, v_i_1116_);
lean_inc(v_snd_1131_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4(v_init_1112_, v_isLower_1113_, v_a_1136_, v_snd_1131_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_, v___y_1124_, v___y_1125_, v___y_1126_, v___y_1127_);
v___y_1137_ = _res.v0;
v___y_1138_ = _res.v1;
}
if (v___y_1138_ == 0)
{
if (lean_obj_tag(v___y_1137_) == 0)
{
lean_object* v___x_1139_; lean_object* v___x_1141_; 
v___x_1139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1139_, 0, v___y_1137_);
if (v_isShared_1134_ == 0)
{
lean_ctor_set(v___x_1133_, 0, v___x_1139_);
v___x_1141_ = v___x_1133_;
goto v_reusejp_1140_;
}
else
{
lean_object* v_reuseFailAlloc_1143_; 
v_reuseFailAlloc_1143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1143_, 0, v___x_1139_);
lean_ctor_set(v_reuseFailAlloc_1143_, 1, v_snd_1131_);
v___x_1141_ = v_reuseFailAlloc_1143_;
goto v_reusejp_1140_;
}
v_reusejp_1140_:
{
uint8_t v_tag_1142_; 
v_tag_1142_ = 0;
struct lean_results_1 _res = {v___x_1141_, v_tag_1142_};
return _res;
}
}
else
{
lean_object* v_a_1144_; lean_object* v___x_1146_; 
lean_dec(v_snd_1131_);
v_a_1144_ = lean_ctor_get(v___y_1137_, 0);
lean_inc(v_a_1144_);
lean_dec_ref_known(v___y_1137_, 1);
if (v_isShared_1134_ == 0)
{
lean_ctor_set(v___x_1133_, 1, v_a_1144_);
lean_ctor_set(v___x_1133_, 0, v___x_1135_);
v___x_1146_ = v___x_1133_;
goto v_reusejp_1145_;
}
else
{
lean_object* v_reuseFailAlloc_1151_; 
v_reuseFailAlloc_1151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1151_, 0, v___x_1135_);
lean_ctor_set(v_reuseFailAlloc_1151_, 1, v_a_1144_);
v___x_1146_ = v_reuseFailAlloc_1151_;
goto v_reusejp_1145_;
}
v_reusejp_1145_:
{
size_t v___x_1147_; size_t v___x_1148_; 
v___x_1147_ = ((size_t)1ULL);
v___x_1148_ = lean_usize_add(v_i_1116_, v___x_1147_);
v_i_1116_ = v___x_1148_;
v_b_1117_ = v___x_1146_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1152_; 
lean_del_object(v___x_1133_);
lean_dec(v_snd_1131_);
v_tag_1152_ = 1;
struct lean_results_1 _res = {v___y_1137_, v_tag_1152_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__8___boxed(lean_object** _args){
lean_object* v_init_1155_ = _args[0];
lean_object* v_isLower_1156_ = _args[1];
lean_object* v_as_1157_ = _args[2];
lean_object* v_sz_1158_ = _args[3];
lean_object* v_i_1159_ = _args[4];
lean_object* v_b_1160_ = _args[5];
lean_object* v___y_1161_ = _args[6];
lean_object* v___y_1162_ = _args[7];
lean_object* v___y_1163_ = _args[8];
lean_object* v___y_1164_ = _args[9];
lean_object* v___y_1165_ = _args[10];
lean_object* v___y_1166_ = _args[11];
lean_object* v___y_1167_ = _args[12];
lean_object* v___y_1168_ = _args[13];
lean_object* v___y_1169_ = _args[14];
lean_object* v___y_1170_ = _args[15];
lean_object* v___y_1171_ = _args[16];
_start:
{
uint8_t v_isLower_boxed_1172_; size_t v_sz_boxed_1173_; size_t v_i_boxed_1174_; lean_object* v_res_1175_; 
v_isLower_boxed_1172_ = lean_unbox(v_isLower_1156_);
v_sz_boxed_1173_ = lean_unbox_usize(v_sz_1158_);
lean_dec(v_sz_1158_);
v_i_boxed_1174_ = lean_unbox_usize(v_i_1159_);
lean_dec(v_i_1159_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4_spec__8(v_init_1155_, v_isLower_boxed_1172_, v_as_1157_, v_sz_boxed_1173_, v_i_boxed_1174_, v_b_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_, v___y_1170_);
v_res_1175_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1175_, 0, _res.v0);
}
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1169_);
lean_dec(v___y_1168_);
lean_dec_ref(v___y_1167_);
lean_dec(v___y_1166_);
lean_dec_ref(v___y_1165_);
lean_dec(v___y_1164_);
lean_dec_ref(v___y_1163_);
lean_dec(v___y_1162_);
lean_dec(v___y_1161_);
lean_dec_ref(v_as_1157_);
lean_dec(v_init_1155_);
return v_res_1175_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4___boxed(lean_object* v_init_1176_, lean_object* v_isLower_1177_, lean_object* v_n_1178_, lean_object* v_b_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_){
_start:
{
uint8_t v_isLower_boxed_1191_; lean_object* v_res_1192_; 
v_isLower_boxed_1191_ = lean_unbox(v_isLower_1177_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4(v_init_1176_, v_isLower_boxed_1191_, v_n_1178_, v_b_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
v_res_1192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1192_, 0, _res.v0);
}
lean_dec(v___y_1189_);
lean_dec_ref(v___y_1188_);
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec(v___y_1183_);
lean_dec_ref(v___y_1182_);
lean_dec(v___y_1181_);
lean_dec(v___y_1180_);
lean_dec_ref(v_n_1178_);
lean_dec(v_init_1176_);
return v_res_1192_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2(uint8_t v_isLower_1193_, lean_object* v_t_1194_, lean_object* v_init_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_){
_start:
{
lean_object* v_root_1207_; lean_object* v_tail_1208_; lean_object* v___y_1209_; uint8_t v___y_1210_; 
v_root_1207_ = lean_ctor_get(v_t_1194_, 0);
v_tail_1208_ = lean_ctor_get(v_t_1194_, 1);
lean_inc(v_init_1195_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__4(v_init_1195_, v_isLower_1193_, v_root_1207_, v_init_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_);
v___y_1209_ = _res.v0;
v___y_1210_ = _res.v1;
}
lean_dec(v_init_1195_);
if (v___y_1210_ == 0)
{
if (lean_obj_tag(v___y_1209_) == 0)
{
lean_object* v_a_1211_; uint8_t v_tag_1212_; 
v_a_1211_ = lean_ctor_get(v___y_1209_, 0);
lean_inc(v_a_1211_);
lean_dec_ref_known(v___y_1209_, 1);
v_tag_1212_ = 0;
struct lean_results_1 _res = {v_a_1211_, v_tag_1212_};
return _res;
}
else
{
lean_object* v_a_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; size_t v_sz_1216_; size_t v___x_1217_; lean_object* v___y_1218_; uint8_t v___y_1219_; 
v_a_1213_ = lean_ctor_get(v___y_1209_, 0);
lean_inc(v_a_1213_);
lean_dec_ref_known(v___y_1209_, 1);
v___x_1214_ = lean_box(0);
v___x_1215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1215_, 0, v___x_1214_);
lean_ctor_set(v___x_1215_, 1, v_a_1213_);
v_sz_1216_ = lean_array_size(v_tail_1208_);
v___x_1217_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2_spec__5(v_isLower_1193_, v_tail_1208_, v_sz_1216_, v___x_1217_, v___x_1215_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_);
v___y_1218_ = _res.v0;
v___y_1219_ = _res.v1;
}
if (v___y_1219_ == 0)
{
lean_object* v_fst_1220_; 
v_fst_1220_ = lean_ctor_get(v___y_1218_, 0);
if (!lean_is_scalar(v_fst_1220_))
{
lean_object* v_val_1223_; uint8_t v_tag_1224_; 
lean_inc_ref(v_fst_1220_);
lean_dec(v___y_1218_);
v_val_1223_ = lean_ctor_get(v_fst_1220_, 0);
lean_inc(v_val_1223_);
lean_dec_ref_known(v_fst_1220_, 1);
v_tag_1224_ = 0;
struct lean_results_1 _res = {v_val_1223_, v_tag_1224_};
return _res;
}
else
{
lean_object* v_snd_1221_; uint8_t v_tag_1222_; 
v_snd_1221_ = lean_ctor_get(v___y_1218_, 1);
lean_inc(v_snd_1221_);
lean_dec(v___y_1218_);
v_tag_1222_ = 0;
struct lean_results_1 _res = {v_snd_1221_, v_tag_1222_};
return _res;
}
}
else
{
uint8_t v_tag_1225_; 
v_tag_1225_ = 1;
struct lean_results_1 _res = {v___y_1218_, v_tag_1225_};
return _res;
}
}
}
else
{
uint8_t v_tag_1226_; 
v_tag_1226_ = 1;
struct lean_results_1 _res = {v___y_1209_, v_tag_1226_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2___boxed(lean_object* v_isLower_1227_, lean_object* v_t_1228_, lean_object* v_init_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_){
_start:
{
uint8_t v_isLower_boxed_1241_; lean_object* v_res_1242_; 
v_isLower_boxed_1241_ = lean_unbox(v_isLower_1227_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2(v_isLower_boxed_1241_, v_t_1228_, v_init_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_, v___y_1238_, v___y_1239_);
v_res_1242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1242_, 0, _res.v0);
}
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec(v___y_1237_);
lean_dec_ref(v___y_1236_);
lean_dec(v___y_1235_);
lean_dec_ref(v___y_1234_);
lean_dec(v___y_1233_);
lean_dec_ref(v___y_1232_);
lean_dec(v___y_1231_);
lean_dec(v___y_1230_);
lean_dec_ref(v_t_1228_);
return v_res_1242_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs(lean_object* v_css_1243_, uint8_t v_isLower_1244_, lean_object* v_a_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_){
_start:
{
lean_object* v_x_1256_; lean_object* v___y_1257_; uint8_t v___y_1258_; 
v_x_1256_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__2(v_isLower_1244_, v_css_1243_, v_x_1256_, v_a_1245_, v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_);
v___y_1257_ = _res.v0;
v___y_1258_ = _res.v1;
}
if (v___y_1258_ == 0)
{
lean_object* v___x_1259_; uint8_t v_tag_1260_; 
lean_dec(v___y_1257_);
v___x_1259_ = lean_box(0);
v_tag_1260_ = 0;
struct lean_results_1 _res = {v___x_1259_, v_tag_1260_};
return _res;
}
else
{
uint8_t v_tag_1261_; 
v_tag_1261_ = 1;
struct lean_results_1 _res = {v___y_1257_, v_tag_1261_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs___boxed(lean_object* v_css_1262_, lean_object* v_isLower_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_){
_start:
{
uint8_t v_isLower_boxed_1275_; lean_object* v_res_1276_; 
v_isLower_boxed_1275_ = lean_unbox(v_isLower_1263_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs(v_css_1262_, v_isLower_boxed_1275_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_, v_a_1270_, v_a_1271_, v_a_1272_, v_a_1273_);
v_res_1276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1276_, 0, _res.v0);
}
lean_dec(v_a_1273_);
lean_dec_ref(v_a_1272_);
lean_dec(v_a_1271_);
lean_dec_ref(v_a_1270_);
lean_dec(v_a_1269_);
lean_dec_ref(v_a_1268_);
lean_dec(v_a_1267_);
lean_dec_ref(v_a_1266_);
lean_dec(v_a_1265_);
lean_dec(v_a_1264_);
lean_dec_ref(v_css_1262_);
return v_res_1276_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___closed__2(void){
_start:
{
lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___x_1279_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___closed__1));
v___x_1280_ = lean_unsigned_to_nat(2u);
v___x_1281_ = lean_unsigned_to_nat(55u);
v___x_1282_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___closed__0));
v___x_1283_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_1284_ = l_mkPanicMessageWithDecl(v___x_1283_, v___x_1282_, v___x_1281_, v___x_1280_, v___x_1279_);
return v___x_1284_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkLowers(lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_, lean_object* v_a_1294_){
_start:
{
lean_object* v___y_1296_; uint8_t v___y_1297_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1285_, v_a_1293_);
v___y_1296_ = _res.v0;
v___y_1297_ = _res.v1;
}
if (v___y_1297_ == 0)
{
lean_object* v_lowers_1298_; lean_object* v_vars_1299_; lean_object* v_size_1300_; lean_object* v_size_1301_; uint8_t v___x_1302_; 
v_lowers_1298_ = lean_ctor_get(v___y_1296_, 6);
lean_inc_ref(v_lowers_1298_);
v_vars_1299_ = lean_ctor_get(v___y_1296_, 0);
lean_inc_ref(v_vars_1299_);
lean_dec(v___y_1296_);
v_size_1300_ = lean_ctor_get(v_lowers_1298_, 2);
v_size_1301_ = lean_ctor_get(v_vars_1299_, 2);
lean_inc(v_size_1301_);
lean_dec_ref(v_vars_1299_);
v___x_1302_ = lean_nat_dec_eq(v_size_1300_, v_size_1301_);
lean_dec(v_size_1301_);
if (v___x_1302_ == 0)
{
lean_object* v___x_1303_; 
lean_dec_ref(v_lowers_1298_);
v___x_1303_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___closed__2);
return l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_1303_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_);
}
else
{
lean_object* v___y_1306_; uint8_t v___y_1307_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs(v_lowers_1298_, v___x_1302_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_, v_a_1294_);
v___y_1306_ = _res.v0;
v___y_1307_ = _res.v1;
}
lean_dec_ref(v_lowers_1298_);
struct lean_results_1 _res = {v___y_1306_, v___y_1307_};
return _res;
}
}
else
{
uint8_t v_tag_1308_; 
v_tag_1308_ = 1;
struct lean_results_1 _res = {v___y_1296_, v_tag_1308_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkLowers___boxed(lean_object* v_a_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_){
_start:
{
lean_object* v_res_1320_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkLowers(v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_);
v_res_1320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1320_, 0, _res.v0);
}
lean_dec(v_a_1318_);
lean_dec_ref(v_a_1317_);
lean_dec(v_a_1316_);
lean_dec_ref(v_a_1315_);
lean_dec(v_a_1314_);
lean_dec_ref(v_a_1313_);
lean_dec(v_a_1312_);
lean_dec_ref(v_a_1311_);
lean_dec(v_a_1310_);
lean_dec(v_a_1309_);
return v_res_1320_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___closed__2(void){
_start:
{
lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; 
v___x_1323_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___closed__1));
v___x_1324_ = lean_unsigned_to_nat(2u);
v___x_1325_ = lean_unsigned_to_nat(60u);
v___x_1326_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___closed__0));
v___x_1327_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_1328_ = l_mkPanicMessageWithDecl(v___x_1327_, v___x_1326_, v___x_1325_, v___x_1324_, v___x_1323_);
return v___x_1328_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkUppers(lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_){
_start:
{
lean_object* v___y_1340_; uint8_t v___y_1341_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1329_, v_a_1337_);
v___y_1340_ = _res.v0;
v___y_1341_ = _res.v1;
}
if (v___y_1341_ == 0)
{
lean_object* v_uppers_1342_; lean_object* v_vars_1343_; lean_object* v_size_1344_; lean_object* v_size_1345_; uint8_t v___x_1346_; 
v_uppers_1342_ = lean_ctor_get(v___y_1340_, 7);
lean_inc_ref(v_uppers_1342_);
v_vars_1343_ = lean_ctor_get(v___y_1340_, 0);
lean_inc_ref(v_vars_1343_);
lean_dec(v___y_1340_);
v_size_1344_ = lean_ctor_get(v_uppers_1342_, 2);
v_size_1345_ = lean_ctor_get(v_vars_1343_, 2);
lean_inc(v_size_1345_);
lean_dec_ref(v_vars_1343_);
v___x_1346_ = lean_nat_dec_eq(v_size_1344_, v_size_1345_);
lean_dec(v_size_1345_);
if (v___x_1346_ == 0)
{
lean_object* v___x_1347_; 
lean_dec_ref(v_uppers_1342_);
v___x_1347_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___closed__2);
return l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_1347_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_);
}
else
{
uint8_t v___x_1350_; lean_object* v___y_1351_; uint8_t v___y_1352_; 
v___x_1350_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs(v_uppers_1342_, v___x_1350_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_);
v___y_1351_ = _res.v0;
v___y_1352_ = _res.v1;
}
lean_dec_ref(v_uppers_1342_);
struct lean_results_1 _res = {v___y_1351_, v___y_1352_};
return _res;
}
}
else
{
uint8_t v_tag_1353_; 
v_tag_1353_ = 1;
struct lean_results_1 _res = {v___y_1340_, v_tag_1353_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkUppers___boxed(lean_object* v_a_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_, lean_object* v_a_1364_){
_start:
{
lean_object* v_res_1365_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkUppers(v_a_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_, v_a_1359_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_);
v_res_1365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1365_, 0, _res.v0);
}
lean_dec(v_a_1363_);
lean_dec_ref(v_a_1362_);
lean_dec(v_a_1361_);
lean_dec_ref(v_a_1360_);
lean_dec(v_a_1359_);
lean_dec_ref(v_a_1358_);
lean_dec(v_a_1357_);
lean_dec_ref(v_a_1356_);
lean_dec(v_a_1355_);
lean_dec(v_a_1354_);
return v_res_1365_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(lean_object* v_msg_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_){
_start:
{
lean_object* v___x_1378_; lean_object* v___x_3540__overap_1379_; lean_object* v___x_1380_; 
v___x_1378_ = lean_obj_once(&l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0___closed__0, &l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0___closed__0_once, _init_l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0___closed__0);
v___x_3540__overap_1379_ = lean_panic_fn_borrowed(v___x_1378_, v_msg_1366_);
lean_inc(v___y_1376_);
lean_inc_ref(v___y_1375_);
lean_inc(v___y_1374_);
lean_inc_ref(v___y_1373_);
lean_inc(v___y_1372_);
lean_inc_ref(v___y_1371_);
lean_inc(v___y_1370_);
lean_inc_ref(v___y_1369_);
lean_inc(v___y_1368_);
lean_inc(v___y_1367_);
v___x_1380_ = lean_apply_11(v___x_3540__overap_1379_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_, v___y_1376_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1380_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1380_);
lean_dec_ref(v___x_1380_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0___boxed(lean_object* v_msg_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_){
_start:
{
lean_object* v_res_1393_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v_msg_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_, v___y_1391_);
v_res_1393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1393_, 0, _res.v0);
}
lean_dec(v___y_1391_);
lean_dec_ref(v___y_1390_);
lean_dec(v___y_1389_);
lean_dec_ref(v___y_1388_);
lean_dec(v___y_1387_);
lean_dec_ref(v___y_1386_);
lean_dec(v___y_1385_);
lean_dec_ref(v___y_1384_);
lean_dec(v___y_1383_);
lean_dec(v___y_1382_);
return v_res_1393_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__0(void){
_start:
{
lean_object* v___x_1394_; lean_object* v___x_1395_; 
v___x_1394_ = lean_unsigned_to_nat(1u);
v___x_1395_ = lean_nat_to_int(v___x_1394_);
return v___x_1395_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__3(void){
_start:
{
lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; 
v___x_1398_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__2));
v___x_1399_ = lean_unsigned_to_nat(6u);
v___x_1400_ = lean_unsigned_to_nat(70u);
v___x_1401_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__1));
v___x_1402_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_1403_ = l_mkPanicMessageWithDecl(v___x_1402_, v___x_1401_, v___x_1400_, v___x_1399_, v___x_1398_);
return v___x_1403_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4(lean_object* v_as_1404_, size_t v_sz_1405_, size_t v_i_1406_, lean_object* v_b_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_){
_start:
{
uint8_t v___x_1419_; 
v___x_1419_ = lean_usize_dec_lt(v_i_1406_, v_sz_1405_);
if (v___x_1419_ == 0)
{
uint8_t v_tag_1420_; 
v_tag_1420_ = 0;
struct lean_results_1 _res = {v_b_1407_, v_tag_1420_};
return _res;
}
else
{
lean_object* v_snd_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1461_; 
v_snd_1421_ = lean_ctor_get(v_b_1407_, 1);
v_isSharedCheck_1461_ = !lean_is_exclusive(v_b_1407_);
if (v_isSharedCheck_1461_ == 0)
{
lean_object* v_unused_1462_; 
v_unused_1462_ = lean_ctor_get(v_b_1407_, 0);
lean_dec(v_unused_1462_);
v___x_1423_ = v_b_1407_;
v_isShared_1424_ = v_isSharedCheck_1461_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_snd_1421_);
lean_dec(v_b_1407_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1461_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v___x_1425_; lean_object* v_a_1427_; lean_object* v_a_1438_; 
v___x_1425_ = lean_box(0);
v_a_1438_ = lean_array_uget(v_as_1404_, v_i_1406_);
if (lean_obj_tag(v_a_1438_) == 1)
{
lean_object* v_val_1439_; lean_object* v___x_1441_; uint8_t v_isShared_1442_; uint8_t v_isSharedCheck_1460_; 
v_val_1439_ = lean_ctor_get(v_a_1438_, 0);
v_isSharedCheck_1460_ = !lean_is_exclusive(v_a_1438_);
if (v_isSharedCheck_1460_ == 0)
{
v___x_1441_ = v_a_1438_;
v_isShared_1442_ = v_isSharedCheck_1460_;
goto v_resetjp_1440_;
}
else
{
lean_inc(v_val_1439_);
lean_dec(v_a_1438_);
v___x_1441_ = lean_box(0);
v_isShared_1442_ = v_isSharedCheck_1460_;
goto v_resetjp_1440_;
}
v_resetjp_1440_:
{
lean_object* v_d_1443_; lean_object* v_p_1444_; lean_object* v___y_1445_; uint8_t v___y_1446_; 
v_d_1443_ = lean_ctor_get(v_val_1439_, 0);
lean_inc(v_d_1443_);
v_p_1444_ = lean_ctor_get(v_val_1439_, 1);
lean_inc_ref(v_p_1444_);
lean_dec(v_val_1439_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkCnstrOf(v_p_1444_, v_snd_1421_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_);
v___y_1445_ = _res.v0;
v___y_1446_ = _res.v1;
}
lean_dec_ref(v_p_1444_);
if (v___y_1446_ == 0)
{
lean_object* v___x_1447_; uint8_t v___x_1448_; 
lean_dec(v___y_1445_);
v___x_1447_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__0);
v___x_1448_ = lean_int_dec_lt(v___x_1447_, v_d_1443_);
lean_dec(v_d_1443_);
if (v___x_1448_ == 0)
{
lean_object* v___x_1449_; lean_object* v___y_1450_; uint8_t v___y_1451_; 
v___x_1449_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_1449_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, v___y_1416_, v___y_1417_);
v___y_1450_ = _res.v0;
v___y_1451_ = _res.v1;
}
if (v___y_1451_ == 0)
{
if (lean_obj_tag(v___y_1450_) == 0)
{
lean_object* v___x_1453_; 
lean_del_object(v___x_1423_);
if (v_isShared_1442_ == 0)
{
lean_ctor_set(v___x_1441_, 0, v___y_1450_);
v___x_1453_ = v___x_1441_;
goto v_reusejp_1452_;
}
else
{
lean_object* v_reuseFailAlloc_1456_; 
v_reuseFailAlloc_1456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1456_, 0, v___y_1450_);
v___x_1453_ = v_reuseFailAlloc_1456_;
goto v_reusejp_1452_;
}
v_reusejp_1452_:
{
lean_object* v___x_1454_; uint8_t v_tag_1455_; 
v___x_1454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1454_, 0, v___x_1453_);
lean_ctor_set(v___x_1454_, 1, v_snd_1421_);
v_tag_1455_ = 0;
struct lean_results_1 _res = {v___x_1454_, v_tag_1455_};
return _res;
}
}
else
{
lean_object* v_a_1457_; 
lean_del_object(v___x_1441_);
lean_dec(v_snd_1421_);
v_a_1457_ = lean_ctor_get(v___y_1450_, 0);
lean_inc(v_a_1457_);
lean_dec_ref_known(v___y_1450_, 1);
v_a_1427_ = v_a_1457_;
goto v___jp_1426_;
}
}
else
{
uint8_t v_tag_1458_; 
lean_del_object(v___x_1441_);
lean_del_object(v___x_1423_);
lean_dec(v_snd_1421_);
v_tag_1458_ = 1;
struct lean_results_1 _res = {v___y_1450_, v_tag_1458_};
return _res;
}
}
else
{
lean_del_object(v___x_1441_);
goto v___jp_1435_;
}
}
else
{
uint8_t v_tag_1459_; 
lean_dec(v_d_1443_);
lean_del_object(v___x_1441_);
lean_del_object(v___x_1423_);
lean_dec(v_snd_1421_);
v_tag_1459_ = 1;
struct lean_results_1 _res = {v___y_1445_, v_tag_1459_};
return _res;
}
}
}
else
{
lean_dec(v_a_1438_);
goto v___jp_1435_;
}
v___jp_1426_:
{
lean_object* v___x_1429_; 
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 1, v_a_1427_);
lean_ctor_set(v___x_1423_, 0, v___x_1425_);
v___x_1429_ = v___x_1423_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v___x_1425_);
lean_ctor_set(v_reuseFailAlloc_1434_, 1, v_a_1427_);
v___x_1429_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
size_t v___x_1430_; size_t v___x_1431_; 
v___x_1430_ = ((size_t)1ULL);
v___x_1431_ = lean_usize_add(v_i_1406_, v___x_1430_);
v_i_1406_ = v___x_1431_;
v_b_1407_ = v___x_1429_;
goto _start;
}
}
v___jp_1435_:
{
lean_object* v___x_1436_; lean_object* v___x_1437_; 
v___x_1436_ = lean_unsigned_to_nat(1u);
v___x_1437_ = lean_nat_add(v_snd_1421_, v___x_1436_);
lean_dec(v_snd_1421_);
v_a_1427_ = v___x_1437_;
goto v___jp_1426_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___boxed(lean_object* v_as_1463_, lean_object* v_sz_1464_, lean_object* v_i_1465_, lean_object* v_b_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_){
_start:
{
size_t v_sz_boxed_1478_; size_t v_i_boxed_1479_; lean_object* v_res_1480_; 
v_sz_boxed_1478_ = lean_unbox_usize(v_sz_1464_);
lean_dec(v_sz_1464_);
v_i_boxed_1479_ = lean_unbox_usize(v_i_1465_);
lean_dec(v_i_1465_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4(v_as_1463_, v_sz_boxed_1478_, v_i_boxed_1479_, v_b_1466_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_);
v_res_1480_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1480_, 0, _res.v0);
}
lean_dec(v___y_1476_);
lean_dec_ref(v___y_1475_);
lean_dec(v___y_1474_);
lean_dec_ref(v___y_1473_);
lean_dec(v___y_1472_);
lean_dec_ref(v___y_1471_);
lean_dec(v___y_1470_);
lean_dec_ref(v___y_1469_);
lean_dec(v___y_1468_);
lean_dec(v___y_1467_);
lean_dec_ref(v_as_1463_);
return v_res_1480_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3(lean_object* v_as_1481_, size_t v_sz_1482_, size_t v_i_1483_, lean_object* v_b_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_, lean_object* v___y_1488_, lean_object* v___y_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_){
_start:
{
uint8_t v___x_1496_; 
v___x_1496_ = lean_usize_dec_lt(v_i_1483_, v_sz_1482_);
if (v___x_1496_ == 0)
{
uint8_t v_tag_1497_; 
v_tag_1497_ = 0;
struct lean_results_1 _res = {v_b_1484_, v_tag_1497_};
return _res;
}
else
{
lean_object* v_snd_1498_; lean_object* v___x_1500_; uint8_t v_isShared_1501_; uint8_t v_isSharedCheck_1538_; 
v_snd_1498_ = lean_ctor_get(v_b_1484_, 1);
v_isSharedCheck_1538_ = !lean_is_exclusive(v_b_1484_);
if (v_isSharedCheck_1538_ == 0)
{
lean_object* v_unused_1539_; 
v_unused_1539_ = lean_ctor_get(v_b_1484_, 0);
lean_dec(v_unused_1539_);
v___x_1500_ = v_b_1484_;
v_isShared_1501_ = v_isSharedCheck_1538_;
goto v_resetjp_1499_;
}
else
{
lean_inc(v_snd_1498_);
lean_dec(v_b_1484_);
v___x_1500_ = lean_box(0);
v_isShared_1501_ = v_isSharedCheck_1538_;
goto v_resetjp_1499_;
}
v_resetjp_1499_:
{
lean_object* v___x_1502_; lean_object* v_a_1504_; lean_object* v_a_1515_; 
v___x_1502_ = lean_box(0);
v_a_1515_ = lean_array_uget(v_as_1481_, v_i_1483_);
if (lean_obj_tag(v_a_1515_) == 1)
{
lean_object* v_val_1516_; lean_object* v___x_1518_; uint8_t v_isShared_1519_; uint8_t v_isSharedCheck_1537_; 
v_val_1516_ = lean_ctor_get(v_a_1515_, 0);
v_isSharedCheck_1537_ = !lean_is_exclusive(v_a_1515_);
if (v_isSharedCheck_1537_ == 0)
{
v___x_1518_ = v_a_1515_;
v_isShared_1519_ = v_isSharedCheck_1537_;
goto v_resetjp_1517_;
}
else
{
lean_inc(v_val_1516_);
lean_dec(v_a_1515_);
v___x_1518_ = lean_box(0);
v_isShared_1519_ = v_isSharedCheck_1537_;
goto v_resetjp_1517_;
}
v_resetjp_1517_:
{
lean_object* v_d_1520_; lean_object* v_p_1521_; lean_object* v___y_1522_; uint8_t v___y_1523_; 
v_d_1520_ = lean_ctor_get(v_val_1516_, 0);
lean_inc(v_d_1520_);
v_p_1521_ = lean_ctor_get(v_val_1516_, 1);
lean_inc_ref(v_p_1521_);
lean_dec(v_val_1516_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkCnstrOf(v_p_1521_, v_snd_1498_, v___y_1485_, v___y_1486_, v___y_1487_, v___y_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_);
v___y_1522_ = _res.v0;
v___y_1523_ = _res.v1;
}
lean_dec_ref(v_p_1521_);
if (v___y_1523_ == 0)
{
lean_object* v___x_1524_; uint8_t v___x_1525_; 
lean_dec(v___y_1522_);
v___x_1524_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__0);
v___x_1525_ = lean_int_dec_lt(v___x_1524_, v_d_1520_);
lean_dec(v_d_1520_);
if (v___x_1525_ == 0)
{
lean_object* v___x_1526_; lean_object* v___y_1527_; uint8_t v___y_1528_; 
v___x_1526_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_1526_, v___y_1485_, v___y_1486_, v___y_1487_, v___y_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_);
v___y_1527_ = _res.v0;
v___y_1528_ = _res.v1;
}
if (v___y_1528_ == 0)
{
if (lean_obj_tag(v___y_1527_) == 0)
{
lean_object* v___x_1530_; 
lean_del_object(v___x_1500_);
if (v_isShared_1519_ == 0)
{
lean_ctor_set(v___x_1518_, 0, v___y_1527_);
v___x_1530_ = v___x_1518_;
goto v_reusejp_1529_;
}
else
{
lean_object* v_reuseFailAlloc_1533_; 
v_reuseFailAlloc_1533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1533_, 0, v___y_1527_);
v___x_1530_ = v_reuseFailAlloc_1533_;
goto v_reusejp_1529_;
}
v_reusejp_1529_:
{
lean_object* v___x_1531_; uint8_t v_tag_1532_; 
v___x_1531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1531_, 0, v___x_1530_);
lean_ctor_set(v___x_1531_, 1, v_snd_1498_);
v_tag_1532_ = 0;
struct lean_results_1 _res = {v___x_1531_, v_tag_1532_};
return _res;
}
}
else
{
lean_object* v_a_1534_; 
lean_del_object(v___x_1518_);
lean_dec(v_snd_1498_);
v_a_1534_ = lean_ctor_get(v___y_1527_, 0);
lean_inc(v_a_1534_);
lean_dec_ref_known(v___y_1527_, 1);
v_a_1504_ = v_a_1534_;
goto v___jp_1503_;
}
}
else
{
uint8_t v_tag_1535_; 
lean_del_object(v___x_1518_);
lean_del_object(v___x_1500_);
lean_dec(v_snd_1498_);
v_tag_1535_ = 1;
struct lean_results_1 _res = {v___y_1527_, v_tag_1535_};
return _res;
}
}
else
{
lean_del_object(v___x_1518_);
goto v___jp_1512_;
}
}
else
{
uint8_t v_tag_1536_; 
lean_dec(v_d_1520_);
lean_del_object(v___x_1518_);
lean_del_object(v___x_1500_);
lean_dec(v_snd_1498_);
v_tag_1536_ = 1;
struct lean_results_1 _res = {v___y_1522_, v_tag_1536_};
return _res;
}
}
}
else
{
lean_dec(v_a_1515_);
goto v___jp_1512_;
}
v___jp_1503_:
{
lean_object* v___x_1506_; 
if (v_isShared_1501_ == 0)
{
lean_ctor_set(v___x_1500_, 1, v_a_1504_);
lean_ctor_set(v___x_1500_, 0, v___x_1502_);
v___x_1506_ = v___x_1500_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1511_; 
v_reuseFailAlloc_1511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1511_, 0, v___x_1502_);
lean_ctor_set(v_reuseFailAlloc_1511_, 1, v_a_1504_);
v___x_1506_ = v_reuseFailAlloc_1511_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
size_t v___x_1507_; size_t v___x_1508_; 
v___x_1507_ = ((size_t)1ULL);
v___x_1508_ = lean_usize_add(v_i_1483_, v___x_1507_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4(v_as_1481_, v_sz_1482_, v___x_1508_, v___x_1506_, v___y_1485_, v___y_1486_, v___y_1487_, v___y_1488_, v___y_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_);
}
}
v___jp_1512_:
{
lean_object* v___x_1513_; lean_object* v___x_1514_; 
v___x_1513_ = lean_unsigned_to_nat(1u);
v___x_1514_ = lean_nat_add(v_snd_1498_, v___x_1513_);
lean_dec(v_snd_1498_);
v_a_1504_ = v___x_1514_;
goto v___jp_1503_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3___boxed(lean_object* v_as_1540_, lean_object* v_sz_1541_, lean_object* v_i_1542_, lean_object* v_b_1543_, lean_object* v___y_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_){
_start:
{
size_t v_sz_boxed_1555_; size_t v_i_boxed_1556_; lean_object* v_res_1557_; 
v_sz_boxed_1555_ = lean_unbox_usize(v_sz_1541_);
lean_dec(v_sz_1541_);
v_i_boxed_1556_ = lean_unbox_usize(v_i_1542_);
lean_dec(v_i_1542_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3(v_as_1540_, v_sz_boxed_1555_, v_i_boxed_1556_, v_b_1543_, v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_, v___y_1552_, v___y_1553_);
v_res_1557_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1557_, 0, _res.v0);
}
lean_dec(v___y_1553_);
lean_dec_ref(v___y_1552_);
lean_dec(v___y_1551_);
lean_dec_ref(v___y_1550_);
lean_dec(v___y_1549_);
lean_dec_ref(v___y_1548_);
lean_dec(v___y_1547_);
lean_dec_ref(v___y_1546_);
lean_dec(v___y_1545_);
lean_dec(v___y_1544_);
lean_dec_ref(v_as_1540_);
return v_res_1557_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1(lean_object* v_init_1558_, lean_object* v_n_1559_, lean_object* v_b_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_){
_start:
{
if (lean_ptr_tag(v_n_1559_) == 0)
{
lean_object* v_cs_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; size_t v_sz_1575_; size_t v___x_1576_; lean_object* v___y_1577_; uint8_t v___y_1578_; 
v_cs_1572_ = lean_ctor_get(v_n_1559_, 0);
v___x_1573_ = lean_box(0);
v___x_1574_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1574_, 0, v___x_1573_);
lean_ctor_set(v___x_1574_, 1, v_b_1560_);
v_sz_1575_ = lean_array_size(v_cs_1572_);
v___x_1576_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__2(v_init_1558_, v_cs_1572_, v_sz_1575_, v___x_1576_, v___x_1574_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_, v___y_1569_, v___y_1570_);
v___y_1577_ = _res.v0;
v___y_1578_ = _res.v1;
}
if (v___y_1578_ == 0)
{
lean_object* v_fst_1579_; 
v_fst_1579_ = lean_ctor_get(v___y_1577_, 0);
if (!lean_is_scalar(v_fst_1579_))
{
lean_object* v_val_1583_; uint8_t v_tag_1584_; 
lean_inc_ref(v_fst_1579_);
lean_dec(v___y_1577_);
v_val_1583_ = lean_ctor_get(v_fst_1579_, 0);
lean_inc(v_val_1583_);
lean_dec_ref_known(v_fst_1579_, 1);
v_tag_1584_ = 0;
struct lean_results_1 _res = {v_val_1583_, v_tag_1584_};
return _res;
}
else
{
lean_object* v_snd_1580_; lean_object* v___x_1581_; uint8_t v_tag_1582_; 
v_snd_1580_ = lean_ctor_get(v___y_1577_, 1);
lean_inc(v_snd_1580_);
lean_dec(v___y_1577_);
v___x_1581_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1581_, 0, v_snd_1580_);
v_tag_1582_ = 0;
struct lean_results_1 _res = {v___x_1581_, v_tag_1582_};
return _res;
}
}
else
{
uint8_t v_tag_1585_; 
v_tag_1585_ = 1;
struct lean_results_1 _res = {v___y_1577_, v_tag_1585_};
return _res;
}
}
else
{
lean_object* v_vs_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; size_t v_sz_1589_; size_t v___x_1590_; lean_object* v___y_1591_; uint8_t v___y_1592_; 
v_vs_1586_ = lean_ctor_get(v_n_1559_, 0);
v___x_1587_ = lean_box(0);
v___x_1588_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1588_, 0, v___x_1587_);
lean_ctor_set(v___x_1588_, 1, v_b_1560_);
v_sz_1589_ = lean_array_size(v_vs_1586_);
v___x_1590_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3(v_vs_1586_, v_sz_1589_, v___x_1590_, v___x_1588_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_, v___y_1569_, v___y_1570_);
v___y_1591_ = _res.v0;
v___y_1592_ = _res.v1;
}
if (v___y_1592_ == 0)
{
lean_object* v_fst_1593_; 
v_fst_1593_ = lean_ctor_get(v___y_1591_, 0);
if (!lean_is_scalar(v_fst_1593_))
{
lean_object* v_val_1597_; uint8_t v_tag_1598_; 
lean_inc_ref(v_fst_1593_);
lean_dec(v___y_1591_);
v_val_1597_ = lean_ctor_get(v_fst_1593_, 0);
lean_inc(v_val_1597_);
lean_dec_ref_known(v_fst_1593_, 1);
v_tag_1598_ = 0;
struct lean_results_1 _res = {v_val_1597_, v_tag_1598_};
return _res;
}
else
{
lean_object* v_snd_1594_; lean_object* v___x_1595_; uint8_t v_tag_1596_; 
v_snd_1594_ = lean_ctor_get(v___y_1591_, 1);
lean_inc(v_snd_1594_);
lean_dec(v___y_1591_);
v___x_1595_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1595_, 0, v_snd_1594_);
v_tag_1596_ = 0;
struct lean_results_1 _res = {v___x_1595_, v_tag_1596_};
return _res;
}
}
else
{
uint8_t v_tag_1599_; 
v_tag_1599_ = 1;
struct lean_results_1 _res = {v___y_1591_, v_tag_1599_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__2(lean_object* v_init_1600_, lean_object* v_as_1601_, size_t v_sz_1602_, size_t v_i_1603_, lean_object* v_b_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_){
_start:
{
uint8_t v___x_1616_; 
v___x_1616_ = lean_usize_dec_lt(v_i_1603_, v_sz_1602_);
if (v___x_1616_ == 0)
{
uint8_t v_tag_1617_; 
v_tag_1617_ = 0;
struct lean_results_1 _res = {v_b_1604_, v_tag_1617_};
return _res;
}
else
{
lean_object* v_snd_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1640_; 
v_snd_1618_ = lean_ctor_get(v_b_1604_, 1);
v_isSharedCheck_1640_ = !lean_is_exclusive(v_b_1604_);
if (v_isSharedCheck_1640_ == 0)
{
lean_object* v_unused_1641_; 
v_unused_1641_ = lean_ctor_get(v_b_1604_, 0);
lean_dec(v_unused_1641_);
v___x_1620_ = v_b_1604_;
v_isShared_1621_ = v_isSharedCheck_1640_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_snd_1618_);
lean_dec(v_b_1604_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1640_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v___x_1622_; lean_object* v_a_1623_; lean_object* v___y_1624_; uint8_t v___y_1625_; 
v___x_1622_ = lean_box(0);
v_a_1623_ = lean_array_uget_borrowed(v_as_1601_, v_i_1603_);
lean_inc(v_snd_1618_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1(v_init_1600_, v_a_1623_, v_snd_1618_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_);
v___y_1624_ = _res.v0;
v___y_1625_ = _res.v1;
}
if (v___y_1625_ == 0)
{
if (lean_obj_tag(v___y_1624_) == 0)
{
lean_object* v___x_1626_; lean_object* v___x_1628_; 
v___x_1626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1626_, 0, v___y_1624_);
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 0, v___x_1626_);
v___x_1628_ = v___x_1620_;
goto v_reusejp_1627_;
}
else
{
lean_object* v_reuseFailAlloc_1630_; 
v_reuseFailAlloc_1630_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1630_, 0, v___x_1626_);
lean_ctor_set(v_reuseFailAlloc_1630_, 1, v_snd_1618_);
v___x_1628_ = v_reuseFailAlloc_1630_;
goto v_reusejp_1627_;
}
v_reusejp_1627_:
{
uint8_t v_tag_1629_; 
v_tag_1629_ = 0;
struct lean_results_1 _res = {v___x_1628_, v_tag_1629_};
return _res;
}
}
else
{
lean_object* v_a_1631_; lean_object* v___x_1633_; 
lean_dec(v_snd_1618_);
v_a_1631_ = lean_ctor_get(v___y_1624_, 0);
lean_inc(v_a_1631_);
lean_dec_ref_known(v___y_1624_, 1);
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 1, v_a_1631_);
lean_ctor_set(v___x_1620_, 0, v___x_1622_);
v___x_1633_ = v___x_1620_;
goto v_reusejp_1632_;
}
else
{
lean_object* v_reuseFailAlloc_1638_; 
v_reuseFailAlloc_1638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1638_, 0, v___x_1622_);
lean_ctor_set(v_reuseFailAlloc_1638_, 1, v_a_1631_);
v___x_1633_ = v_reuseFailAlloc_1638_;
goto v_reusejp_1632_;
}
v_reusejp_1632_:
{
size_t v___x_1634_; size_t v___x_1635_; 
v___x_1634_ = ((size_t)1ULL);
v___x_1635_ = lean_usize_add(v_i_1603_, v___x_1634_);
v_i_1603_ = v___x_1635_;
v_b_1604_ = v___x_1633_;
goto _start;
}
}
}
else
{
uint8_t v_tag_1639_; 
lean_del_object(v___x_1620_);
lean_dec(v_snd_1618_);
v_tag_1639_ = 1;
struct lean_results_1 _res = {v___y_1624_, v_tag_1639_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__2___boxed(lean_object* v_init_1642_, lean_object* v_as_1643_, lean_object* v_sz_1644_, lean_object* v_i_1645_, lean_object* v_b_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_, lean_object* v___y_1654_, lean_object* v___y_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_){
_start:
{
size_t v_sz_boxed_1658_; size_t v_i_boxed_1659_; lean_object* v_res_1660_; 
v_sz_boxed_1658_ = lean_unbox_usize(v_sz_1644_);
lean_dec(v_sz_1644_);
v_i_boxed_1659_ = lean_unbox_usize(v_i_1645_);
lean_dec(v_i_1645_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__2(v_init_1642_, v_as_1643_, v_sz_boxed_1658_, v_i_boxed_1659_, v_b_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_, v___y_1653_, v___y_1654_, v___y_1655_, v___y_1656_);
v_res_1660_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1660_, 0, _res.v0);
}
lean_dec(v___y_1656_);
lean_dec_ref(v___y_1655_);
lean_dec(v___y_1654_);
lean_dec_ref(v___y_1653_);
lean_dec(v___y_1652_);
lean_dec_ref(v___y_1651_);
lean_dec(v___y_1650_);
lean_dec_ref(v___y_1649_);
lean_dec(v___y_1648_);
lean_dec(v___y_1647_);
lean_dec_ref(v_as_1643_);
lean_dec(v_init_1642_);
return v_res_1660_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1___boxed(lean_object* v_init_1661_, lean_object* v_n_1662_, lean_object* v_b_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_){
_start:
{
lean_object* v_res_1675_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1(v_init_1661_, v_n_1662_, v_b_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_);
v_res_1675_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1675_, 0, _res.v0);
}
lean_dec(v___y_1673_);
lean_dec_ref(v___y_1672_);
lean_dec(v___y_1671_);
lean_dec_ref(v___y_1670_);
lean_dec(v___y_1669_);
lean_dec_ref(v___y_1668_);
lean_dec(v___y_1667_);
lean_dec_ref(v___y_1666_);
lean_dec(v___y_1665_);
lean_dec(v___y_1664_);
lean_dec_ref(v_n_1662_);
lean_dec(v_init_1661_);
return v_res_1675_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__2_spec__5(lean_object* v_as_1676_, size_t v_sz_1677_, size_t v_i_1678_, lean_object* v_b_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_){
_start:
{
uint8_t v___x_1691_; 
v___x_1691_ = lean_usize_dec_lt(v_i_1678_, v_sz_1677_);
if (v___x_1691_ == 0)
{
uint8_t v_tag_1692_; 
v_tag_1692_ = 0;
struct lean_results_1 _res = {v_b_1679_, v_tag_1692_};
return _res;
}
else
{
lean_object* v_snd_1693_; lean_object* v___x_1695_; uint8_t v_isShared_1696_; uint8_t v_isSharedCheck_1734_; 
v_snd_1693_ = lean_ctor_get(v_b_1679_, 1);
v_isSharedCheck_1734_ = !lean_is_exclusive(v_b_1679_);
if (v_isSharedCheck_1734_ == 0)
{
lean_object* v_unused_1735_; 
v_unused_1735_ = lean_ctor_get(v_b_1679_, 0);
lean_dec(v_unused_1735_);
v___x_1695_ = v_b_1679_;
v_isShared_1696_ = v_isSharedCheck_1734_;
goto v_resetjp_1694_;
}
else
{
lean_inc(v_snd_1693_);
lean_dec(v_b_1679_);
v___x_1695_ = lean_box(0);
v_isShared_1696_ = v_isSharedCheck_1734_;
goto v_resetjp_1694_;
}
v_resetjp_1694_:
{
lean_object* v___x_1697_; lean_object* v_a_1699_; lean_object* v_a_1710_; 
v___x_1697_ = lean_box(0);
v_a_1710_ = lean_array_uget(v_as_1676_, v_i_1678_);
if (lean_obj_tag(v_a_1710_) == 1)
{
lean_object* v_val_1711_; lean_object* v___x_1713_; uint8_t v_isShared_1714_; uint8_t v_isSharedCheck_1733_; 
v_val_1711_ = lean_ctor_get(v_a_1710_, 0);
v_isSharedCheck_1733_ = !lean_is_exclusive(v_a_1710_);
if (v_isSharedCheck_1733_ == 0)
{
v___x_1713_ = v_a_1710_;
v_isShared_1714_ = v_isSharedCheck_1733_;
goto v_resetjp_1712_;
}
else
{
lean_inc(v_val_1711_);
lean_dec(v_a_1710_);
v___x_1713_ = lean_box(0);
v_isShared_1714_ = v_isSharedCheck_1733_;
goto v_resetjp_1712_;
}
v_resetjp_1712_:
{
lean_object* v_d_1715_; lean_object* v_p_1716_; lean_object* v___y_1717_; uint8_t v___y_1718_; 
v_d_1715_ = lean_ctor_get(v_val_1711_, 0);
lean_inc(v_d_1715_);
v_p_1716_ = lean_ctor_get(v_val_1711_, 1);
lean_inc_ref(v_p_1716_);
lean_dec(v_val_1711_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkCnstrOf(v_p_1716_, v_snd_1693_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, v___y_1689_);
v___y_1717_ = _res.v0;
v___y_1718_ = _res.v1;
}
lean_dec_ref(v_p_1716_);
if (v___y_1718_ == 0)
{
lean_object* v___x_1719_; uint8_t v___x_1720_; 
lean_dec(v___y_1717_);
v___x_1719_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__0);
v___x_1720_ = lean_int_dec_lt(v___x_1719_, v_d_1715_);
lean_dec(v_d_1715_);
if (v___x_1720_ == 0)
{
lean_object* v___x_1721_; lean_object* v___y_1722_; uint8_t v___y_1723_; 
v___x_1721_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_1721_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, v___y_1689_);
v___y_1722_ = _res.v0;
v___y_1723_ = _res.v1;
}
if (v___y_1723_ == 0)
{
if (lean_obj_tag(v___y_1722_) == 0)
{
lean_object* v_a_1724_; lean_object* v___x_1726_; 
lean_del_object(v___x_1695_);
v_a_1724_ = lean_ctor_get(v___y_1722_, 0);
lean_inc(v_a_1724_);
lean_dec_ref_known(v___y_1722_, 1);
if (v_isShared_1714_ == 0)
{
lean_ctor_set(v___x_1713_, 0, v_a_1724_);
v___x_1726_ = v___x_1713_;
goto v_reusejp_1725_;
}
else
{
lean_object* v_reuseFailAlloc_1729_; 
v_reuseFailAlloc_1729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1729_, 0, v_a_1724_);
v___x_1726_ = v_reuseFailAlloc_1729_;
goto v_reusejp_1725_;
}
v_reusejp_1725_:
{
lean_object* v___x_1727_; uint8_t v_tag_1728_; 
v___x_1727_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1727_, 0, v___x_1726_);
lean_ctor_set(v___x_1727_, 1, v_snd_1693_);
v_tag_1728_ = 0;
struct lean_results_1 _res = {v___x_1727_, v_tag_1728_};
return _res;
}
}
else
{
lean_object* v_a_1730_; 
lean_del_object(v___x_1713_);
lean_dec(v_snd_1693_);
v_a_1730_ = lean_ctor_get(v___y_1722_, 0);
lean_inc(v_a_1730_);
lean_dec_ref_known(v___y_1722_, 1);
v_a_1699_ = v_a_1730_;
goto v___jp_1698_;
}
}
else
{
uint8_t v_tag_1731_; 
lean_del_object(v___x_1713_);
lean_del_object(v___x_1695_);
lean_dec(v_snd_1693_);
v_tag_1731_ = 1;
struct lean_results_1 _res = {v___y_1722_, v_tag_1731_};
return _res;
}
}
else
{
lean_del_object(v___x_1713_);
goto v___jp_1707_;
}
}
else
{
uint8_t v_tag_1732_; 
lean_dec(v_d_1715_);
lean_del_object(v___x_1713_);
lean_del_object(v___x_1695_);
lean_dec(v_snd_1693_);
v_tag_1732_ = 1;
struct lean_results_1 _res = {v___y_1717_, v_tag_1732_};
return _res;
}
}
}
else
{
lean_dec(v_a_1710_);
goto v___jp_1707_;
}
v___jp_1698_:
{
lean_object* v___x_1701_; 
if (v_isShared_1696_ == 0)
{
lean_ctor_set(v___x_1695_, 1, v_a_1699_);
lean_ctor_set(v___x_1695_, 0, v___x_1697_);
v___x_1701_ = v___x_1695_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1706_; 
v_reuseFailAlloc_1706_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1706_, 0, v___x_1697_);
lean_ctor_set(v_reuseFailAlloc_1706_, 1, v_a_1699_);
v___x_1701_ = v_reuseFailAlloc_1706_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
size_t v___x_1702_; size_t v___x_1703_; 
v___x_1702_ = ((size_t)1ULL);
v___x_1703_ = lean_usize_add(v_i_1678_, v___x_1702_);
v_i_1678_ = v___x_1703_;
v_b_1679_ = v___x_1701_;
goto _start;
}
}
v___jp_1707_:
{
lean_object* v___x_1708_; lean_object* v___x_1709_; 
v___x_1708_ = lean_unsigned_to_nat(1u);
v___x_1709_ = lean_nat_add(v_snd_1693_, v___x_1708_);
lean_dec(v_snd_1693_);
v_a_1699_ = v___x_1709_;
goto v___jp_1698_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__2_spec__5___boxed(lean_object* v_as_1736_, lean_object* v_sz_1737_, lean_object* v_i_1738_, lean_object* v_b_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_){
_start:
{
size_t v_sz_boxed_1751_; size_t v_i_boxed_1752_; lean_object* v_res_1753_; 
v_sz_boxed_1751_ = lean_unbox_usize(v_sz_1737_);
lean_dec(v_sz_1737_);
v_i_boxed_1752_ = lean_unbox_usize(v_i_1738_);
lean_dec(v_i_1738_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__2_spec__5(v_as_1736_, v_sz_boxed_1751_, v_i_boxed_1752_, v_b_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
v_res_1753_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1753_, 0, _res.v0);
}
lean_dec(v___y_1749_);
lean_dec_ref(v___y_1748_);
lean_dec(v___y_1747_);
lean_dec_ref(v___y_1746_);
lean_dec(v___y_1745_);
lean_dec_ref(v___y_1744_);
lean_dec(v___y_1743_);
lean_dec_ref(v___y_1742_);
lean_dec(v___y_1741_);
lean_dec(v___y_1740_);
lean_dec_ref(v_as_1736_);
return v_res_1753_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__2(lean_object* v_as_1754_, size_t v_sz_1755_, size_t v_i_1756_, lean_object* v_b_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_, lean_object* v___y_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_){
_start:
{
uint8_t v___x_1769_; 
v___x_1769_ = lean_usize_dec_lt(v_i_1756_, v_sz_1755_);
if (v___x_1769_ == 0)
{
uint8_t v_tag_1770_; 
v_tag_1770_ = 0;
struct lean_results_1 _res = {v_b_1757_, v_tag_1770_};
return _res;
}
else
{
lean_object* v_snd_1771_; lean_object* v___x_1773_; uint8_t v_isShared_1774_; uint8_t v_isSharedCheck_1812_; 
v_snd_1771_ = lean_ctor_get(v_b_1757_, 1);
v_isSharedCheck_1812_ = !lean_is_exclusive(v_b_1757_);
if (v_isSharedCheck_1812_ == 0)
{
lean_object* v_unused_1813_; 
v_unused_1813_ = lean_ctor_get(v_b_1757_, 0);
lean_dec(v_unused_1813_);
v___x_1773_ = v_b_1757_;
v_isShared_1774_ = v_isSharedCheck_1812_;
goto v_resetjp_1772_;
}
else
{
lean_inc(v_snd_1771_);
lean_dec(v_b_1757_);
v___x_1773_ = lean_box(0);
v_isShared_1774_ = v_isSharedCheck_1812_;
goto v_resetjp_1772_;
}
v_resetjp_1772_:
{
lean_object* v___x_1775_; lean_object* v_a_1777_; lean_object* v_a_1788_; 
v___x_1775_ = lean_box(0);
v_a_1788_ = lean_array_uget(v_as_1754_, v_i_1756_);
if (lean_obj_tag(v_a_1788_) == 1)
{
lean_object* v_val_1789_; lean_object* v___x_1791_; uint8_t v_isShared_1792_; uint8_t v_isSharedCheck_1811_; 
v_val_1789_ = lean_ctor_get(v_a_1788_, 0);
v_isSharedCheck_1811_ = !lean_is_exclusive(v_a_1788_);
if (v_isSharedCheck_1811_ == 0)
{
v___x_1791_ = v_a_1788_;
v_isShared_1792_ = v_isSharedCheck_1811_;
goto v_resetjp_1790_;
}
else
{
lean_inc(v_val_1789_);
lean_dec(v_a_1788_);
v___x_1791_ = lean_box(0);
v_isShared_1792_ = v_isSharedCheck_1811_;
goto v_resetjp_1790_;
}
v_resetjp_1790_:
{
lean_object* v_d_1793_; lean_object* v_p_1794_; lean_object* v___y_1795_; uint8_t v___y_1796_; 
v_d_1793_ = lean_ctor_get(v_val_1789_, 0);
lean_inc(v_d_1793_);
v_p_1794_ = lean_ctor_get(v_val_1789_, 1);
lean_inc_ref(v_p_1794_);
lean_dec(v_val_1789_);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkCnstrOf(v_p_1794_, v_snd_1771_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_);
v___y_1795_ = _res.v0;
v___y_1796_ = _res.v1;
}
lean_dec_ref(v_p_1794_);
if (v___y_1796_ == 0)
{
lean_object* v___x_1797_; uint8_t v___x_1798_; 
lean_dec(v___y_1795_);
v___x_1797_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__0);
v___x_1798_ = lean_int_dec_lt(v___x_1797_, v_d_1793_);
lean_dec(v_d_1793_);
if (v___x_1798_ == 0)
{
lean_object* v___x_1799_; lean_object* v___y_1800_; uint8_t v___y_1801_; 
v___x_1799_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__3);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_1799_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_);
v___y_1800_ = _res.v0;
v___y_1801_ = _res.v1;
}
if (v___y_1801_ == 0)
{
if (lean_obj_tag(v___y_1800_) == 0)
{
lean_object* v_a_1802_; lean_object* v___x_1804_; 
lean_del_object(v___x_1773_);
v_a_1802_ = lean_ctor_get(v___y_1800_, 0);
lean_inc(v_a_1802_);
lean_dec_ref_known(v___y_1800_, 1);
if (v_isShared_1792_ == 0)
{
lean_ctor_set(v___x_1791_, 0, v_a_1802_);
v___x_1804_ = v___x_1791_;
goto v_reusejp_1803_;
}
else
{
lean_object* v_reuseFailAlloc_1807_; 
v_reuseFailAlloc_1807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1807_, 0, v_a_1802_);
v___x_1804_ = v_reuseFailAlloc_1807_;
goto v_reusejp_1803_;
}
v_reusejp_1803_:
{
lean_object* v___x_1805_; uint8_t v_tag_1806_; 
v___x_1805_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1805_, 0, v___x_1804_);
lean_ctor_set(v___x_1805_, 1, v_snd_1771_);
v_tag_1806_ = 0;
struct lean_results_1 _res = {v___x_1805_, v_tag_1806_};
return _res;
}
}
else
{
lean_object* v_a_1808_; 
lean_del_object(v___x_1791_);
lean_dec(v_snd_1771_);
v_a_1808_ = lean_ctor_get(v___y_1800_, 0);
lean_inc(v_a_1808_);
lean_dec_ref_known(v___y_1800_, 1);
v_a_1777_ = v_a_1808_;
goto v___jp_1776_;
}
}
else
{
uint8_t v_tag_1809_; 
lean_del_object(v___x_1791_);
lean_del_object(v___x_1773_);
lean_dec(v_snd_1771_);
v_tag_1809_ = 1;
struct lean_results_1 _res = {v___y_1800_, v_tag_1809_};
return _res;
}
}
else
{
lean_del_object(v___x_1791_);
goto v___jp_1785_;
}
}
else
{
uint8_t v_tag_1810_; 
lean_dec(v_d_1793_);
lean_del_object(v___x_1791_);
lean_del_object(v___x_1773_);
lean_dec(v_snd_1771_);
v_tag_1810_ = 1;
struct lean_results_1 _res = {v___y_1795_, v_tag_1810_};
return _res;
}
}
}
else
{
lean_dec(v_a_1788_);
goto v___jp_1785_;
}
v___jp_1776_:
{
lean_object* v___x_1779_; 
if (v_isShared_1774_ == 0)
{
lean_ctor_set(v___x_1773_, 1, v_a_1777_);
lean_ctor_set(v___x_1773_, 0, v___x_1775_);
v___x_1779_ = v___x_1773_;
goto v_reusejp_1778_;
}
else
{
lean_object* v_reuseFailAlloc_1784_; 
v_reuseFailAlloc_1784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1784_, 0, v___x_1775_);
lean_ctor_set(v_reuseFailAlloc_1784_, 1, v_a_1777_);
v___x_1779_ = v_reuseFailAlloc_1784_;
goto v_reusejp_1778_;
}
v_reusejp_1778_:
{
size_t v___x_1780_; size_t v___x_1781_; 
v___x_1780_ = ((size_t)1ULL);
v___x_1781_ = lean_usize_add(v_i_1756_, v___x_1780_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__2_spec__5(v_as_1754_, v_sz_1755_, v___x_1781_, v___x_1779_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_);
}
}
v___jp_1785_:
{
lean_object* v___x_1786_; lean_object* v___x_1787_; 
v___x_1786_ = lean_unsigned_to_nat(1u);
v___x_1787_ = lean_nat_add(v_snd_1771_, v___x_1786_);
lean_dec(v_snd_1771_);
v_a_1777_ = v___x_1787_;
goto v___jp_1776_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__2___boxed(lean_object* v_as_1814_, lean_object* v_sz_1815_, lean_object* v_i_1816_, lean_object* v_b_1817_, lean_object* v___y_1818_, lean_object* v___y_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_, lean_object* v___y_1827_, lean_object* v___y_1828_){
_start:
{
size_t v_sz_boxed_1829_; size_t v_i_boxed_1830_; lean_object* v_res_1831_; 
v_sz_boxed_1829_ = lean_unbox_usize(v_sz_1815_);
lean_dec(v_sz_1815_);
v_i_boxed_1830_ = lean_unbox_usize(v_i_1816_);
lean_dec(v_i_1816_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__2(v_as_1814_, v_sz_boxed_1829_, v_i_boxed_1830_, v_b_1817_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_, v___y_1822_, v___y_1823_, v___y_1824_, v___y_1825_, v___y_1826_, v___y_1827_);
v_res_1831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1831_, 0, _res.v0);
}
lean_dec(v___y_1827_);
lean_dec_ref(v___y_1826_);
lean_dec(v___y_1825_);
lean_dec_ref(v___y_1824_);
lean_dec(v___y_1823_);
lean_dec_ref(v___y_1822_);
lean_dec(v___y_1821_);
lean_dec_ref(v___y_1820_);
lean_dec(v___y_1819_);
lean_dec(v___y_1818_);
lean_dec_ref(v_as_1814_);
return v_res_1831_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1(lean_object* v_t_1832_, lean_object* v_init_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_){
_start:
{
lean_object* v_root_1845_; lean_object* v_tail_1846_; lean_object* v___y_1847_; uint8_t v___y_1848_; 
v_root_1845_ = lean_ctor_get(v_t_1832_, 0);
v_tail_1846_ = lean_ctor_get(v_t_1832_, 1);
lean_inc(v_init_1833_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1(v_init_1833_, v_root_1845_, v_init_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_, v___y_1842_, v___y_1843_);
v___y_1847_ = _res.v0;
v___y_1848_ = _res.v1;
}
lean_dec(v_init_1833_);
if (v___y_1848_ == 0)
{
if (lean_obj_tag(v___y_1847_) == 0)
{
lean_object* v_a_1849_; uint8_t v_tag_1850_; 
v_a_1849_ = lean_ctor_get(v___y_1847_, 0);
lean_inc(v_a_1849_);
lean_dec_ref_known(v___y_1847_, 1);
v_tag_1850_ = 0;
struct lean_results_1 _res = {v_a_1849_, v_tag_1850_};
return _res;
}
else
{
lean_object* v_a_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; size_t v_sz_1854_; size_t v___x_1855_; lean_object* v___y_1856_; uint8_t v___y_1857_; 
v_a_1851_ = lean_ctor_get(v___y_1847_, 0);
lean_inc(v_a_1851_);
lean_dec_ref_known(v___y_1847_, 1);
v___x_1852_ = lean_box(0);
v___x_1853_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1853_, 0, v___x_1852_);
lean_ctor_set(v___x_1853_, 1, v_a_1851_);
v_sz_1854_ = lean_array_size(v_tail_1846_);
v___x_1855_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__2(v_tail_1846_, v_sz_1854_, v___x_1855_, v___x_1853_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_, v___y_1841_, v___y_1842_, v___y_1843_);
v___y_1856_ = _res.v0;
v___y_1857_ = _res.v1;
}
if (v___y_1857_ == 0)
{
lean_object* v_fst_1858_; 
v_fst_1858_ = lean_ctor_get(v___y_1856_, 0);
if (!lean_is_scalar(v_fst_1858_))
{
lean_object* v_val_1861_; uint8_t v_tag_1862_; 
lean_inc_ref(v_fst_1858_);
lean_dec(v___y_1856_);
v_val_1861_ = lean_ctor_get(v_fst_1858_, 0);
lean_inc(v_val_1861_);
lean_dec_ref_known(v_fst_1858_, 1);
v_tag_1862_ = 0;
struct lean_results_1 _res = {v_val_1861_, v_tag_1862_};
return _res;
}
else
{
lean_object* v_snd_1859_; uint8_t v_tag_1860_; 
v_snd_1859_ = lean_ctor_get(v___y_1856_, 1);
lean_inc(v_snd_1859_);
lean_dec(v___y_1856_);
v_tag_1860_ = 0;
struct lean_results_1 _res = {v_snd_1859_, v_tag_1860_};
return _res;
}
}
else
{
uint8_t v_tag_1863_; 
v_tag_1863_ = 1;
struct lean_results_1 _res = {v___y_1856_, v_tag_1863_};
return _res;
}
}
}
else
{
uint8_t v_tag_1864_; 
v_tag_1864_ = 1;
struct lean_results_1 _res = {v___y_1847_, v_tag_1864_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1___boxed(lean_object* v_t_1865_, lean_object* v_init_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_, lean_object* v___y_1870_, lean_object* v___y_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_){
_start:
{
lean_object* v_res_1878_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1(v_t_1865_, v_init_1866_, v___y_1867_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_, v___y_1875_, v___y_1876_);
v_res_1878_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1878_, 0, _res.v0);
}
lean_dec(v___y_1876_);
lean_dec_ref(v___y_1875_);
lean_dec(v___y_1874_);
lean_dec_ref(v___y_1873_);
lean_dec(v___y_1872_);
lean_dec_ref(v___y_1871_);
lean_dec(v___y_1870_);
lean_dec_ref(v___y_1869_);
lean_dec(v___y_1868_);
lean_dec(v___y_1867_);
lean_dec_ref(v_t_1865_);
return v_res_1878_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_checkDvds___closed__1(void){
_start:
{
lean_object* v___x_1880_; lean_object* v___x_1881_; lean_object* v___x_1882_; lean_object* v___x_1883_; lean_object* v___x_1884_; lean_object* v___x_1885_; 
v___x_1880_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_checkDvds___closed__0));
v___x_1881_ = lean_unsigned_to_nat(2u);
v___x_1882_ = lean_unsigned_to_nat(65u);
v___x_1883_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1_spec__1_spec__3_spec__4___closed__1));
v___x_1884_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_1885_ = l_mkPanicMessageWithDecl(v___x_1884_, v___x_1883_, v___x_1882_, v___x_1881_, v___x_1880_);
return v___x_1885_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkDvds(lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_, lean_object* v_a_1893_, lean_object* v_a_1894_, lean_object* v_a_1895_){
_start:
{
lean_object* v___y_1897_; uint8_t v___y_1898_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1886_, v_a_1894_);
v___y_1897_ = _res.v0;
v___y_1898_ = _res.v1;
}
if (v___y_1898_ == 0)
{
lean_object* v_vars_1899_; lean_object* v_dvds_1900_; lean_object* v_size_1901_; lean_object* v_size_1902_; uint8_t v___x_1903_; 
v_vars_1899_ = lean_ctor_get(v___y_1897_, 0);
lean_inc_ref(v_vars_1899_);
v_dvds_1900_ = lean_ctor_get(v___y_1897_, 5);
lean_inc_ref(v_dvds_1900_);
lean_dec(v___y_1897_);
v_size_1901_ = lean_ctor_get(v_vars_1899_, 2);
lean_inc(v_size_1901_);
lean_dec_ref(v_vars_1899_);
v_size_1902_ = lean_ctor_get(v_dvds_1900_, 2);
v___x_1903_ = lean_nat_dec_eq(v_size_1901_, v_size_1902_);
lean_dec(v_size_1901_);
if (v___x_1903_ == 0)
{
lean_object* v___x_1904_; 
lean_dec_ref(v_dvds_1900_);
v___x_1904_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_checkDvds___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_checkDvds___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_checkDvds___closed__1);
return l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_1904_, v_a_1886_, v_a_1887_, v_a_1888_, v_a_1889_, v_a_1890_, v_a_1891_, v_a_1892_, v_a_1893_, v_a_1894_, v_a_1895_);
}
else
{
lean_object* v___x_1907_; lean_object* v___y_1908_; uint8_t v___y_1909_; 
v___x_1907_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__1(v_dvds_1900_, v___x_1907_, v_a_1886_, v_a_1887_, v_a_1888_, v_a_1889_, v_a_1890_, v_a_1891_, v_a_1892_, v_a_1893_, v_a_1894_, v_a_1895_);
v___y_1908_ = _res.v0;
v___y_1909_ = _res.v1;
}
lean_dec_ref(v_dvds_1900_);
if (v___y_1909_ == 0)
{
lean_object* v___x_1910_; uint8_t v_tag_1911_; 
lean_dec(v___y_1908_);
v___x_1910_ = lean_box(0);
v_tag_1911_ = 0;
struct lean_results_1 _res = {v___x_1910_, v_tag_1911_};
return _res;
}
else
{
uint8_t v_tag_1912_; 
v_tag_1912_ = 1;
struct lean_results_1 _res = {v___y_1908_, v_tag_1912_};
return _res;
}
}
}
else
{
uint8_t v_tag_1913_; 
v_tag_1913_ = 1;
struct lean_results_1 _res = {v___y_1897_, v_tag_1913_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkDvds___boxed(lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_, lean_object* v_a_1924_){
_start:
{
lean_object* v_res_1925_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkDvds(v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_, v_a_1921_, v_a_1922_, v_a_1923_);
v_res_1925_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1925_, 0, _res.v0);
}
lean_dec(v_a_1923_);
lean_dec_ref(v_a_1922_);
lean_dec(v_a_1921_);
lean_dec_ref(v_a_1920_);
lean_dec(v_a_1919_);
lean_dec_ref(v_a_1918_);
lean_dec(v_a_1917_);
lean_dec_ref(v_a_1916_);
lean_dec(v_a_1915_);
lean_dec(v_a_1914_);
return v_res_1925_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1932_; 
v___x_1927_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkCnstrOf___closed__3));
v___x_1928_ = lean_unsigned_to_nat(6u);
v___x_1929_ = lean_unsigned_to_nat(81u);
v___x_1930_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__0));
v___x_1931_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_1932_ = l_mkPanicMessageWithDecl(v___x_1931_, v___x_1930_, v___x_1929_, v___x_1928_, v___x_1927_);
return v___x_1932_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; 
v___x_1934_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__2));
v___x_1935_ = lean_unsigned_to_nat(6u);
v___x_1936_ = lean_unsigned_to_nat(79u);
v___x_1937_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__0));
v___x_1938_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_1939_ = l_mkPanicMessageWithDecl(v___x_1938_, v___x_1937_, v___x_1936_, v___x_1935_, v___x_1934_);
return v___x_1939_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0(lean_object* v_vars_1940_, lean_object* v___x_1941_, lean_object* v_x_1942_, lean_object* v_____s_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_){
_start:
{
lean_object* v_fst_1960_; lean_object* v_snd_1961_; lean_object* v_size_1962_; uint8_t v___x_1963_; 
v_fst_1960_ = lean_ctor_get(v_x_1942_, 0);
v_snd_1961_ = lean_ctor_get(v_x_1942_, 1);
v_size_1962_ = lean_ctor_get(v_vars_1940_, 2);
v___x_1963_ = lean_nat_dec_lt(v_snd_1961_, v_size_1962_);
if (v___x_1963_ == 0)
{
lean_object* v___x_1964_; lean_object* v___y_1965_; uint8_t v___y_1966_; 
v___x_1964_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__1);
{
struct lean_results_1 _res = l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_1964_, v___y_1944_, v___y_1945_, v___y_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_);
v___y_1965_ = _res.v0;
v___y_1966_ = _res.v1;
}
if (v___y_1966_ == 0)
{
lean_dec(v___y_1965_);
goto v___jp_1955_;
}
else
{
uint8_t v_tag_1967_; 
v_tag_1967_ = 1;
struct lean_results_1 _res = {v___y_1965_, v_tag_1967_};
return _res;
}
}
else
{
lean_object* v___x_1968_; size_t v___x_1969_; size_t v___x_1970_; uint8_t v___x_1971_; 
v___x_1968_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1941_, v_vars_1940_, v_snd_1961_);
v___x_1969_ = lean_ptr_addr(v_fst_1960_);
v___x_1970_ = lean_ptr_addr(v___x_1968_);
lean_dec(v___x_1968_);
v___x_1971_ = lean_usize_dec_eq(v___x_1969_, v___x_1970_);
if (v___x_1971_ == 0)
{
lean_object* v___x_1972_; 
v___x_1972_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__3, &l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__3_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__3);
return l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_1972_, v___y_1944_, v___y_1945_, v___y_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_);
}
else
{
goto v___jp_1955_;
}
}
v___jp_1955_:
{
lean_object* v___x_1956_; lean_object* v___x_1957_; lean_object* v___x_1958_; uint8_t v_tag_1959_; 
v___x_1956_ = lean_unsigned_to_nat(1u);
v___x_1957_ = lean_nat_add(v_____s_1943_, v___x_1956_);
v___x_1958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1958_, 0, v___x_1957_);
v_tag_1959_ = 0;
struct lean_results_1 _res = {v___x_1958_, v_tag_1959_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___boxed(lean_object* v_vars_1975_, lean_object* v___x_1976_, lean_object* v_x_1977_, lean_object* v_____s_1978_, lean_object* v___y_1979_, lean_object* v___y_1980_, lean_object* v___y_1981_, lean_object* v___y_1982_, lean_object* v___y_1983_, lean_object* v___y_1984_, lean_object* v___y_1985_, lean_object* v___y_1986_, lean_object* v___y_1987_, lean_object* v___y_1988_, lean_object* v___y_1989_){
_start:
{
lean_object* v_res_1990_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0(v_vars_1975_, v___x_1976_, v_x_1977_, v_____s_1978_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_);
v_res_1990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1990_, 0, _res.v0);
}
lean_dec(v___y_1988_);
lean_dec_ref(v___y_1987_);
lean_dec(v___y_1986_);
lean_dec_ref(v___y_1985_);
lean_dec(v___y_1984_);
lean_dec_ref(v___y_1983_);
lean_dec(v___y_1982_);
lean_dec_ref(v___y_1981_);
lean_dec(v___y_1980_);
lean_dec(v___y_1979_);
lean_dec(v_____s_1978_);
lean_dec_ref(v_x_1977_);
lean_dec_ref(v___x_1976_);
lean_dec_ref(v_vars_1975_);
return v_res_1990_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_f_1991_, lean_object* v_keys_1992_, lean_object* v_vals_1993_, lean_object* v_i_1994_, lean_object* v_acc_1995_, lean_object* v___y_1996_, lean_object* v___y_1997_, lean_object* v___y_1998_, lean_object* v___y_1999_, lean_object* v___y_2000_, lean_object* v___y_2001_, lean_object* v___y_2002_, lean_object* v___y_2003_, lean_object* v___y_2004_, lean_object* v___y_2005_){
_start:
{
lean_object* v___x_2007_; uint8_t v___x_2008_; 
v___x_2007_ = lean_array_get_size(v_keys_1992_);
v___x_2008_ = lean_nat_dec_lt(v_i_1994_, v___x_2007_);
if (v___x_2008_ == 0)
{
lean_object* v___x_2009_; uint8_t v_tag_2010_; 
lean_dec(v_i_1994_);
lean_dec_ref(v_f_1991_);
v___x_2009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2009_, 0, v_acc_1995_);
v_tag_2010_ = 0;
struct lean_results_1 _res = {v___x_2009_, v_tag_2010_};
return _res;
}
else
{
lean_object* v_k_2011_; lean_object* v_v_2012_; lean_object* v___x_2013_; 
v_k_2011_ = lean_array_fget_borrowed(v_keys_1992_, v_i_1994_);
v_v_2012_ = lean_array_fget_borrowed(v_vals_1993_, v_i_1994_);
lean_inc_ref(v_f_1991_);
lean_inc(v___y_2005_);
lean_inc_ref(v___y_2004_);
lean_inc(v___y_2003_);
lean_inc_ref(v___y_2002_);
lean_inc(v___y_2001_);
lean_inc_ref(v___y_2000_);
lean_inc(v___y_1999_);
lean_inc_ref(v___y_1998_);
lean_inc(v___y_1997_);
lean_inc(v___y_1996_);
lean_inc(v_v_2012_);
lean_inc(v_k_2011_);
v___x_2013_ = lean_apply_14(v_f_1991_, v_acc_1995_, v_k_2011_, v_v_2012_, v___y_1996_, v___y_1997_, v___y_1998_, v___y_1999_, v___y_2000_, v___y_2001_, v___y_2002_, v___y_2003_, v___y_2004_, v___y_2005_, lean_box(0));
if (lean_ptr_tag(v___x_2013_) == 0)
{
lean_object* v_a_2014_; 
v_a_2014_ = lean_ctor_get(v___x_2013_, 0);
lean_inc(v_a_2014_);
if (lean_obj_tag(v_a_2014_) == 0)
{
lean_dec_ref_known(v_a_2014_, 1);
lean_dec(v_i_1994_);
lean_dec_ref(v_f_1991_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2013_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2013_);
lean_dec_ref(v___x_2013_);
return _res;
}
else
{
lean_object* v_a_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; 
lean_dec_ref_known(v___x_2013_, 1);
v_a_2015_ = lean_ctor_get(v_a_2014_, 0);
lean_inc(v_a_2015_);
lean_dec_ref_known(v_a_2014_, 1);
v___x_2016_ = lean_unsigned_to_nat(1u);
v___x_2017_ = lean_nat_add(v_i_1994_, v___x_2016_);
lean_dec(v_i_1994_);
v_i_1994_ = v___x_2017_;
v_acc_1995_ = v_a_2015_;
goto _start;
}
}
else
{
lean_dec(v_i_1994_);
lean_dec_ref(v_f_1991_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2013_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2013_);
lean_dec_ref(v___x_2013_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_f_2020_, lean_object* v_keys_2021_, lean_object* v_vals_2022_, lean_object* v_i_2023_, lean_object* v_acc_2024_, lean_object* v___y_2025_, lean_object* v___y_2026_, lean_object* v___y_2027_, lean_object* v___y_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_){
_start:
{
lean_object* v_res_2036_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2020_, v_keys_2021_, v_vals_2022_, v_i_2023_, v_acc_2024_, v___y_2025_, v___y_2026_, v___y_2027_, v___y_2028_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_, v___y_2034_);
v_res_2036_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2036_, 0, _res.v0);
}
lean_dec(v___y_2034_);
lean_dec_ref(v___y_2033_);
lean_dec(v___y_2032_);
lean_dec_ref(v___y_2031_);
lean_dec(v___y_2030_);
lean_dec_ref(v___y_2029_);
lean_dec(v___y_2028_);
lean_dec_ref(v___y_2027_);
lean_dec(v___y_2026_);
lean_dec(v___y_2025_);
lean_dec_ref(v_vals_2022_);
lean_dec_ref(v_keys_2021_);
return v_res_2036_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_2037_, lean_object* v_as_2038_, size_t v_i_2039_, size_t v_stop_2040_, lean_object* v_b_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_){
_start:
{
lean_object* v_a_2054_; lean_object* v___y_2060_; uint8_t v___x_2063_; 
v___x_2063_ = lean_usize_dec_eq(v_i_2039_, v_stop_2040_);
if (v___x_2063_ == 0)
{
lean_object* v___x_2064_; 
v___x_2064_ = lean_array_uget_borrowed(v_as_2038_, v_i_2039_);
switch(lean_obj_tag(v___x_2064_))
{
case 0:
{
lean_object* v_key_2065_; lean_object* v_val_2066_; lean_object* v___x_2067_; 
v_key_2065_ = lean_ctor_get(v___x_2064_, 0);
v_val_2066_ = lean_ctor_get(v___x_2064_, 1);
lean_inc_ref(v_f_2037_);
lean_inc(v___y_2051_);
lean_inc_ref(v___y_2050_);
lean_inc(v___y_2049_);
lean_inc_ref(v___y_2048_);
lean_inc(v___y_2047_);
lean_inc_ref(v___y_2046_);
lean_inc(v___y_2045_);
lean_inc_ref(v___y_2044_);
lean_inc(v___y_2043_);
lean_inc(v___y_2042_);
lean_inc(v_val_2066_);
lean_inc(v_key_2065_);
v___x_2067_ = lean_apply_14(v_f_2037_, v_b_2041_, v_key_2065_, v_val_2066_, v___y_2042_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_, v___y_2047_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_, lean_box(0));
v___y_2060_ = v___x_2067_;
goto v___jp_2059_;
}
case 1:
{
lean_object* v_node_2068_; lean_object* v___x_2069_; 
v_node_2068_ = lean_ctor_get(v___x_2064_, 0);
lean_inc(v_node_2068_);
lean_inc_ref(v_f_2037_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1___redArg(v_f_2037_, v_node_2068_, v_b_2041_, v___y_2042_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_, v___y_2047_, v___y_2048_, v___y_2049_, v___y_2050_, v___y_2051_);
v___x_2069_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2069_, 0, _res.v0);
}
v___y_2060_ = v___x_2069_;
goto v___jp_2059_;
}
case 2:
{
v_a_2054_ = v_b_2041_;
goto v___jp_2053_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_2070_; uint8_t v_tag_2071_; 
lean_dec_ref(v_f_2037_);
v___x_2070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2070_, 0, v_b_2041_);
v_tag_2071_ = 0;
struct lean_results_1 _res = {v___x_2070_, v_tag_2071_};
return _res;
}
v___jp_2053_:
{
size_t v___x_2055_; size_t v___x_2056_; 
v___x_2055_ = ((size_t)1ULL);
v___x_2056_ = lean_usize_add(v_i_2039_, v___x_2055_);
v_i_2039_ = v___x_2056_;
v_b_2041_ = v_a_2054_;
goto _start;
}
v___jp_2059_:
{
if (lean_ptr_tag(v___y_2060_) == 0)
{
lean_object* v_a_2061_; 
v_a_2061_ = lean_ctor_get(v___y_2060_, 0);
if (lean_obj_tag(v_a_2061_) == 0)
{
lean_dec_ref(v_f_2037_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2060_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2060_);
lean_dec_ref(v___y_2060_);
return _res;
}
else
{
lean_object* v_a_2062_; 
lean_inc_ref(v_a_2061_);
lean_dec_ref_known(v___y_2060_, 1);
v_a_2062_ = lean_ctor_get(v_a_2061_, 0);
lean_inc(v_a_2062_);
lean_dec_ref_known(v_a_2061_, 1);
v_a_2054_ = v_a_2062_;
goto v___jp_2053_;
}
}
else
{
lean_dec_ref(v_f_2037_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_2060_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_2060_);
lean_dec_ref(v___y_2060_);
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1___redArg(lean_object* v_f_2072_, lean_object* v_x_2073_, lean_object* v_x_2074_, lean_object* v___y_2075_, lean_object* v___y_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_){
_start:
{
if (lean_ptr_tag(v_x_2073_) == 0)
{
lean_object* v_es_2086_; lean_object* v___x_2088_; uint8_t v_isShared_2089_; uint8_t v_isSharedCheck_2101_; 
v_es_2086_ = lean_ctor_get(v_x_2073_, 0);
v_isSharedCheck_2101_ = !lean_is_exclusive(v_x_2073_);
if (v_isSharedCheck_2101_ == 0)
{
v___x_2088_ = v_x_2073_;
v_isShared_2089_ = v_isSharedCheck_2101_;
goto v_resetjp_2087_;
}
else
{
lean_inc(v_es_2086_);
lean_dec(v_x_2073_);
v___x_2088_ = lean_box(0);
v_isShared_2089_ = v_isSharedCheck_2101_;
goto v_resetjp_2087_;
}
v_resetjp_2087_:
{
lean_object* v___x_2090_; lean_object* v___x_2091_; uint8_t v___x_2092_; 
v___x_2090_ = lean_unsigned_to_nat(0u);
v___x_2091_ = lean_array_get_size(v_es_2086_);
v___x_2092_ = lean_nat_dec_lt(v___x_2090_, v___x_2091_);
if (v___x_2092_ == 0)
{
lean_object* v___x_2094_; 
lean_dec_ref(v_es_2086_);
lean_dec_ref(v_f_2072_);
if (v_isShared_2089_ == 0)
{
lean_ctor_set_tag(v___x_2088_, 1);
lean_ctor_set(v___x_2088_, 0, v_x_2074_);
v___x_2094_ = v___x_2088_;
goto v_reusejp_2093_;
}
else
{
lean_object* v_reuseFailAlloc_2096_; 
v_reuseFailAlloc_2096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2096_, 0, v_x_2074_);
v___x_2094_ = v_reuseFailAlloc_2096_;
goto v_reusejp_2093_;
}
v_reusejp_2093_:
{
uint8_t v_tag_2095_; 
v_tag_2095_ = 0;
struct lean_results_1 _res = {v___x_2094_, v_tag_2095_};
return _res;
}
}
else
{
size_t v___x_2097_; size_t v___x_2098_; lean_object* v___y_2099_; uint8_t v___y_2100_; 
lean_del_object(v___x_2088_);
v___x_2097_ = ((size_t)0ULL);
v___x_2098_ = lean_usize_of_nat(v___x_2091_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__2___redArg(v_f_2072_, v_es_2086_, v___x_2097_, v___x_2098_, v_x_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_, v___y_2084_);
v___y_2099_ = _res.v0;
v___y_2100_ = _res.v1;
}
lean_dec_ref(v_es_2086_);
struct lean_results_1 _res = {v___y_2099_, v___y_2100_};
return _res;
}
}
}
else
{
lean_object* v_ks_2102_; lean_object* v_vs_2103_; lean_object* v___x_2104_; lean_object* v___y_2105_; uint8_t v___y_2106_; 
v_ks_2102_ = lean_ctor_get(v_x_2073_, 0);
lean_inc_ref(v_ks_2102_);
v_vs_2103_ = lean_ctor_get(v_x_2073_, 1);
lean_inc_ref(v_vs_2103_);
lean_dec_ref_known(v_x_2073_, 2);
v___x_2104_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2072_, v_ks_2102_, v_vs_2103_, v___x_2104_, v_x_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_, v___y_2084_);
v___y_2105_ = _res.v0;
v___y_2106_ = _res.v1;
}
lean_dec_ref(v_vs_2103_);
lean_dec_ref(v_ks_2102_);
struct lean_results_1 _res = {v___y_2105_, v___y_2106_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_f_2107_, lean_object* v_x_2108_, lean_object* v_x_2109_, lean_object* v___y_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_, lean_object* v___y_2118_, lean_object* v___y_2119_, lean_object* v___y_2120_){
_start:
{
lean_object* v_res_2121_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1___redArg(v_f_2107_, v_x_2108_, v_x_2109_, v___y_2110_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_, v___y_2116_, v___y_2117_, v___y_2118_, v___y_2119_);
v_res_2121_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2121_, 0, _res.v0);
}
lean_dec(v___y_2119_);
lean_dec_ref(v___y_2118_);
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec(v___y_2115_);
lean_dec_ref(v___y_2114_);
lean_dec(v___y_2113_);
lean_dec_ref(v___y_2112_);
lean_dec(v___y_2111_);
lean_dec(v___y_2110_);
return v_res_2121_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_f_2122_, lean_object* v_as_2123_, lean_object* v_i_2124_, lean_object* v_stop_2125_, lean_object* v_b_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_){
_start:
{
size_t v_i_boxed_2138_; size_t v_stop_boxed_2139_; lean_object* v_res_2140_; 
v_i_boxed_2138_ = lean_unbox_usize(v_i_2124_);
lean_dec(v_i_2124_);
v_stop_boxed_2139_ = lean_unbox_usize(v_stop_2125_);
lean_dec(v_stop_2125_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__2___redArg(v_f_2122_, v_as_2123_, v_i_boxed_2138_, v_stop_boxed_2139_, v_b_2126_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_, v___y_2133_, v___y_2134_, v___y_2135_, v___y_2136_);
v_res_2140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2140_, 0, _res.v0);
}
lean_dec(v___y_2136_);
lean_dec_ref(v___y_2135_);
lean_dec(v___y_2134_);
lean_dec_ref(v___y_2133_);
lean_dec(v___y_2132_);
lean_dec_ref(v___y_2131_);
lean_dec(v___y_2130_);
lean_dec_ref(v___y_2129_);
lean_dec(v___y_2128_);
lean_dec(v___y_2127_);
lean_dec_ref(v_as_2123_);
return v_res_2140_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0___redArg___lam__0(lean_object* v_f_2141_, lean_object* v_s_2142_, lean_object* v_a_2143_, lean_object* v_b_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_){
_start:
{
lean_object* v___x_2156_; lean_object* v___x_2157_; 
v___x_2156_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2156_, 0, v_a_2143_);
lean_ctor_set(v___x_2156_, 1, v_b_2144_);
lean_inc(v___y_2154_);
lean_inc_ref(v___y_2153_);
lean_inc(v___y_2152_);
lean_inc_ref(v___y_2151_);
lean_inc(v___y_2150_);
lean_inc_ref(v___y_2149_);
lean_inc(v___y_2148_);
lean_inc_ref(v___y_2147_);
lean_inc(v___y_2146_);
lean_inc(v___y_2145_);
v___x_2157_ = lean_apply_13(v_f_2141_, v___x_2156_, v_s_2142_, v___y_2145_, v___y_2146_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_, lean_box(0));
if (lean_ptr_tag(v___x_2157_) == 0)
{
lean_object* v_a_2158_; 
v_a_2158_ = lean_ctor_get(v___x_2157_, 0);
lean_inc(v_a_2158_);
lean_dec_ref_known(v___x_2157_, 1);
if (lean_obj_tag(v_a_2158_) == 0)
{
lean_object* v_a_2159_; lean_object* v___x_2161_; uint8_t v_isShared_2162_; uint8_t v_isSharedCheck_2167_; 
v_a_2159_ = lean_ctor_get(v_a_2158_, 0);
v_isSharedCheck_2167_ = !lean_is_exclusive(v_a_2158_);
if (v_isSharedCheck_2167_ == 0)
{
v___x_2161_ = v_a_2158_;
v_isShared_2162_ = v_isSharedCheck_2167_;
goto v_resetjp_2160_;
}
else
{
lean_inc(v_a_2159_);
lean_dec(v_a_2158_);
v___x_2161_ = lean_box(0);
v_isShared_2162_ = v_isSharedCheck_2167_;
goto v_resetjp_2160_;
}
v_resetjp_2160_:
{
lean_object* v___x_2164_; 
if (v_isShared_2162_ == 0)
{
v___x_2164_ = v___x_2161_;
goto v_reusejp_2163_;
}
else
{
lean_object* v_reuseFailAlloc_2166_; 
v_reuseFailAlloc_2166_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2166_, 0, v_a_2159_);
v___x_2164_ = v_reuseFailAlloc_2166_;
goto v_reusejp_2163_;
}
v_reusejp_2163_:
{
uint8_t v_tag_2165_; 
v_tag_2165_ = 0;
struct lean_results_1 _res = {v___x_2164_, v_tag_2165_};
return _res;
}
}
}
else
{
lean_object* v_a_2168_; lean_object* v___x_2170_; uint8_t v_isShared_2171_; uint8_t v_isSharedCheck_2176_; 
v_a_2168_ = lean_ctor_get(v_a_2158_, 0);
v_isSharedCheck_2176_ = !lean_is_exclusive(v_a_2158_);
if (v_isSharedCheck_2176_ == 0)
{
v___x_2170_ = v_a_2158_;
v_isShared_2171_ = v_isSharedCheck_2176_;
goto v_resetjp_2169_;
}
else
{
lean_inc(v_a_2168_);
lean_dec(v_a_2158_);
v___x_2170_ = lean_box(0);
v_isShared_2171_ = v_isSharedCheck_2176_;
goto v_resetjp_2169_;
}
v_resetjp_2169_:
{
lean_object* v___x_2173_; 
if (v_isShared_2171_ == 0)
{
v___x_2173_ = v___x_2170_;
goto v_reusejp_2172_;
}
else
{
lean_object* v_reuseFailAlloc_2175_; 
v_reuseFailAlloc_2175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2175_, 0, v_a_2168_);
v___x_2173_ = v_reuseFailAlloc_2175_;
goto v_reusejp_2172_;
}
v_reusejp_2172_:
{
uint8_t v_tag_2174_; 
v_tag_2174_ = 0;
struct lean_results_1 _res = {v___x_2173_, v_tag_2174_};
return _res;
}
}
}
}
else
{
lean_object* v_a_2177_; uint8_t v_tag_2178_; 
v_a_2177_ = lean_ctor_get(v___x_2157_, 0);
lean_inc(v_a_2177_);
lean_dec_ref_known(v___x_2157_, 1);
v_tag_2178_ = 1;
struct lean_results_1 _res = {v_a_2177_, v_tag_2178_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0___redArg___lam__0___boxed(lean_object* v_f_2179_, lean_object* v_s_2180_, lean_object* v_a_2181_, lean_object* v_b_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_){
_start:
{
lean_object* v_res_2194_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0___redArg___lam__0(v_f_2179_, v_s_2180_, v_a_2181_, v_b_2182_, v___y_2183_, v___y_2184_, v___y_2185_, v___y_2186_, v___y_2187_, v___y_2188_, v___y_2189_, v___y_2190_, v___y_2191_, v___y_2192_);
v_res_2194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2194_, 0, _res.v0);
}
lean_dec(v___y_2192_);
lean_dec_ref(v___y_2191_);
lean_dec(v___y_2190_);
lean_dec_ref(v___y_2189_);
lean_dec(v___y_2188_);
lean_dec_ref(v___y_2187_);
lean_dec(v___y_2186_);
lean_dec_ref(v___y_2185_);
lean_dec(v___y_2184_);
lean_dec(v___y_2183_);
return v_res_2194_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0___redArg(lean_object* v_map_2195_, lean_object* v_init_2196_, lean_object* v_f_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_){
_start:
{
lean_object* v___f_2209_; lean_object* v___y_2210_; uint8_t v___y_2211_; 
v___f_2209_ = lean_alloc_closure((void*)(l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0___redArg___lam__0___boxed), 15, 1);
lean_closure_set(v___f_2209_, 0, v_f_2197_);
lean_inc_ref(v_map_2195_);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1___redArg(v___f_2209_, v_map_2195_, v_init_2196_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_);
v___y_2210_ = _res.v0;
v___y_2211_ = _res.v1;
}
if (v___y_2211_ == 0)
{
lean_object* v_a_2212_; uint8_t v_tag_2213_; 
v_a_2212_ = lean_ctor_get(v___y_2210_, 0);
lean_inc(v_a_2212_);
lean_dec(v___y_2210_);
v_tag_2213_ = 0;
struct lean_results_1 _res = {v_a_2212_, v_tag_2213_};
return _res;
}
else
{
uint8_t v_tag_2214_; 
v_tag_2214_ = 1;
struct lean_results_1 _res = {v___y_2210_, v_tag_2214_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0___redArg___boxed(lean_object* v_map_2215_, lean_object* v_init_2216_, lean_object* v_f_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_, lean_object* v___y_2220_, lean_object* v___y_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_){
_start:
{
lean_object* v_res_2229_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0___redArg(v_map_2215_, v_init_2216_, v_f_2217_, v___y_2218_, v___y_2219_, v___y_2220_, v___y_2221_, v___y_2222_, v___y_2223_, v___y_2224_, v___y_2225_, v___y_2226_, v___y_2227_);
v_res_2229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2229_, 0, _res.v0);
}
lean_dec(v___y_2227_);
lean_dec_ref(v___y_2226_);
lean_dec(v___y_2225_);
lean_dec_ref(v___y_2224_);
lean_dec(v___y_2223_);
lean_dec_ref(v___y_2222_);
lean_dec(v___y_2221_);
lean_dec_ref(v___y_2220_);
lean_dec(v___y_2219_);
lean_dec(v___y_2218_);
lean_dec_ref(v_map_2215_);
return v_res_2229_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__1(void){
_start:
{
lean_object* v___x_2231_; lean_object* v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2236_; 
v___x_2231_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__0));
v___x_2232_ = lean_unsigned_to_nat(2u);
v___x_2233_ = lean_unsigned_to_nat(83u);
v___x_2234_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__0));
v___x_2235_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_2236_ = l_mkPanicMessageWithDecl(v___x_2235_, v___x_2234_, v___x_2233_, v___x_2232_, v___x_2231_);
return v___x_2236_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__3(void){
_start:
{
lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v___x_2242_; lean_object* v___x_2243_; 
v___x_2238_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__2));
v___x_2239_ = lean_unsigned_to_nat(2u);
v___x_2240_ = lean_unsigned_to_nat(84u);
v___x_2241_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___closed__0));
v___x_2242_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_2243_ = l_mkPanicMessageWithDecl(v___x_2242_, v___x_2241_, v___x_2240_, v___x_2239_, v___x_2238_);
return v___x_2243_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkVars(lean_object* v_a_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_, lean_object* v_a_2249_, lean_object* v_a_2250_, lean_object* v_a_2251_, lean_object* v_a_2252_, lean_object* v_a_2253_){
_start:
{
lean_object* v___x_2255_; lean_object* v___y_2256_; uint8_t v___y_2257_; 
v___x_2255_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_2244_, v_a_2252_);
v___y_2256_ = _res.v0;
v___y_2257_ = _res.v1;
}
if (v___y_2257_ == 0)
{
lean_object* v_vars_2258_; lean_object* v_varMap_2259_; lean_object* v_active_2260_; lean_object* v___f_2261_; lean_object* v___x_2262_; lean_object* v___y_2263_; uint8_t v___y_2264_; 
v_vars_2258_ = lean_ctor_get(v___y_2256_, 0);
lean_inc_ref_n(v_vars_2258_, 2);
v_varMap_2259_ = lean_ctor_get(v___y_2256_, 1);
lean_inc_ref(v_varMap_2259_);
v_active_2260_ = lean_ctor_get(v___y_2256_, 10);
lean_inc_ref(v_active_2260_);
lean_dec(v___y_2256_);
v___f_2261_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_checkVars___lam__0___boxed), 15, 2);
lean_closure_set(v___f_2261_, 0, v_vars_2258_);
lean_closure_set(v___f_2261_, 1, v___x_2255_);
v___x_2262_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0___redArg(v_varMap_2259_, v___x_2262_, v___f_2261_, v_a_2244_, v_a_2245_, v_a_2246_, v_a_2247_, v_a_2248_, v_a_2249_, v_a_2250_, v_a_2251_, v_a_2252_, v_a_2253_);
v___y_2263_ = _res.v0;
v___y_2264_ = _res.v1;
}
lean_dec_ref(v_varMap_2259_);
if (v___y_2264_ == 0)
{
lean_object* v_size_2265_; uint8_t v___x_2266_; 
v_size_2265_ = lean_ctor_get(v_vars_2258_, 2);
lean_inc(v_size_2265_);
lean_dec_ref(v_vars_2258_);
v___x_2266_ = lean_nat_dec_eq(v_size_2265_, v___y_2263_);
lean_dec(v___y_2263_);
if (v___x_2266_ == 0)
{
lean_object* v___x_2267_; 
lean_dec(v_size_2265_);
lean_dec_ref(v_active_2260_);
v___x_2267_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__1);
return l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_2267_, v_a_2244_, v_a_2245_, v_a_2246_, v_a_2247_, v_a_2248_, v_a_2249_, v_a_2250_, v_a_2251_, v_a_2252_, v_a_2253_);
}
else
{
lean_object* v_size_2270_; uint8_t v___x_2271_; 
v_size_2270_ = lean_ctor_get(v_active_2260_, 2);
lean_inc(v_size_2270_);
lean_dec_ref(v_active_2260_);
v___x_2271_ = lean_nat_dec_eq(v_size_2270_, v_size_2265_);
lean_dec(v_size_2265_);
lean_dec(v_size_2270_);
if (v___x_2271_ == 0)
{
lean_object* v___x_2272_; 
v___x_2272_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__3, &l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__3_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_checkVars___closed__3);
return l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_2272_, v_a_2244_, v_a_2245_, v_a_2246_, v_a_2247_, v_a_2248_, v_a_2249_, v_a_2250_, v_a_2251_, v_a_2252_, v_a_2253_);
}
else
{
lean_object* v___x_2275_; uint8_t v_tag_2276_; 
v___x_2275_ = lean_box(0);
v_tag_2276_ = 0;
struct lean_results_1 _res = {v___x_2275_, v_tag_2276_};
return _res;
}
}
}
else
{
uint8_t v_tag_2277_; 
lean_dec_ref(v_active_2260_);
lean_dec_ref(v_vars_2258_);
v_tag_2277_ = 1;
struct lean_results_1 _res = {v___y_2263_, v_tag_2277_};
return _res;
}
}
else
{
uint8_t v_tag_2278_; 
v_tag_2278_ = 1;
struct lean_results_1 _res = {v___y_2256_, v_tag_2278_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkVars___boxed(lean_object* v_a_2279_, lean_object* v_a_2280_, lean_object* v_a_2281_, lean_object* v_a_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_){
_start:
{
lean_object* v_res_2290_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkVars(v_a_2279_, v_a_2280_, v_a_2281_, v_a_2282_, v_a_2283_, v_a_2284_, v_a_2285_, v_a_2286_, v_a_2287_, v_a_2288_);
v_res_2290_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2290_, 0, _res.v0);
}
lean_dec(v_a_2288_);
lean_dec_ref(v_a_2287_);
lean_dec(v_a_2286_);
lean_dec_ref(v_a_2285_);
lean_dec(v_a_2284_);
lean_dec_ref(v_a_2283_);
lean_dec(v_a_2282_);
lean_dec_ref(v_a_2281_);
lean_dec(v_a_2280_);
lean_dec(v_a_2279_);
return v_res_2290_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0(lean_object* v_00_u03c3_2291_, lean_object* v_00_u03b2_2292_, lean_object* v_map_2293_, lean_object* v_init_2294_, lean_object* v_f_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_){
_start:
{
return l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0___redArg(v_map_2293_, v_init_2294_, v_f_2295_, v___y_2296_, v___y_2297_, v___y_2298_, v___y_2299_, v___y_2300_, v___y_2301_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0___boxed(lean_object* v_00_u03c3_2309_, lean_object* v_00_u03b2_2310_, lean_object* v_map_2311_, lean_object* v_init_2312_, lean_object* v_f_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_){
_start:
{
lean_object* v_res_2325_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0(v_00_u03c3_2309_, v_00_u03b2_2310_, v_map_2311_, v_init_2312_, v_f_2313_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2323_);
v_res_2325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2325_, 0, _res.v0);
}
lean_dec(v___y_2323_);
lean_dec_ref(v___y_2322_);
lean_dec(v___y_2321_);
lean_dec_ref(v___y_2320_);
lean_dec(v___y_2319_);
lean_dec_ref(v___y_2318_);
lean_dec(v___y_2317_);
lean_dec_ref(v___y_2316_);
lean_dec(v___y_2315_);
lean_dec(v___y_2314_);
lean_dec_ref(v_map_2311_);
return v_res_2325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0___redArg(lean_object* v_map_2326_, lean_object* v_f_2327_, lean_object* v_init_2328_, lean_object* v___y_2329_, lean_object* v___y_2330_, lean_object* v___y_2331_, lean_object* v___y_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1___redArg(v_f_2327_, v_map_2326_, v_init_2328_, v___y_2329_, v___y_2330_, v___y_2331_, v___y_2332_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0___redArg___boxed(lean_object* v_map_2342_, lean_object* v_f_2343_, lean_object* v_init_2344_, lean_object* v___y_2345_, lean_object* v___y_2346_, lean_object* v___y_2347_, lean_object* v___y_2348_, lean_object* v___y_2349_, lean_object* v___y_2350_, lean_object* v___y_2351_, lean_object* v___y_2352_, lean_object* v___y_2353_, lean_object* v___y_2354_, lean_object* v___y_2355_){
_start:
{
lean_object* v_res_2356_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0___redArg(v_map_2342_, v_f_2343_, v_init_2344_, v___y_2345_, v___y_2346_, v___y_2347_, v___y_2348_, v___y_2349_, v___y_2350_, v___y_2351_, v___y_2352_, v___y_2353_, v___y_2354_);
v_res_2356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2356_, 0, _res.v0);
}
lean_dec(v___y_2354_);
lean_dec_ref(v___y_2353_);
lean_dec(v___y_2352_);
lean_dec_ref(v___y_2351_);
lean_dec(v___y_2350_);
lean_dec_ref(v___y_2349_);
lean_dec(v___y_2348_);
lean_dec_ref(v___y_2347_);
lean_dec(v___y_2346_);
lean_dec(v___y_2345_);
return v_res_2356_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0(lean_object* v_00_u03c3_2357_, lean_object* v_00_u03c3_2358_, lean_object* v_00_u03b2_2359_, lean_object* v_map_2360_, lean_object* v_f_2361_, lean_object* v_init_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1___redArg(v_f_2361_, v_map_2360_, v_init_2362_, v___y_2363_, v___y_2364_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_, v___y_2372_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03c3_2376_ = _args[0];
lean_object* v_00_u03c3_2377_ = _args[1];
lean_object* v_00_u03b2_2378_ = _args[2];
lean_object* v_map_2379_ = _args[3];
lean_object* v_f_2380_ = _args[4];
lean_object* v_init_2381_ = _args[5];
lean_object* v___y_2382_ = _args[6];
lean_object* v___y_2383_ = _args[7];
lean_object* v___y_2384_ = _args[8];
lean_object* v___y_2385_ = _args[9];
lean_object* v___y_2386_ = _args[10];
lean_object* v___y_2387_ = _args[11];
lean_object* v___y_2388_ = _args[12];
lean_object* v___y_2389_ = _args[13];
lean_object* v___y_2390_ = _args[14];
lean_object* v___y_2391_ = _args[15];
lean_object* v___y_2392_ = _args[16];
_start:
{
lean_object* v_res_2393_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0(v_00_u03c3_2376_, v_00_u03c3_2377_, v_00_u03b2_2378_, v_map_2379_, v_f_2380_, v_init_2381_, v___y_2382_, v___y_2383_, v___y_2384_, v___y_2385_, v___y_2386_, v___y_2387_, v___y_2388_, v___y_2389_, v___y_2390_, v___y_2391_);
v_res_2393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2393_, 0, _res.v0);
}
lean_dec(v___y_2391_);
lean_dec_ref(v___y_2390_);
lean_dec(v___y_2389_);
lean_dec_ref(v___y_2388_);
lean_dec(v___y_2387_);
lean_dec_ref(v___y_2386_);
lean_dec(v___y_2385_);
lean_dec_ref(v___y_2384_);
lean_dec(v___y_2383_);
lean_dec(v___y_2382_);
return v_res_2393_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1(lean_object* v_00_u03c3_2394_, lean_object* v_00_u03c3_2395_, lean_object* v_00_u03b1_2396_, lean_object* v_00_u03b2_2397_, lean_object* v_f_2398_, lean_object* v_x_2399_, lean_object* v_x_2400_, lean_object* v___y_2401_, lean_object* v___y_2402_, lean_object* v___y_2403_, lean_object* v___y_2404_, lean_object* v___y_2405_, lean_object* v___y_2406_, lean_object* v___y_2407_, lean_object* v___y_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_){
_start:
{
return l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1___redArg(v_f_2398_, v_x_2399_, v_x_2400_, v___y_2401_, v___y_2402_, v___y_2403_, v___y_2404_, v___y_2405_, v___y_2406_, v___y_2407_, v___y_2408_, v___y_2409_, v___y_2410_);
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1___boxed(lean_object** _args){
lean_object* v_00_u03c3_2414_ = _args[0];
lean_object* v_00_u03c3_2415_ = _args[1];
lean_object* v_00_u03b1_2416_ = _args[2];
lean_object* v_00_u03b2_2417_ = _args[3];
lean_object* v_f_2418_ = _args[4];
lean_object* v_x_2419_ = _args[5];
lean_object* v_x_2420_ = _args[6];
lean_object* v___y_2421_ = _args[7];
lean_object* v___y_2422_ = _args[8];
lean_object* v___y_2423_ = _args[9];
lean_object* v___y_2424_ = _args[10];
lean_object* v___y_2425_ = _args[11];
lean_object* v___y_2426_ = _args[12];
lean_object* v___y_2427_ = _args[13];
lean_object* v___y_2428_ = _args[14];
lean_object* v___y_2429_ = _args[15];
lean_object* v___y_2430_ = _args[16];
lean_object* v___y_2431_ = _args[17];
_start:
{
lean_object* v_res_2432_; 
{
struct lean_results_1 _res = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1(v_00_u03c3_2414_, v_00_u03c3_2415_, v_00_u03b1_2416_, v_00_u03b2_2417_, v_f_2418_, v_x_2419_, v_x_2420_, v___y_2421_, v___y_2422_, v___y_2423_, v___y_2424_, v___y_2425_, v___y_2426_, v___y_2427_, v___y_2428_, v___y_2429_, v___y_2430_);
v_res_2432_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2432_, 0, _res.v0);
}
lean_dec(v___y_2430_);
lean_dec_ref(v___y_2429_);
lean_dec(v___y_2428_);
lean_dec_ref(v___y_2427_);
lean_dec(v___y_2426_);
lean_dec_ref(v___y_2425_);
lean_dec(v___y_2424_);
lean_dec_ref(v___y_2423_);
lean_dec(v___y_2422_);
lean_dec(v___y_2421_);
return v_res_2432_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_2433_, lean_object* v_00_u03b2_2434_, lean_object* v_00_u03c3_2435_, lean_object* v_00_u03c3_2436_, lean_object* v_f_2437_, lean_object* v_as_2438_, size_t v_i_2439_, size_t v_stop_2440_, lean_object* v_b_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_, lean_object* v___y_2446_, lean_object* v___y_2447_, lean_object* v___y_2448_, lean_object* v___y_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__2___redArg(v_f_2437_, v_as_2438_, v_i_2439_, v_stop_2440_, v_b_2441_, v___y_2442_, v___y_2443_, v___y_2444_, v___y_2445_, v___y_2446_, v___y_2447_, v___y_2448_, v___y_2449_, v___y_2450_, v___y_2451_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__2___boxed(lean_object** _args){
lean_object* v_00_u03b1_2455_ = _args[0];
lean_object* v_00_u03b2_2456_ = _args[1];
lean_object* v_00_u03c3_2457_ = _args[2];
lean_object* v_00_u03c3_2458_ = _args[3];
lean_object* v_f_2459_ = _args[4];
lean_object* v_as_2460_ = _args[5];
lean_object* v_i_2461_ = _args[6];
lean_object* v_stop_2462_ = _args[7];
lean_object* v_b_2463_ = _args[8];
lean_object* v___y_2464_ = _args[9];
lean_object* v___y_2465_ = _args[10];
lean_object* v___y_2466_ = _args[11];
lean_object* v___y_2467_ = _args[12];
lean_object* v___y_2468_ = _args[13];
lean_object* v___y_2469_ = _args[14];
lean_object* v___y_2470_ = _args[15];
lean_object* v___y_2471_ = _args[16];
lean_object* v___y_2472_ = _args[17];
lean_object* v___y_2473_ = _args[18];
lean_object* v___y_2474_ = _args[19];
_start:
{
size_t v_i_boxed_2475_; size_t v_stop_boxed_2476_; lean_object* v_res_2477_; 
v_i_boxed_2475_ = lean_unbox_usize(v_i_2461_);
lean_dec(v_i_2461_);
v_stop_boxed_2476_ = lean_unbox_usize(v_stop_2462_);
lean_dec(v_stop_2462_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_2455_, v_00_u03b2_2456_, v_00_u03c3_2457_, v_00_u03c3_2458_, v_f_2459_, v_as_2460_, v_i_boxed_2475_, v_stop_boxed_2476_, v_b_2463_, v___y_2464_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_);
v_res_2477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2477_, 0, _res.v0);
}
lean_dec(v___y_2473_);
lean_dec_ref(v___y_2472_);
lean_dec(v___y_2471_);
lean_dec_ref(v___y_2470_);
lean_dec(v___y_2469_);
lean_dec_ref(v___y_2468_);
lean_dec(v___y_2467_);
lean_dec_ref(v___y_2466_);
lean_dec(v___y_2465_);
lean_dec(v___y_2464_);
lean_dec_ref(v_as_2460_);
return v_res_2477_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03c3_2478_, lean_object* v_00_u03c3_2479_, lean_object* v_00_u03b1_2480_, lean_object* v_00_u03b2_2481_, lean_object* v_f_2482_, lean_object* v_keys_2483_, lean_object* v_vals_2484_, lean_object* v_heq_2485_, lean_object* v_i_2486_, lean_object* v_acc_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_){
_start:
{
return l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__3___redArg(v_f_2482_, v_keys_2483_, v_vals_2484_, v_i_2486_, v_acc_2487_, v___y_2488_, v___y_2489_, v___y_2490_, v___y_2491_, v___y_2492_, v___y_2493_, v___y_2494_, v___y_2495_, v___y_2496_, v___y_2497_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__3___boxed(lean_object** _args){
lean_object* v_00_u03c3_2501_ = _args[0];
lean_object* v_00_u03c3_2502_ = _args[1];
lean_object* v_00_u03b1_2503_ = _args[2];
lean_object* v_00_u03b2_2504_ = _args[3];
lean_object* v_f_2505_ = _args[4];
lean_object* v_keys_2506_ = _args[5];
lean_object* v_vals_2507_ = _args[6];
lean_object* v_heq_2508_ = _args[7];
lean_object* v_i_2509_ = _args[8];
lean_object* v_acc_2510_ = _args[9];
lean_object* v___y_2511_ = _args[10];
lean_object* v___y_2512_ = _args[11];
lean_object* v___y_2513_ = _args[12];
lean_object* v___y_2514_ = _args[13];
lean_object* v___y_2515_ = _args[14];
lean_object* v___y_2516_ = _args[15];
lean_object* v___y_2517_ = _args[16];
lean_object* v___y_2518_ = _args[17];
lean_object* v___y_2519_ = _args[18];
lean_object* v___y_2520_ = _args[19];
lean_object* v___y_2521_ = _args[20];
_start:
{
lean_object* v_res_2522_; 
{
struct lean_results_1 _res = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00Lean_PersistentHashMap_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkVars_spec__0_spec__0_spec__1_spec__3(v_00_u03c3_2501_, v_00_u03c3_2502_, v_00_u03b1_2503_, v_00_u03b2_2504_, v_f_2505_, v_keys_2506_, v_vals_2507_, v_heq_2508_, v_i_2509_, v_acc_2510_, v___y_2511_, v___y_2512_, v___y_2513_, v___y_2514_, v___y_2515_, v___y_2516_, v___y_2517_, v___y_2518_, v___y_2519_, v___y_2520_);
v_res_2522_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2522_, 0, _res.v0);
}
lean_dec(v___y_2520_);
lean_dec_ref(v___y_2519_);
lean_dec(v___y_2518_);
lean_dec_ref(v___y_2517_);
lean_dec(v___y_2516_);
lean_dec_ref(v___y_2515_);
lean_dec(v___y_2514_);
lean_dec_ref(v___y_2513_);
lean_dec(v___y_2512_);
lean_dec(v___y_2511_);
lean_dec_ref(v_vals_2507_);
lean_dec_ref(v_keys_2506_);
return v_res_2522_;
}
}
LEAN_EXPORT uint8_t l_List_elem___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__0(lean_object* v_a_2523_, lean_object* v_x_2524_){
_start:
{
if (!lean_is_scalar(v_x_2524_))
{
lean_object* v_head_2526_; lean_object* v_tail_2527_; uint8_t v___x_2528_; 
v_head_2526_ = lean_ctor_get(v_x_2524_, 0);
v_tail_2527_ = lean_ctor_get(v_x_2524_, 1);
v___x_2528_ = lean_nat_dec_eq(v_a_2523_, v_head_2526_);
if (v___x_2528_ == 0)
{
v_x_2524_ = v_tail_2527_;
goto _start;
}
else
{
return v___x_2528_;
}
}
else
{
uint8_t v___x_2525_; 
v___x_2525_ = 0;
return v___x_2525_;
}
}
}
LEAN_EXPORT lean_object* l_List_elem___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__0___boxed(lean_object* v_a_2530_, lean_object* v_x_2531_){
_start:
{
uint8_t v_res_2532_; lean_object* v_r_2533_; 
v_res_2532_ = l_List_elem___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__0(v_a_2530_, v_x_2531_);
lean_dec(v_x_2531_);
lean_dec(v_a_2530_);
v_r_2533_ = lean_box(v_res_2532_);
return v_r_2533_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__2(void){
_start:
{
lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; lean_object* v___x_2541_; 
v___x_2536_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__1));
v___x_2537_ = lean_unsigned_to_nat(6u);
v___x_2538_ = lean_unsigned_to_nat(92u);
v___x_2539_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__0));
v___x_2540_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_2541_ = l_mkPanicMessageWithDecl(v___x_2540_, v___x_2539_, v___x_2538_, v___x_2537_, v___x_2536_);
return v___x_2541_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__4(void){
_start:
{
lean_object* v___x_2543_; lean_object* v___x_2544_; lean_object* v___x_2545_; lean_object* v___x_2546_; lean_object* v___x_2547_; lean_object* v___x_2548_; 
v___x_2543_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__3));
v___x_2544_ = lean_unsigned_to_nat(6u);
v___x_2545_ = lean_unsigned_to_nat(93u);
v___x_2546_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__0));
v___x_2547_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_2548_ = l_mkPanicMessageWithDecl(v___x_2547_, v___x_2546_, v___x_2545_, v___x_2544_, v___x_2543_);
return v___x_2548_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__6(void){
_start:
{
lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; 
v___x_2550_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__5));
v___x_2551_ = lean_unsigned_to_nat(6u);
v___x_2552_ = lean_unsigned_to_nat(94u);
v___x_2553_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__0));
v___x_2554_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_2555_ = l_mkPanicMessageWithDecl(v___x_2554_, v___x_2553_, v___x_2552_, v___x_2551_, v___x_2550_);
return v___x_2555_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__8(void){
_start:
{
lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___x_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; lean_object* v___x_2562_; 
v___x_2557_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__7));
v___x_2558_ = lean_unsigned_to_nat(6u);
v___x_2559_ = lean_unsigned_to_nat(95u);
v___x_2560_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__0));
v___x_2561_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_2562_ = l_mkPanicMessageWithDecl(v___x_2561_, v___x_2560_, v___x_2559_, v___x_2558_, v___x_2557_);
return v___x_2562_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4(lean_object* v_a_2563_, lean_object* v_as_2564_, size_t v_sz_2565_, size_t v_i_2566_, lean_object* v_b_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_, lean_object* v___y_2574_, lean_object* v___y_2575_, lean_object* v___y_2576_, lean_object* v___y_2577_){
_start:
{
uint8_t v___x_2579_; 
v___x_2579_ = lean_usize_dec_lt(v_i_2566_, v_sz_2565_);
if (v___x_2579_ == 0)
{
uint8_t v_tag_2580_; 
v_tag_2580_ = 0;
struct lean_results_1 _res = {v_b_2567_, v_tag_2580_};
return _res;
}
else
{
lean_object* v_snd_2581_; lean_object* v___x_2583_; uint8_t v_isShared_2584_; uint8_t v_isSharedCheck_2631_; 
v_snd_2581_ = lean_ctor_get(v_b_2567_, 1);
v_isSharedCheck_2631_ = !lean_is_exclusive(v_b_2567_);
if (v_isSharedCheck_2631_ == 0)
{
lean_object* v_unused_2632_; 
v_unused_2632_ = lean_ctor_get(v_b_2567_, 0);
lean_dec(v_unused_2632_);
v___x_2583_ = v_b_2567_;
v_isShared_2584_ = v_isSharedCheck_2631_;
goto v_resetjp_2582_;
}
else
{
lean_inc(v_snd_2581_);
lean_dec(v_b_2567_);
v___x_2583_ = lean_box(0);
v_isShared_2584_ = v_isSharedCheck_2631_;
goto v_resetjp_2582_;
}
v_resetjp_2582_:
{
lean_object* v___x_2585_; lean_object* v_a_2587_; lean_object* v___y_2599_; lean_object* v_a_2613_; 
v___x_2585_ = lean_box(0);
v_a_2613_ = lean_array_uget_borrowed(v_as_2564_, v_i_2566_);
if (lean_obj_tag(v_a_2613_) == 1)
{
lean_object* v_val_2614_; lean_object* v_p_2615_; uint8_t v___x_2616_; 
v_val_2614_ = lean_ctor_get(v_a_2613_, 0);
v_p_2615_ = lean_ctor_get(v_val_2614_, 0);
v___x_2616_ = l_Int_Internal_Linear_Poly_isSorted(v_p_2615_);
if (v___x_2616_ == 0)
{
lean_object* v___x_2617_; lean_object* v___x_2618_; 
v___x_2617_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__2);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_2617_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_, v___y_2575_, v___y_2576_, v___y_2577_);
v___x_2618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2618_, 0, _res.v0);
}
v___y_2599_ = v___x_2618_;
goto v___jp_2598_;
}
else
{
uint8_t v___x_2619_; 
v___x_2619_ = l_Int_Internal_Linear_Poly_checkCoeffs(v_p_2615_);
if (v___x_2619_ == 0)
{
lean_object* v___x_2620_; lean_object* v___x_2621_; 
v___x_2620_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__4);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_2620_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_, v___y_2575_, v___y_2576_, v___y_2577_);
v___x_2621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2621_, 0, _res.v0);
}
v___y_2599_ = v___x_2621_;
goto v___jp_2598_;
}
else
{
lean_object* v_elimStack_2622_; uint8_t v___x_2623_; 
v_elimStack_2622_ = lean_ctor_get(v_a_2563_, 11);
v___x_2623_ = l_List_elem___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__0(v_snd_2581_, v_elimStack_2622_);
if (v___x_2623_ == 0)
{
lean_object* v___x_2624_; lean_object* v___x_2625_; 
v___x_2624_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__6);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_2624_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_, v___y_2575_, v___y_2576_, v___y_2577_);
v___x_2625_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2625_, 0, _res.v0);
}
v___y_2599_ = v___x_2625_;
goto v___jp_2598_;
}
else
{
lean_object* v___x_2626_; lean_object* v___x_2627_; uint8_t v___x_2628_; 
v___x_2626_ = l_Int_Internal_Linear_Poly_coeff(v_p_2615_, v_snd_2581_);
v___x_2627_ = lean_obj_once(&l_Int_Internal_Linear_Poly_checkCoeffs___closed__0, &l_Int_Internal_Linear_Poly_checkCoeffs___closed__0_once, _init_l_Int_Internal_Linear_Poly_checkCoeffs___closed__0);
v___x_2628_ = lean_int_dec_eq(v___x_2626_, v___x_2627_);
lean_dec(v___x_2626_);
if (v___x_2628_ == 0)
{
goto v___jp_2595_;
}
else
{
lean_object* v___x_2629_; lean_object* v___x_2630_; 
v___x_2629_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__8);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_2629_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_, v___y_2573_, v___y_2574_, v___y_2575_, v___y_2576_, v___y_2577_);
v___x_2630_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2630_, 0, _res.v0);
}
v___y_2599_ = v___x_2630_;
goto v___jp_2598_;
}
}
}
}
}
else
{
goto v___jp_2595_;
}
v___jp_2586_:
{
lean_object* v___x_2589_; 
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 1, v_a_2587_);
lean_ctor_set(v___x_2583_, 0, v___x_2585_);
v___x_2589_ = v___x_2583_;
goto v_reusejp_2588_;
}
else
{
lean_object* v_reuseFailAlloc_2594_; 
v_reuseFailAlloc_2594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2594_, 0, v___x_2585_);
lean_ctor_set(v_reuseFailAlloc_2594_, 1, v_a_2587_);
v___x_2589_ = v_reuseFailAlloc_2594_;
goto v_reusejp_2588_;
}
v_reusejp_2588_:
{
size_t v___x_2590_; size_t v___x_2591_; 
v___x_2590_ = ((size_t)1ULL);
v___x_2591_ = lean_usize_add(v_i_2566_, v___x_2590_);
v_i_2566_ = v___x_2591_;
v_b_2567_ = v___x_2589_;
goto _start;
}
}
v___jp_2595_:
{
lean_object* v___x_2596_; lean_object* v___x_2597_; 
v___x_2596_ = lean_unsigned_to_nat(1u);
v___x_2597_ = lean_nat_add(v_snd_2581_, v___x_2596_);
lean_dec(v_snd_2581_);
v_a_2587_ = v___x_2597_;
goto v___jp_2586_;
}
v___jp_2598_:
{
if (lean_ptr_tag(v___y_2599_) == 0)
{
lean_object* v_a_2600_; lean_object* v___x_2602_; uint8_t v_isShared_2603_; uint8_t v_isSharedCheck_2610_; 
v_a_2600_ = lean_ctor_get(v___y_2599_, 0);
v_isSharedCheck_2610_ = !lean_is_exclusive(v___y_2599_);
if (v_isSharedCheck_2610_ == 0)
{
v___x_2602_ = v___y_2599_;
v_isShared_2603_ = v_isSharedCheck_2610_;
goto v_resetjp_2601_;
}
else
{
lean_inc(v_a_2600_);
lean_dec(v___y_2599_);
v___x_2602_ = lean_box(0);
v_isShared_2603_ = v_isSharedCheck_2610_;
goto v_resetjp_2601_;
}
v_resetjp_2601_:
{
if (lean_obj_tag(v_a_2600_) == 0)
{
lean_object* v___x_2605_; 
lean_del_object(v___x_2583_);
if (v_isShared_2603_ == 0)
{
lean_ctor_set_tag(v___x_2602_, 1);
v___x_2605_ = v___x_2602_;
goto v_reusejp_2604_;
}
else
{
lean_object* v_reuseFailAlloc_2608_; 
v_reuseFailAlloc_2608_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2608_, 0, v_a_2600_);
v___x_2605_ = v_reuseFailAlloc_2608_;
goto v_reusejp_2604_;
}
v_reusejp_2604_:
{
lean_object* v___x_2606_; uint8_t v_tag_2607_; 
v___x_2606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2606_, 0, v___x_2605_);
lean_ctor_set(v___x_2606_, 1, v_snd_2581_);
v_tag_2607_ = 0;
struct lean_results_1 _res = {v___x_2606_, v_tag_2607_};
return _res;
}
}
else
{
lean_object* v_a_2609_; 
lean_del_object(v___x_2602_);
lean_dec(v_snd_2581_);
v_a_2609_ = lean_ctor_get(v_a_2600_, 0);
lean_inc(v_a_2609_);
lean_dec_ref_known(v_a_2600_, 1);
v_a_2587_ = v_a_2609_;
goto v___jp_2586_;
}
}
}
else
{
lean_object* v_a_2611_; uint8_t v_tag_2612_; 
lean_del_object(v___x_2583_);
lean_dec(v_snd_2581_);
v_a_2611_ = lean_ctor_get(v___y_2599_, 0);
lean_inc(v_a_2611_);
lean_dec_ref_known(v___y_2599_, 1);
v_tag_2612_ = 1;
struct lean_results_1 _res = {v_a_2611_, v_tag_2612_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___boxed(lean_object* v_a_2633_, lean_object* v_as_2634_, lean_object* v_sz_2635_, lean_object* v_i_2636_, lean_object* v_b_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_, lean_object* v___y_2643_, lean_object* v___y_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_){
_start:
{
size_t v_sz_boxed_2649_; size_t v_i_boxed_2650_; lean_object* v_res_2651_; 
v_sz_boxed_2649_ = lean_unbox_usize(v_sz_2635_);
lean_dec(v_sz_2635_);
v_i_boxed_2650_ = lean_unbox_usize(v_i_2636_);
lean_dec(v_i_2636_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4(v_a_2633_, v_as_2634_, v_sz_boxed_2649_, v_i_boxed_2650_, v_b_2637_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_, v___y_2643_, v___y_2644_, v___y_2645_, v___y_2646_, v___y_2647_);
v_res_2651_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2651_, 0, _res.v0);
}
lean_dec(v___y_2647_);
lean_dec_ref(v___y_2646_);
lean_dec(v___y_2645_);
lean_dec_ref(v___y_2644_);
lean_dec(v___y_2643_);
lean_dec_ref(v___y_2642_);
lean_dec(v___y_2641_);
lean_dec_ref(v___y_2640_);
lean_dec(v___y_2639_);
lean_dec(v___y_2638_);
lean_dec_ref(v_as_2634_);
lean_dec_ref(v_a_2633_);
return v_res_2651_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3(lean_object* v_a_2652_, lean_object* v_as_2653_, size_t v_sz_2654_, size_t v_i_2655_, lean_object* v_b_2656_, lean_object* v___y_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_){
_start:
{
uint8_t v___x_2668_; 
v___x_2668_ = lean_usize_dec_lt(v_i_2655_, v_sz_2654_);
if (v___x_2668_ == 0)
{
uint8_t v_tag_2669_; 
v_tag_2669_ = 0;
struct lean_results_1 _res = {v_b_2656_, v_tag_2669_};
return _res;
}
else
{
lean_object* v_snd_2670_; lean_object* v___x_2672_; uint8_t v_isShared_2673_; uint8_t v_isSharedCheck_2720_; 
v_snd_2670_ = lean_ctor_get(v_b_2656_, 1);
v_isSharedCheck_2720_ = !lean_is_exclusive(v_b_2656_);
if (v_isSharedCheck_2720_ == 0)
{
lean_object* v_unused_2721_; 
v_unused_2721_ = lean_ctor_get(v_b_2656_, 0);
lean_dec(v_unused_2721_);
v___x_2672_ = v_b_2656_;
v_isShared_2673_ = v_isSharedCheck_2720_;
goto v_resetjp_2671_;
}
else
{
lean_inc(v_snd_2670_);
lean_dec(v_b_2656_);
v___x_2672_ = lean_box(0);
v_isShared_2673_ = v_isSharedCheck_2720_;
goto v_resetjp_2671_;
}
v_resetjp_2671_:
{
lean_object* v___x_2674_; lean_object* v_a_2676_; lean_object* v___y_2688_; lean_object* v_a_2702_; 
v___x_2674_ = lean_box(0);
v_a_2702_ = lean_array_uget_borrowed(v_as_2653_, v_i_2655_);
if (lean_obj_tag(v_a_2702_) == 1)
{
lean_object* v_val_2703_; lean_object* v_p_2704_; uint8_t v___x_2705_; 
v_val_2703_ = lean_ctor_get(v_a_2702_, 0);
v_p_2704_ = lean_ctor_get(v_val_2703_, 0);
v___x_2705_ = l_Int_Internal_Linear_Poly_isSorted(v_p_2704_);
if (v___x_2705_ == 0)
{
lean_object* v___x_2706_; lean_object* v___x_2707_; 
v___x_2706_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__2);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_2706_, v___y_2657_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_);
v___x_2707_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2707_, 0, _res.v0);
}
v___y_2688_ = v___x_2707_;
goto v___jp_2687_;
}
else
{
uint8_t v___x_2708_; 
v___x_2708_ = l_Int_Internal_Linear_Poly_checkCoeffs(v_p_2704_);
if (v___x_2708_ == 0)
{
lean_object* v___x_2709_; lean_object* v___x_2710_; 
v___x_2709_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__4);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_2709_, v___y_2657_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_);
v___x_2710_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2710_, 0, _res.v0);
}
v___y_2688_ = v___x_2710_;
goto v___jp_2687_;
}
else
{
lean_object* v_elimStack_2711_; uint8_t v___x_2712_; 
v_elimStack_2711_ = lean_ctor_get(v_a_2652_, 11);
v___x_2712_ = l_List_elem___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__0(v_snd_2670_, v_elimStack_2711_);
if (v___x_2712_ == 0)
{
lean_object* v___x_2713_; lean_object* v___x_2714_; 
v___x_2713_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__6);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_2713_, v___y_2657_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_);
v___x_2714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2714_, 0, _res.v0);
}
v___y_2688_ = v___x_2714_;
goto v___jp_2687_;
}
else
{
lean_object* v___x_2715_; lean_object* v___x_2716_; uint8_t v___x_2717_; 
v___x_2715_ = l_Int_Internal_Linear_Poly_coeff(v_p_2704_, v_snd_2670_);
v___x_2716_ = lean_obj_once(&l_Int_Internal_Linear_Poly_checkCoeffs___closed__0, &l_Int_Internal_Linear_Poly_checkCoeffs___closed__0_once, _init_l_Int_Internal_Linear_Poly_checkCoeffs___closed__0);
v___x_2717_ = lean_int_dec_eq(v___x_2715_, v___x_2716_);
lean_dec(v___x_2715_);
if (v___x_2717_ == 0)
{
goto v___jp_2684_;
}
else
{
lean_object* v___x_2718_; lean_object* v___x_2719_; 
v___x_2718_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__8);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_2718_, v___y_2657_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_);
v___x_2719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2719_, 0, _res.v0);
}
v___y_2688_ = v___x_2719_;
goto v___jp_2687_;
}
}
}
}
}
else
{
goto v___jp_2684_;
}
v___jp_2675_:
{
lean_object* v___x_2678_; 
if (v_isShared_2673_ == 0)
{
lean_ctor_set(v___x_2672_, 1, v_a_2676_);
lean_ctor_set(v___x_2672_, 0, v___x_2674_);
v___x_2678_ = v___x_2672_;
goto v_reusejp_2677_;
}
else
{
lean_object* v_reuseFailAlloc_2683_; 
v_reuseFailAlloc_2683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2683_, 0, v___x_2674_);
lean_ctor_set(v_reuseFailAlloc_2683_, 1, v_a_2676_);
v___x_2678_ = v_reuseFailAlloc_2683_;
goto v_reusejp_2677_;
}
v_reusejp_2677_:
{
size_t v___x_2679_; size_t v___x_2680_; 
v___x_2679_ = ((size_t)1ULL);
v___x_2680_ = lean_usize_add(v_i_2655_, v___x_2679_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4(v_a_2652_, v_as_2653_, v_sz_2654_, v___x_2680_, v___x_2678_, v___y_2657_, v___y_2658_, v___y_2659_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_);
}
}
v___jp_2684_:
{
lean_object* v___x_2685_; lean_object* v___x_2686_; 
v___x_2685_ = lean_unsigned_to_nat(1u);
v___x_2686_ = lean_nat_add(v_snd_2670_, v___x_2685_);
lean_dec(v_snd_2670_);
v_a_2676_ = v___x_2686_;
goto v___jp_2675_;
}
v___jp_2687_:
{
if (lean_ptr_tag(v___y_2688_) == 0)
{
lean_object* v_a_2689_; lean_object* v___x_2691_; uint8_t v_isShared_2692_; uint8_t v_isSharedCheck_2699_; 
v_a_2689_ = lean_ctor_get(v___y_2688_, 0);
v_isSharedCheck_2699_ = !lean_is_exclusive(v___y_2688_);
if (v_isSharedCheck_2699_ == 0)
{
v___x_2691_ = v___y_2688_;
v_isShared_2692_ = v_isSharedCheck_2699_;
goto v_resetjp_2690_;
}
else
{
lean_inc(v_a_2689_);
lean_dec(v___y_2688_);
v___x_2691_ = lean_box(0);
v_isShared_2692_ = v_isSharedCheck_2699_;
goto v_resetjp_2690_;
}
v_resetjp_2690_:
{
if (lean_obj_tag(v_a_2689_) == 0)
{
lean_object* v___x_2694_; 
lean_del_object(v___x_2672_);
if (v_isShared_2692_ == 0)
{
lean_ctor_set_tag(v___x_2691_, 1);
v___x_2694_ = v___x_2691_;
goto v_reusejp_2693_;
}
else
{
lean_object* v_reuseFailAlloc_2697_; 
v_reuseFailAlloc_2697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2697_, 0, v_a_2689_);
v___x_2694_ = v_reuseFailAlloc_2697_;
goto v_reusejp_2693_;
}
v_reusejp_2693_:
{
lean_object* v___x_2695_; uint8_t v_tag_2696_; 
v___x_2695_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2695_, 0, v___x_2694_);
lean_ctor_set(v___x_2695_, 1, v_snd_2670_);
v_tag_2696_ = 0;
struct lean_results_1 _res = {v___x_2695_, v_tag_2696_};
return _res;
}
}
else
{
lean_object* v_a_2698_; 
lean_del_object(v___x_2691_);
lean_dec(v_snd_2670_);
v_a_2698_ = lean_ctor_get(v_a_2689_, 0);
lean_inc(v_a_2698_);
lean_dec_ref_known(v_a_2689_, 1);
v_a_2676_ = v_a_2698_;
goto v___jp_2675_;
}
}
}
else
{
lean_object* v_a_2700_; uint8_t v_tag_2701_; 
lean_del_object(v___x_2672_);
lean_dec(v_snd_2670_);
v_a_2700_ = lean_ctor_get(v___y_2688_, 0);
lean_inc(v_a_2700_);
lean_dec_ref_known(v___y_2688_, 1);
v_tag_2701_ = 1;
struct lean_results_1 _res = {v_a_2700_, v_tag_2701_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3___boxed(lean_object* v_a_2722_, lean_object* v_as_2723_, lean_object* v_sz_2724_, lean_object* v_i_2725_, lean_object* v_b_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_, lean_object* v___y_2736_, lean_object* v___y_2737_){
_start:
{
size_t v_sz_boxed_2738_; size_t v_i_boxed_2739_; lean_object* v_res_2740_; 
v_sz_boxed_2738_ = lean_unbox_usize(v_sz_2724_);
lean_dec(v_sz_2724_);
v_i_boxed_2739_ = lean_unbox_usize(v_i_2725_);
lean_dec(v_i_2725_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3(v_a_2722_, v_as_2723_, v_sz_boxed_2738_, v_i_boxed_2739_, v_b_2726_, v___y_2727_, v___y_2728_, v___y_2729_, v___y_2730_, v___y_2731_, v___y_2732_, v___y_2733_, v___y_2734_, v___y_2735_, v___y_2736_);
v_res_2740_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2740_, 0, _res.v0);
}
lean_dec(v___y_2736_);
lean_dec_ref(v___y_2735_);
lean_dec(v___y_2734_);
lean_dec_ref(v___y_2733_);
lean_dec(v___y_2732_);
lean_dec_ref(v___y_2731_);
lean_dec(v___y_2730_);
lean_dec_ref(v___y_2729_);
lean_dec(v___y_2728_);
lean_dec(v___y_2727_);
lean_dec_ref(v_as_2723_);
lean_dec_ref(v_a_2722_);
return v_res_2740_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1(lean_object* v_init_2741_, lean_object* v_a_2742_, lean_object* v_n_2743_, lean_object* v_b_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_, lean_object* v___y_2747_, lean_object* v___y_2748_, lean_object* v___y_2749_, lean_object* v___y_2750_, lean_object* v___y_2751_, lean_object* v___y_2752_, lean_object* v___y_2753_, lean_object* v___y_2754_){
_start:
{
if (lean_ptr_tag(v_n_2743_) == 0)
{
lean_object* v_cs_2756_; lean_object* v___x_2757_; lean_object* v___x_2758_; size_t v_sz_2759_; size_t v___x_2760_; lean_object* v___y_2761_; uint8_t v___y_2762_; 
v_cs_2756_ = lean_ctor_get(v_n_2743_, 0);
v___x_2757_ = lean_box(0);
v___x_2758_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2758_, 0, v___x_2757_);
lean_ctor_set(v___x_2758_, 1, v_b_2744_);
v_sz_2759_ = lean_array_size(v_cs_2756_);
v___x_2760_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__2(v_init_2741_, v_a_2742_, v_cs_2756_, v_sz_2759_, v___x_2760_, v___x_2758_, v___y_2745_, v___y_2746_, v___y_2747_, v___y_2748_, v___y_2749_, v___y_2750_, v___y_2751_, v___y_2752_, v___y_2753_, v___y_2754_);
v___y_2761_ = _res.v0;
v___y_2762_ = _res.v1;
}
if (v___y_2762_ == 0)
{
lean_object* v_fst_2763_; 
v_fst_2763_ = lean_ctor_get(v___y_2761_, 0);
if (!lean_is_scalar(v_fst_2763_))
{
lean_object* v_val_2767_; uint8_t v_tag_2768_; 
lean_inc_ref(v_fst_2763_);
lean_dec(v___y_2761_);
v_val_2767_ = lean_ctor_get(v_fst_2763_, 0);
lean_inc(v_val_2767_);
lean_dec_ref_known(v_fst_2763_, 1);
v_tag_2768_ = 0;
struct lean_results_1 _res = {v_val_2767_, v_tag_2768_};
return _res;
}
else
{
lean_object* v_snd_2764_; lean_object* v___x_2765_; uint8_t v_tag_2766_; 
v_snd_2764_ = lean_ctor_get(v___y_2761_, 1);
lean_inc(v_snd_2764_);
lean_dec(v___y_2761_);
v___x_2765_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2765_, 0, v_snd_2764_);
v_tag_2766_ = 0;
struct lean_results_1 _res = {v___x_2765_, v_tag_2766_};
return _res;
}
}
else
{
uint8_t v_tag_2769_; 
v_tag_2769_ = 1;
struct lean_results_1 _res = {v___y_2761_, v_tag_2769_};
return _res;
}
}
else
{
lean_object* v_vs_2770_; lean_object* v___x_2771_; lean_object* v___x_2772_; size_t v_sz_2773_; size_t v___x_2774_; lean_object* v___y_2775_; uint8_t v___y_2776_; 
v_vs_2770_ = lean_ctor_get(v_n_2743_, 0);
v___x_2771_ = lean_box(0);
v___x_2772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2772_, 0, v___x_2771_);
lean_ctor_set(v___x_2772_, 1, v_b_2744_);
v_sz_2773_ = lean_array_size(v_vs_2770_);
v___x_2774_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3(v_a_2742_, v_vs_2770_, v_sz_2773_, v___x_2774_, v___x_2772_, v___y_2745_, v___y_2746_, v___y_2747_, v___y_2748_, v___y_2749_, v___y_2750_, v___y_2751_, v___y_2752_, v___y_2753_, v___y_2754_);
v___y_2775_ = _res.v0;
v___y_2776_ = _res.v1;
}
if (v___y_2776_ == 0)
{
lean_object* v_fst_2777_; 
v_fst_2777_ = lean_ctor_get(v___y_2775_, 0);
if (!lean_is_scalar(v_fst_2777_))
{
lean_object* v_val_2781_; uint8_t v_tag_2782_; 
lean_inc_ref(v_fst_2777_);
lean_dec(v___y_2775_);
v_val_2781_ = lean_ctor_get(v_fst_2777_, 0);
lean_inc(v_val_2781_);
lean_dec_ref_known(v_fst_2777_, 1);
v_tag_2782_ = 0;
struct lean_results_1 _res = {v_val_2781_, v_tag_2782_};
return _res;
}
else
{
lean_object* v_snd_2778_; lean_object* v___x_2779_; uint8_t v_tag_2780_; 
v_snd_2778_ = lean_ctor_get(v___y_2775_, 1);
lean_inc(v_snd_2778_);
lean_dec(v___y_2775_);
v___x_2779_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2779_, 0, v_snd_2778_);
v_tag_2780_ = 0;
struct lean_results_1 _res = {v___x_2779_, v_tag_2780_};
return _res;
}
}
else
{
uint8_t v_tag_2783_; 
v_tag_2783_ = 1;
struct lean_results_1 _res = {v___y_2775_, v_tag_2783_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__2(lean_object* v_init_2784_, lean_object* v_a_2785_, lean_object* v_as_2786_, size_t v_sz_2787_, size_t v_i_2788_, lean_object* v_b_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_, lean_object* v___y_2796_, lean_object* v___y_2797_, lean_object* v___y_2798_, lean_object* v___y_2799_){
_start:
{
uint8_t v___x_2801_; 
v___x_2801_ = lean_usize_dec_lt(v_i_2788_, v_sz_2787_);
if (v___x_2801_ == 0)
{
uint8_t v_tag_2802_; 
v_tag_2802_ = 0;
struct lean_results_1 _res = {v_b_2789_, v_tag_2802_};
return _res;
}
else
{
lean_object* v_snd_2803_; lean_object* v___x_2805_; uint8_t v_isShared_2806_; uint8_t v_isSharedCheck_2825_; 
v_snd_2803_ = lean_ctor_get(v_b_2789_, 1);
v_isSharedCheck_2825_ = !lean_is_exclusive(v_b_2789_);
if (v_isSharedCheck_2825_ == 0)
{
lean_object* v_unused_2826_; 
v_unused_2826_ = lean_ctor_get(v_b_2789_, 0);
lean_dec(v_unused_2826_);
v___x_2805_ = v_b_2789_;
v_isShared_2806_ = v_isSharedCheck_2825_;
goto v_resetjp_2804_;
}
else
{
lean_inc(v_snd_2803_);
lean_dec(v_b_2789_);
v___x_2805_ = lean_box(0);
v_isShared_2806_ = v_isSharedCheck_2825_;
goto v_resetjp_2804_;
}
v_resetjp_2804_:
{
lean_object* v___x_2807_; lean_object* v_a_2808_; lean_object* v___y_2809_; uint8_t v___y_2810_; 
v___x_2807_ = lean_box(0);
v_a_2808_ = lean_array_uget_borrowed(v_as_2786_, v_i_2788_);
lean_inc(v_snd_2803_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1(v_init_2784_, v_a_2785_, v_a_2808_, v_snd_2803_, v___y_2790_, v___y_2791_, v___y_2792_, v___y_2793_, v___y_2794_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_, v___y_2799_);
v___y_2809_ = _res.v0;
v___y_2810_ = _res.v1;
}
if (v___y_2810_ == 0)
{
if (lean_obj_tag(v___y_2809_) == 0)
{
lean_object* v___x_2811_; lean_object* v___x_2813_; 
v___x_2811_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2811_, 0, v___y_2809_);
if (v_isShared_2806_ == 0)
{
lean_ctor_set(v___x_2805_, 0, v___x_2811_);
v___x_2813_ = v___x_2805_;
goto v_reusejp_2812_;
}
else
{
lean_object* v_reuseFailAlloc_2815_; 
v_reuseFailAlloc_2815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2815_, 0, v___x_2811_);
lean_ctor_set(v_reuseFailAlloc_2815_, 1, v_snd_2803_);
v___x_2813_ = v_reuseFailAlloc_2815_;
goto v_reusejp_2812_;
}
v_reusejp_2812_:
{
uint8_t v_tag_2814_; 
v_tag_2814_ = 0;
struct lean_results_1 _res = {v___x_2813_, v_tag_2814_};
return _res;
}
}
else
{
lean_object* v_a_2816_; lean_object* v___x_2818_; 
lean_dec(v_snd_2803_);
v_a_2816_ = lean_ctor_get(v___y_2809_, 0);
lean_inc(v_a_2816_);
lean_dec_ref_known(v___y_2809_, 1);
if (v_isShared_2806_ == 0)
{
lean_ctor_set(v___x_2805_, 1, v_a_2816_);
lean_ctor_set(v___x_2805_, 0, v___x_2807_);
v___x_2818_ = v___x_2805_;
goto v_reusejp_2817_;
}
else
{
lean_object* v_reuseFailAlloc_2823_; 
v_reuseFailAlloc_2823_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2823_, 0, v___x_2807_);
lean_ctor_set(v_reuseFailAlloc_2823_, 1, v_a_2816_);
v___x_2818_ = v_reuseFailAlloc_2823_;
goto v_reusejp_2817_;
}
v_reusejp_2817_:
{
size_t v___x_2819_; size_t v___x_2820_; 
v___x_2819_ = ((size_t)1ULL);
v___x_2820_ = lean_usize_add(v_i_2788_, v___x_2819_);
v_i_2788_ = v___x_2820_;
v_b_2789_ = v___x_2818_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2824_; 
lean_del_object(v___x_2805_);
lean_dec(v_snd_2803_);
v_tag_2824_ = 1;
struct lean_results_1 _res = {v___y_2809_, v_tag_2824_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__2___boxed(lean_object** _args){
lean_object* v_init_2827_ = _args[0];
lean_object* v_a_2828_ = _args[1];
lean_object* v_as_2829_ = _args[2];
lean_object* v_sz_2830_ = _args[3];
lean_object* v_i_2831_ = _args[4];
lean_object* v_b_2832_ = _args[5];
lean_object* v___y_2833_ = _args[6];
lean_object* v___y_2834_ = _args[7];
lean_object* v___y_2835_ = _args[8];
lean_object* v___y_2836_ = _args[9];
lean_object* v___y_2837_ = _args[10];
lean_object* v___y_2838_ = _args[11];
lean_object* v___y_2839_ = _args[12];
lean_object* v___y_2840_ = _args[13];
lean_object* v___y_2841_ = _args[14];
lean_object* v___y_2842_ = _args[15];
lean_object* v___y_2843_ = _args[16];
_start:
{
size_t v_sz_boxed_2844_; size_t v_i_boxed_2845_; lean_object* v_res_2846_; 
v_sz_boxed_2844_ = lean_unbox_usize(v_sz_2830_);
lean_dec(v_sz_2830_);
v_i_boxed_2845_ = lean_unbox_usize(v_i_2831_);
lean_dec(v_i_2831_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__2(v_init_2827_, v_a_2828_, v_as_2829_, v_sz_boxed_2844_, v_i_boxed_2845_, v_b_2832_, v___y_2833_, v___y_2834_, v___y_2835_, v___y_2836_, v___y_2837_, v___y_2838_, v___y_2839_, v___y_2840_, v___y_2841_, v___y_2842_);
v_res_2846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2846_, 0, _res.v0);
}
lean_dec(v___y_2842_);
lean_dec_ref(v___y_2841_);
lean_dec(v___y_2840_);
lean_dec_ref(v___y_2839_);
lean_dec(v___y_2838_);
lean_dec_ref(v___y_2837_);
lean_dec(v___y_2836_);
lean_dec_ref(v___y_2835_);
lean_dec(v___y_2834_);
lean_dec(v___y_2833_);
lean_dec_ref(v_as_2829_);
lean_dec_ref(v_a_2828_);
lean_dec(v_init_2827_);
return v_res_2846_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1___boxed(lean_object* v_init_2847_, lean_object* v_a_2848_, lean_object* v_n_2849_, lean_object* v_b_2850_, lean_object* v___y_2851_, lean_object* v___y_2852_, lean_object* v___y_2853_, lean_object* v___y_2854_, lean_object* v___y_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_){
_start:
{
lean_object* v_res_2862_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1(v_init_2847_, v_a_2848_, v_n_2849_, v_b_2850_, v___y_2851_, v___y_2852_, v___y_2853_, v___y_2854_, v___y_2855_, v___y_2856_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_);
v_res_2862_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2862_, 0, _res.v0);
}
lean_dec(v___y_2860_);
lean_dec_ref(v___y_2859_);
lean_dec(v___y_2858_);
lean_dec_ref(v___y_2857_);
lean_dec(v___y_2856_);
lean_dec_ref(v___y_2855_);
lean_dec(v___y_2854_);
lean_dec_ref(v___y_2853_);
lean_dec(v___y_2852_);
lean_dec(v___y_2851_);
lean_dec_ref(v_n_2849_);
lean_dec_ref(v_a_2848_);
lean_dec(v_init_2847_);
return v_res_2862_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__2_spec__5(lean_object* v_a_2863_, lean_object* v_as_2864_, size_t v_sz_2865_, size_t v_i_2866_, lean_object* v_b_2867_, lean_object* v___y_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_){
_start:
{
uint8_t v___x_2879_; 
v___x_2879_ = lean_usize_dec_lt(v_i_2866_, v_sz_2865_);
if (v___x_2879_ == 0)
{
uint8_t v_tag_2880_; 
v_tag_2880_ = 0;
struct lean_results_1 _res = {v_b_2867_, v_tag_2880_};
return _res;
}
else
{
lean_object* v_snd_2881_; lean_object* v___x_2883_; uint8_t v_isShared_2884_; uint8_t v_isSharedCheck_2932_; 
v_snd_2881_ = lean_ctor_get(v_b_2867_, 1);
v_isSharedCheck_2932_ = !lean_is_exclusive(v_b_2867_);
if (v_isSharedCheck_2932_ == 0)
{
lean_object* v_unused_2933_; 
v_unused_2933_ = lean_ctor_get(v_b_2867_, 0);
lean_dec(v_unused_2933_);
v___x_2883_ = v_b_2867_;
v_isShared_2884_ = v_isSharedCheck_2932_;
goto v_resetjp_2882_;
}
else
{
lean_inc(v_snd_2881_);
lean_dec(v_b_2867_);
v___x_2883_ = lean_box(0);
v_isShared_2884_ = v_isSharedCheck_2932_;
goto v_resetjp_2882_;
}
v_resetjp_2882_:
{
lean_object* v___x_2885_; lean_object* v_a_2887_; lean_object* v___y_2899_; lean_object* v_a_2914_; 
v___x_2885_ = lean_box(0);
v_a_2914_ = lean_array_uget_borrowed(v_as_2864_, v_i_2866_);
if (lean_obj_tag(v_a_2914_) == 1)
{
lean_object* v_val_2915_; lean_object* v_p_2916_; uint8_t v___x_2917_; 
v_val_2915_ = lean_ctor_get(v_a_2914_, 0);
v_p_2916_ = lean_ctor_get(v_val_2915_, 0);
v___x_2917_ = l_Int_Internal_Linear_Poly_isSorted(v_p_2916_);
if (v___x_2917_ == 0)
{
lean_object* v___x_2918_; lean_object* v___x_2919_; 
v___x_2918_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__2);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_2918_, v___y_2868_, v___y_2869_, v___y_2870_, v___y_2871_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_, v___y_2877_);
v___x_2919_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2919_, 0, _res.v0);
}
v___y_2899_ = v___x_2919_;
goto v___jp_2898_;
}
else
{
uint8_t v___x_2920_; 
v___x_2920_ = l_Int_Internal_Linear_Poly_checkCoeffs(v_p_2916_);
if (v___x_2920_ == 0)
{
lean_object* v___x_2921_; lean_object* v___x_2922_; 
v___x_2921_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__4);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_2921_, v___y_2868_, v___y_2869_, v___y_2870_, v___y_2871_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_, v___y_2877_);
v___x_2922_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2922_, 0, _res.v0);
}
v___y_2899_ = v___x_2922_;
goto v___jp_2898_;
}
else
{
lean_object* v_elimStack_2923_; uint8_t v___x_2924_; 
v_elimStack_2923_ = lean_ctor_get(v_a_2863_, 11);
v___x_2924_ = l_List_elem___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__0(v_snd_2881_, v_elimStack_2923_);
if (v___x_2924_ == 0)
{
lean_object* v___x_2925_; lean_object* v___x_2926_; 
v___x_2925_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__6);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_2925_, v___y_2868_, v___y_2869_, v___y_2870_, v___y_2871_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_, v___y_2877_);
v___x_2926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2926_, 0, _res.v0);
}
v___y_2899_ = v___x_2926_;
goto v___jp_2898_;
}
else
{
lean_object* v___x_2927_; lean_object* v___x_2928_; uint8_t v___x_2929_; 
v___x_2927_ = l_Int_Internal_Linear_Poly_coeff(v_p_2916_, v_snd_2881_);
v___x_2928_ = lean_obj_once(&l_Int_Internal_Linear_Poly_checkCoeffs___closed__0, &l_Int_Internal_Linear_Poly_checkCoeffs___closed__0_once, _init_l_Int_Internal_Linear_Poly_checkCoeffs___closed__0);
v___x_2929_ = lean_int_dec_eq(v___x_2927_, v___x_2928_);
lean_dec(v___x_2927_);
if (v___x_2929_ == 0)
{
goto v___jp_2895_;
}
else
{
lean_object* v___x_2930_; lean_object* v___x_2931_; 
v___x_2930_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__8);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_2930_, v___y_2868_, v___y_2869_, v___y_2870_, v___y_2871_, v___y_2872_, v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_, v___y_2877_);
v___x_2931_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2931_, 0, _res.v0);
}
v___y_2899_ = v___x_2931_;
goto v___jp_2898_;
}
}
}
}
}
else
{
goto v___jp_2895_;
}
v___jp_2886_:
{
lean_object* v___x_2889_; 
if (v_isShared_2884_ == 0)
{
lean_ctor_set(v___x_2883_, 1, v_a_2887_);
lean_ctor_set(v___x_2883_, 0, v___x_2885_);
v___x_2889_ = v___x_2883_;
goto v_reusejp_2888_;
}
else
{
lean_object* v_reuseFailAlloc_2894_; 
v_reuseFailAlloc_2894_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2894_, 0, v___x_2885_);
lean_ctor_set(v_reuseFailAlloc_2894_, 1, v_a_2887_);
v___x_2889_ = v_reuseFailAlloc_2894_;
goto v_reusejp_2888_;
}
v_reusejp_2888_:
{
size_t v___x_2890_; size_t v___x_2891_; 
v___x_2890_ = ((size_t)1ULL);
v___x_2891_ = lean_usize_add(v_i_2866_, v___x_2890_);
v_i_2866_ = v___x_2891_;
v_b_2867_ = v___x_2889_;
goto _start;
}
}
v___jp_2895_:
{
lean_object* v___x_2896_; lean_object* v___x_2897_; 
v___x_2896_ = lean_unsigned_to_nat(1u);
v___x_2897_ = lean_nat_add(v_snd_2881_, v___x_2896_);
lean_dec(v_snd_2881_);
v_a_2887_ = v___x_2897_;
goto v___jp_2886_;
}
v___jp_2898_:
{
if (lean_ptr_tag(v___y_2899_) == 0)
{
lean_object* v_a_2900_; 
v_a_2900_ = lean_ctor_get(v___y_2899_, 0);
lean_inc(v_a_2900_);
lean_dec_ref_known(v___y_2899_, 1);
if (lean_obj_tag(v_a_2900_) == 0)
{
lean_object* v_a_2901_; lean_object* v___x_2903_; uint8_t v_isShared_2904_; uint8_t v_isSharedCheck_2910_; 
lean_del_object(v___x_2883_);
v_a_2901_ = lean_ctor_get(v_a_2900_, 0);
v_isSharedCheck_2910_ = !lean_is_exclusive(v_a_2900_);
if (v_isSharedCheck_2910_ == 0)
{
v___x_2903_ = v_a_2900_;
v_isShared_2904_ = v_isSharedCheck_2910_;
goto v_resetjp_2902_;
}
else
{
lean_inc(v_a_2901_);
lean_dec(v_a_2900_);
v___x_2903_ = lean_box(0);
v_isShared_2904_ = v_isSharedCheck_2910_;
goto v_resetjp_2902_;
}
v_resetjp_2902_:
{
lean_object* v___x_2906_; 
if (v_isShared_2904_ == 0)
{
lean_ctor_set_tag(v___x_2903_, 1);
v___x_2906_ = v___x_2903_;
goto v_reusejp_2905_;
}
else
{
lean_object* v_reuseFailAlloc_2909_; 
v_reuseFailAlloc_2909_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2909_, 0, v_a_2901_);
v___x_2906_ = v_reuseFailAlloc_2909_;
goto v_reusejp_2905_;
}
v_reusejp_2905_:
{
lean_object* v___x_2907_; uint8_t v_tag_2908_; 
v___x_2907_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2907_, 0, v___x_2906_);
lean_ctor_set(v___x_2907_, 1, v_snd_2881_);
v_tag_2908_ = 0;
struct lean_results_1 _res = {v___x_2907_, v_tag_2908_};
return _res;
}
}
}
else
{
lean_object* v_a_2911_; 
lean_dec(v_snd_2881_);
v_a_2911_ = lean_ctor_get(v_a_2900_, 0);
lean_inc(v_a_2911_);
lean_dec_ref_known(v_a_2900_, 1);
v_a_2887_ = v_a_2911_;
goto v___jp_2886_;
}
}
else
{
lean_object* v_a_2912_; uint8_t v_tag_2913_; 
lean_del_object(v___x_2883_);
lean_dec(v_snd_2881_);
v_a_2912_ = lean_ctor_get(v___y_2899_, 0);
lean_inc(v_a_2912_);
lean_dec_ref_known(v___y_2899_, 1);
v_tag_2913_ = 1;
struct lean_results_1 _res = {v_a_2912_, v_tag_2913_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__2_spec__5___boxed(lean_object* v_a_2934_, lean_object* v_as_2935_, lean_object* v_sz_2936_, lean_object* v_i_2937_, lean_object* v_b_2938_, lean_object* v___y_2939_, lean_object* v___y_2940_, lean_object* v___y_2941_, lean_object* v___y_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_){
_start:
{
size_t v_sz_boxed_2950_; size_t v_i_boxed_2951_; lean_object* v_res_2952_; 
v_sz_boxed_2950_ = lean_unbox_usize(v_sz_2936_);
lean_dec(v_sz_2936_);
v_i_boxed_2951_ = lean_unbox_usize(v_i_2937_);
lean_dec(v_i_2937_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__2_spec__5(v_a_2934_, v_as_2935_, v_sz_boxed_2950_, v_i_boxed_2951_, v_b_2938_, v___y_2939_, v___y_2940_, v___y_2941_, v___y_2942_, v___y_2943_, v___y_2944_, v___y_2945_, v___y_2946_, v___y_2947_, v___y_2948_);
v_res_2952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2952_, 0, _res.v0);
}
lean_dec(v___y_2948_);
lean_dec_ref(v___y_2947_);
lean_dec(v___y_2946_);
lean_dec_ref(v___y_2945_);
lean_dec(v___y_2944_);
lean_dec_ref(v___y_2943_);
lean_dec(v___y_2942_);
lean_dec_ref(v___y_2941_);
lean_dec(v___y_2940_);
lean_dec(v___y_2939_);
lean_dec_ref(v_as_2935_);
lean_dec_ref(v_a_2934_);
return v_res_2952_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__2(lean_object* v_a_2953_, lean_object* v_as_2954_, size_t v_sz_2955_, size_t v_i_2956_, lean_object* v_b_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_, lean_object* v___y_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_, lean_object* v___y_2966_, lean_object* v___y_2967_){
_start:
{
uint8_t v___x_2969_; 
v___x_2969_ = lean_usize_dec_lt(v_i_2956_, v_sz_2955_);
if (v___x_2969_ == 0)
{
uint8_t v_tag_2970_; 
v_tag_2970_ = 0;
struct lean_results_1 _res = {v_b_2957_, v_tag_2970_};
return _res;
}
else
{
lean_object* v_snd_2971_; lean_object* v___x_2973_; uint8_t v_isShared_2974_; uint8_t v_isSharedCheck_3022_; 
v_snd_2971_ = lean_ctor_get(v_b_2957_, 1);
v_isSharedCheck_3022_ = !lean_is_exclusive(v_b_2957_);
if (v_isSharedCheck_3022_ == 0)
{
lean_object* v_unused_3023_; 
v_unused_3023_ = lean_ctor_get(v_b_2957_, 0);
lean_dec(v_unused_3023_);
v___x_2973_ = v_b_2957_;
v_isShared_2974_ = v_isSharedCheck_3022_;
goto v_resetjp_2972_;
}
else
{
lean_inc(v_snd_2971_);
lean_dec(v_b_2957_);
v___x_2973_ = lean_box(0);
v_isShared_2974_ = v_isSharedCheck_3022_;
goto v_resetjp_2972_;
}
v_resetjp_2972_:
{
lean_object* v___x_2975_; lean_object* v_a_2977_; lean_object* v___y_2989_; lean_object* v_a_3004_; 
v___x_2975_ = lean_box(0);
v_a_3004_ = lean_array_uget_borrowed(v_as_2954_, v_i_2956_);
if (lean_obj_tag(v_a_3004_) == 1)
{
lean_object* v_val_3005_; lean_object* v_p_3006_; uint8_t v___x_3007_; 
v_val_3005_ = lean_ctor_get(v_a_3004_, 0);
v_p_3006_ = lean_ctor_get(v_val_3005_, 0);
v___x_3007_ = l_Int_Internal_Linear_Poly_isSorted(v_p_3006_);
if (v___x_3007_ == 0)
{
lean_object* v___x_3008_; lean_object* v___x_3009_; 
v___x_3008_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__2);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_3008_, v___y_2958_, v___y_2959_, v___y_2960_, v___y_2961_, v___y_2962_, v___y_2963_, v___y_2964_, v___y_2965_, v___y_2966_, v___y_2967_);
v___x_3009_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3009_, 0, _res.v0);
}
v___y_2989_ = v___x_3009_;
goto v___jp_2988_;
}
else
{
uint8_t v___x_3010_; 
v___x_3010_ = l_Int_Internal_Linear_Poly_checkCoeffs(v_p_3006_);
if (v___x_3010_ == 0)
{
lean_object* v___x_3011_; lean_object* v___x_3012_; 
v___x_3011_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__4);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_3011_, v___y_2958_, v___y_2959_, v___y_2960_, v___y_2961_, v___y_2962_, v___y_2963_, v___y_2964_, v___y_2965_, v___y_2966_, v___y_2967_);
v___x_3012_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3012_, 0, _res.v0);
}
v___y_2989_ = v___x_3012_;
goto v___jp_2988_;
}
else
{
lean_object* v_elimStack_3013_; uint8_t v___x_3014_; 
v_elimStack_3013_ = lean_ctor_get(v_a_2953_, 11);
v___x_3014_ = l_List_elem___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__0(v_snd_2971_, v_elimStack_3013_);
if (v___x_3014_ == 0)
{
lean_object* v___x_3015_; lean_object* v___x_3016_; 
v___x_3015_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__6);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_3015_, v___y_2958_, v___y_2959_, v___y_2960_, v___y_2961_, v___y_2962_, v___y_2963_, v___y_2964_, v___y_2965_, v___y_2966_, v___y_2967_);
v___x_3016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3016_, 0, _res.v0);
}
v___y_2989_ = v___x_3016_;
goto v___jp_2988_;
}
else
{
lean_object* v___x_3017_; lean_object* v___x_3018_; uint8_t v___x_3019_; 
v___x_3017_ = l_Int_Internal_Linear_Poly_coeff(v_p_3006_, v_snd_2971_);
v___x_3018_ = lean_obj_once(&l_Int_Internal_Linear_Poly_checkCoeffs___closed__0, &l_Int_Internal_Linear_Poly_checkCoeffs___closed__0_once, _init_l_Int_Internal_Linear_Poly_checkCoeffs___closed__0);
v___x_3019_ = lean_int_dec_eq(v___x_3017_, v___x_3018_);
lean_dec(v___x_3017_);
if (v___x_3019_ == 0)
{
goto v___jp_2985_;
}
else
{
lean_object* v___x_3020_; lean_object* v___x_3021_; 
v___x_3020_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__8, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__8);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkDvds_spec__0(v___x_3020_, v___y_2958_, v___y_2959_, v___y_2960_, v___y_2961_, v___y_2962_, v___y_2963_, v___y_2964_, v___y_2965_, v___y_2966_, v___y_2967_);
v___x_3021_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_3021_, 0, _res.v0);
}
v___y_2989_ = v___x_3021_;
goto v___jp_2988_;
}
}
}
}
}
else
{
goto v___jp_2985_;
}
v___jp_2976_:
{
lean_object* v___x_2979_; 
if (v_isShared_2974_ == 0)
{
lean_ctor_set(v___x_2973_, 1, v_a_2977_);
lean_ctor_set(v___x_2973_, 0, v___x_2975_);
v___x_2979_ = v___x_2973_;
goto v_reusejp_2978_;
}
else
{
lean_object* v_reuseFailAlloc_2984_; 
v_reuseFailAlloc_2984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2984_, 0, v___x_2975_);
lean_ctor_set(v_reuseFailAlloc_2984_, 1, v_a_2977_);
v___x_2979_ = v_reuseFailAlloc_2984_;
goto v_reusejp_2978_;
}
v_reusejp_2978_:
{
size_t v___x_2980_; size_t v___x_2981_; 
v___x_2980_ = ((size_t)1ULL);
v___x_2981_ = lean_usize_add(v_i_2956_, v___x_2980_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__2_spec__5(v_a_2953_, v_as_2954_, v_sz_2955_, v___x_2981_, v___x_2979_, v___y_2958_, v___y_2959_, v___y_2960_, v___y_2961_, v___y_2962_, v___y_2963_, v___y_2964_, v___y_2965_, v___y_2966_, v___y_2967_);
}
}
v___jp_2985_:
{
lean_object* v___x_2986_; lean_object* v___x_2987_; 
v___x_2986_ = lean_unsigned_to_nat(1u);
v___x_2987_ = lean_nat_add(v_snd_2971_, v___x_2986_);
lean_dec(v_snd_2971_);
v_a_2977_ = v___x_2987_;
goto v___jp_2976_;
}
v___jp_2988_:
{
if (lean_ptr_tag(v___y_2989_) == 0)
{
lean_object* v_a_2990_; 
v_a_2990_ = lean_ctor_get(v___y_2989_, 0);
lean_inc(v_a_2990_);
lean_dec_ref_known(v___y_2989_, 1);
if (lean_obj_tag(v_a_2990_) == 0)
{
lean_object* v_a_2991_; lean_object* v___x_2993_; uint8_t v_isShared_2994_; uint8_t v_isSharedCheck_3000_; 
lean_del_object(v___x_2973_);
v_a_2991_ = lean_ctor_get(v_a_2990_, 0);
v_isSharedCheck_3000_ = !lean_is_exclusive(v_a_2990_);
if (v_isSharedCheck_3000_ == 0)
{
v___x_2993_ = v_a_2990_;
v_isShared_2994_ = v_isSharedCheck_3000_;
goto v_resetjp_2992_;
}
else
{
lean_inc(v_a_2991_);
lean_dec(v_a_2990_);
v___x_2993_ = lean_box(0);
v_isShared_2994_ = v_isSharedCheck_3000_;
goto v_resetjp_2992_;
}
v_resetjp_2992_:
{
lean_object* v___x_2996_; 
if (v_isShared_2994_ == 0)
{
lean_ctor_set_tag(v___x_2993_, 1);
v___x_2996_ = v___x_2993_;
goto v_reusejp_2995_;
}
else
{
lean_object* v_reuseFailAlloc_2999_; 
v_reuseFailAlloc_2999_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2999_, 0, v_a_2991_);
v___x_2996_ = v_reuseFailAlloc_2999_;
goto v_reusejp_2995_;
}
v_reusejp_2995_:
{
lean_object* v___x_2997_; uint8_t v_tag_2998_; 
v___x_2997_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2997_, 0, v___x_2996_);
lean_ctor_set(v___x_2997_, 1, v_snd_2971_);
v_tag_2998_ = 0;
struct lean_results_1 _res = {v___x_2997_, v_tag_2998_};
return _res;
}
}
}
else
{
lean_object* v_a_3001_; 
lean_dec(v_snd_2971_);
v_a_3001_ = lean_ctor_get(v_a_2990_, 0);
lean_inc(v_a_3001_);
lean_dec_ref_known(v_a_2990_, 1);
v_a_2977_ = v_a_3001_;
goto v___jp_2976_;
}
}
else
{
lean_object* v_a_3002_; uint8_t v_tag_3003_; 
lean_del_object(v___x_2973_);
lean_dec(v_snd_2971_);
v_a_3002_ = lean_ctor_get(v___y_2989_, 0);
lean_inc(v_a_3002_);
lean_dec_ref_known(v___y_2989_, 1);
v_tag_3003_ = 1;
struct lean_results_1 _res = {v_a_3002_, v_tag_3003_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__2___boxed(lean_object* v_a_3024_, lean_object* v_as_3025_, lean_object* v_sz_3026_, lean_object* v_i_3027_, lean_object* v_b_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_, lean_object* v___y_3036_, lean_object* v___y_3037_, lean_object* v___y_3038_, lean_object* v___y_3039_){
_start:
{
size_t v_sz_boxed_3040_; size_t v_i_boxed_3041_; lean_object* v_res_3042_; 
v_sz_boxed_3040_ = lean_unbox_usize(v_sz_3026_);
lean_dec(v_sz_3026_);
v_i_boxed_3041_ = lean_unbox_usize(v_i_3027_);
lean_dec(v_i_3027_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__2(v_a_3024_, v_as_3025_, v_sz_boxed_3040_, v_i_boxed_3041_, v_b_3028_, v___y_3029_, v___y_3030_, v___y_3031_, v___y_3032_, v___y_3033_, v___y_3034_, v___y_3035_, v___y_3036_, v___y_3037_, v___y_3038_);
v_res_3042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3042_, 0, _res.v0);
}
lean_dec(v___y_3038_);
lean_dec_ref(v___y_3037_);
lean_dec(v___y_3036_);
lean_dec_ref(v___y_3035_);
lean_dec(v___y_3034_);
lean_dec_ref(v___y_3033_);
lean_dec(v___y_3032_);
lean_dec_ref(v___y_3031_);
lean_dec(v___y_3030_);
lean_dec(v___y_3029_);
lean_dec_ref(v_as_3025_);
lean_dec_ref(v_a_3024_);
return v_res_3042_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1(lean_object* v_a_3043_, lean_object* v_t_3044_, lean_object* v_init_3045_, lean_object* v___y_3046_, lean_object* v___y_3047_, lean_object* v___y_3048_, lean_object* v___y_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_, lean_object* v___y_3053_, lean_object* v___y_3054_, lean_object* v___y_3055_){
_start:
{
lean_object* v_root_3057_; lean_object* v_tail_3058_; lean_object* v___y_3059_; uint8_t v___y_3060_; 
v_root_3057_ = lean_ctor_get(v_t_3044_, 0);
v_tail_3058_ = lean_ctor_get(v_t_3044_, 1);
lean_inc(v_init_3045_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1(v_init_3045_, v_a_3043_, v_root_3057_, v_init_3045_, v___y_3046_, v___y_3047_, v___y_3048_, v___y_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_);
v___y_3059_ = _res.v0;
v___y_3060_ = _res.v1;
}
lean_dec(v_init_3045_);
if (v___y_3060_ == 0)
{
if (lean_obj_tag(v___y_3059_) == 0)
{
lean_object* v_a_3061_; uint8_t v_tag_3062_; 
v_a_3061_ = lean_ctor_get(v___y_3059_, 0);
lean_inc(v_a_3061_);
lean_dec_ref_known(v___y_3059_, 1);
v_tag_3062_ = 0;
struct lean_results_1 _res = {v_a_3061_, v_tag_3062_};
return _res;
}
else
{
lean_object* v_a_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; size_t v_sz_3066_; size_t v___x_3067_; lean_object* v___y_3068_; uint8_t v___y_3069_; 
v_a_3063_ = lean_ctor_get(v___y_3059_, 0);
lean_inc(v_a_3063_);
lean_dec_ref_known(v___y_3059_, 1);
v___x_3064_ = lean_box(0);
v___x_3065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3065_, 0, v___x_3064_);
lean_ctor_set(v___x_3065_, 1, v_a_3063_);
v_sz_3066_ = lean_array_size(v_tail_3058_);
v___x_3067_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__2(v_a_3043_, v_tail_3058_, v_sz_3066_, v___x_3067_, v___x_3065_, v___y_3046_, v___y_3047_, v___y_3048_, v___y_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_, v___y_3054_, v___y_3055_);
v___y_3068_ = _res.v0;
v___y_3069_ = _res.v1;
}
if (v___y_3069_ == 0)
{
lean_object* v_fst_3070_; 
v_fst_3070_ = lean_ctor_get(v___y_3068_, 0);
if (!lean_is_scalar(v_fst_3070_))
{
lean_object* v_val_3073_; uint8_t v_tag_3074_; 
lean_inc_ref(v_fst_3070_);
lean_dec(v___y_3068_);
v_val_3073_ = lean_ctor_get(v_fst_3070_, 0);
lean_inc(v_val_3073_);
lean_dec_ref_known(v_fst_3070_, 1);
v_tag_3074_ = 0;
struct lean_results_1 _res = {v_val_3073_, v_tag_3074_};
return _res;
}
else
{
lean_object* v_snd_3071_; uint8_t v_tag_3072_; 
v_snd_3071_ = lean_ctor_get(v___y_3068_, 1);
lean_inc(v_snd_3071_);
lean_dec(v___y_3068_);
v_tag_3072_ = 0;
struct lean_results_1 _res = {v_snd_3071_, v_tag_3072_};
return _res;
}
}
else
{
uint8_t v_tag_3075_; 
v_tag_3075_ = 1;
struct lean_results_1 _res = {v___y_3068_, v_tag_3075_};
return _res;
}
}
}
else
{
uint8_t v_tag_3076_; 
v_tag_3076_ = 1;
struct lean_results_1 _res = {v___y_3059_, v_tag_3076_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1___boxed(lean_object* v_a_3077_, lean_object* v_t_3078_, lean_object* v_init_3079_, lean_object* v___y_3080_, lean_object* v___y_3081_, lean_object* v___y_3082_, lean_object* v___y_3083_, lean_object* v___y_3084_, lean_object* v___y_3085_, lean_object* v___y_3086_, lean_object* v___y_3087_, lean_object* v___y_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_){
_start:
{
lean_object* v_res_3091_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1(v_a_3077_, v_t_3078_, v_init_3079_, v___y_3080_, v___y_3081_, v___y_3082_, v___y_3083_, v___y_3084_, v___y_3085_, v___y_3086_, v___y_3087_, v___y_3088_, v___y_3089_);
v_res_3091_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3091_, 0, _res.v0);
}
lean_dec(v___y_3089_);
lean_dec_ref(v___y_3088_);
lean_dec(v___y_3087_);
lean_dec_ref(v___y_3086_);
lean_dec(v___y_3085_);
lean_dec_ref(v___y_3084_);
lean_dec(v___y_3083_);
lean_dec_ref(v___y_3082_);
lean_dec(v___y_3081_);
lean_dec(v___y_3080_);
lean_dec_ref(v_t_3078_);
lean_dec_ref(v_a_3077_);
return v_res_3091_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs___closed__1(void){
_start:
{
lean_object* v___x_3093_; lean_object* v___x_3094_; lean_object* v___x_3095_; lean_object* v___x_3096_; lean_object* v___x_3097_; lean_object* v___x_3098_; 
v___x_3093_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs___closed__0));
v___x_3094_ = lean_unsigned_to_nat(2u);
v___x_3095_ = lean_unsigned_to_nat(88u);
v___x_3096_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1_spec__1_spec__3_spec__4___closed__0));
v___x_3097_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_3098_ = l_mkPanicMessageWithDecl(v___x_3097_, v___x_3096_, v___x_3095_, v___x_3094_, v___x_3093_);
return v___x_3098_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs(lean_object* v_a_3099_, lean_object* v_a_3100_, lean_object* v_a_3101_, lean_object* v_a_3102_, lean_object* v_a_3103_, lean_object* v_a_3104_, lean_object* v_a_3105_, lean_object* v_a_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_){
_start:
{
lean_object* v___y_3110_; uint8_t v___y_3111_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_3099_, v_a_3107_);
v___y_3110_ = _res.v0;
v___y_3111_ = _res.v1;
}
if (v___y_3111_ == 0)
{
lean_object* v_elimEqs_3112_; lean_object* v_vars_3113_; lean_object* v_size_3114_; lean_object* v_size_3115_; uint8_t v___x_3116_; 
v_elimEqs_3112_ = lean_ctor_get(v___y_3110_, 9);
lean_inc_ref(v_elimEqs_3112_);
v_vars_3113_ = lean_ctor_get(v___y_3110_, 0);
v_size_3114_ = lean_ctor_get(v_elimEqs_3112_, 2);
v_size_3115_ = lean_ctor_get(v_vars_3113_, 2);
v___x_3116_ = lean_nat_dec_eq(v_size_3114_, v_size_3115_);
if (v___x_3116_ == 0)
{
lean_object* v___x_3117_; 
lean_dec_ref(v_elimEqs_3112_);
lean_dec(v___y_3110_);
v___x_3117_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs___closed__1);
return l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_3117_, v_a_3099_, v_a_3100_, v_a_3101_, v_a_3102_, v_a_3103_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_);
}
else
{
lean_object* v___x_3120_; lean_object* v___y_3121_; uint8_t v___y_3122_; 
v___x_3120_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimEqs_spec__1(v___y_3110_, v_elimEqs_3112_, v___x_3120_, v_a_3099_, v_a_3100_, v_a_3101_, v_a_3102_, v_a_3103_, v_a_3104_, v_a_3105_, v_a_3106_, v_a_3107_, v_a_3108_);
v___y_3121_ = _res.v0;
v___y_3122_ = _res.v1;
}
lean_dec_ref(v_elimEqs_3112_);
lean_dec(v___y_3110_);
if (v___y_3122_ == 0)
{
lean_object* v___x_3123_; uint8_t v_tag_3124_; 
lean_dec(v___y_3121_);
v___x_3123_ = lean_box(0);
v_tag_3124_ = 0;
struct lean_results_1 _res = {v___x_3123_, v_tag_3124_};
return _res;
}
else
{
uint8_t v_tag_3125_; 
v_tag_3125_ = 1;
struct lean_results_1 _res = {v___y_3121_, v_tag_3125_};
return _res;
}
}
}
else
{
uint8_t v_tag_3126_; 
v_tag_3126_ = 1;
struct lean_results_1 _res = {v___y_3110_, v_tag_3126_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs___boxed(lean_object* v_a_3127_, lean_object* v_a_3128_, lean_object* v_a_3129_, lean_object* v_a_3130_, lean_object* v_a_3131_, lean_object* v_a_3132_, lean_object* v_a_3133_, lean_object* v_a_3134_, lean_object* v_a_3135_, lean_object* v_a_3136_, lean_object* v_a_3137_){
_start:
{
lean_object* v_res_3138_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs(v_a_3127_, v_a_3128_, v_a_3129_, v_a_3130_, v_a_3131_, v_a_3132_, v_a_3133_, v_a_3134_, v_a_3135_, v_a_3136_);
v_res_3138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3138_, 0, _res.v0);
}
lean_dec(v_a_3136_);
lean_dec_ref(v_a_3135_);
lean_dec(v_a_3134_);
lean_dec_ref(v_a_3133_);
lean_dec(v_a_3132_);
lean_dec_ref(v_a_3131_);
lean_dec(v_a_3130_);
lean_dec_ref(v_a_3129_);
lean_dec(v_a_3128_);
lean_dec(v_a_3127_);
return v_res_3138_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_3141_; lean_object* v___x_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; lean_object* v___x_3145_; lean_object* v___x_3146_; 
v___x_3141_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___closed__1));
v___x_3142_ = lean_unsigned_to_nat(4u);
v___x_3143_ = lean_unsigned_to_nat(100u);
v___x_3144_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___closed__0));
v___x_3145_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_3146_ = l_mkPanicMessageWithDecl(v___x_3145_, v___x_3144_, v___x_3143_, v___x_3142_, v___x_3141_);
return v___x_3146_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg(lean_object* v_as_x27_3147_, lean_object* v_b_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_, lean_object* v___y_3154_, lean_object* v___y_3155_, lean_object* v___y_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_){
_start:
{
if (!lean_is_scalar(v_as_x27_3147_))
{
lean_object* v_head_3161_; lean_object* v_tail_3162_; lean_object* v___x_3163_; lean_object* v___y_3164_; uint8_t v___y_3165_; 
v_head_3161_ = lean_ctor_get(v_as_x27_3147_, 0);
v_tail_3162_ = lean_ctor_get(v_as_x27_3147_, 1);
v___x_3163_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_eliminated___redArg(v_head_3161_, v___y_3149_, v___y_3157_);
v___y_3164_ = _res.v0;
v___y_3165_ = _res.v1;
}
if (v___y_3165_ == 0)
{
uint8_t v___x_3166_; 
v___x_3166_ = lean_unbox(v___y_3164_);
lean_dec(v___y_3164_);
if (v___x_3166_ == 0)
{
lean_object* v___x_3167_; lean_object* v___y_3168_; uint8_t v___y_3169_; 
v___x_3167_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___closed__2, &l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___closed__2);
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_Grind_Arith_Cutsat_checkLeCnstrs_spec__0(v___x_3167_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_, v___y_3158_);
v___y_3168_ = _res.v0;
v___y_3169_ = _res.v1;
}
if (v___y_3169_ == 0)
{
if (lean_obj_tag(v___y_3168_) == 0)
{
lean_object* v_a_3170_; uint8_t v_tag_3171_; 
v_a_3170_ = lean_ctor_get(v___y_3168_, 0);
lean_inc(v_a_3170_);
lean_dec_ref_known(v___y_3168_, 1);
v_tag_3171_ = 0;
struct lean_results_1 _res = {v_a_3170_, v_tag_3171_};
return _res;
}
else
{
lean_object* v_a_3172_; 
v_a_3172_ = lean_ctor_get(v___y_3168_, 0);
lean_inc(v_a_3172_);
lean_dec_ref_known(v___y_3168_, 1);
v_as_x27_3147_ = v_tail_3162_;
v_b_3148_ = v_a_3172_;
goto _start;
}
}
else
{
uint8_t v_tag_3175_; 
v_tag_3175_ = 1;
struct lean_results_1 _res = {v___y_3168_, v_tag_3175_};
return _res;
}
}
else
{
v_as_x27_3147_ = v_tail_3162_;
v_b_3148_ = v___x_3163_;
goto _start;
}
}
else
{
uint8_t v_tag_3178_; 
v_tag_3178_ = 1;
struct lean_results_1 _res = {v___y_3164_, v_tag_3178_};
return _res;
}
}
else
{
uint8_t v_tag_3160_; 
v_tag_3160_ = 0;
struct lean_results_1 _res = {v_b_3148_, v_tag_3160_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg___boxed(lean_object* v_as_x27_3179_, lean_object* v_b_3180_, lean_object* v___y_3181_, lean_object* v___y_3182_, lean_object* v___y_3183_, lean_object* v___y_3184_, lean_object* v___y_3185_, lean_object* v___y_3186_, lean_object* v___y_3187_, lean_object* v___y_3188_, lean_object* v___y_3189_, lean_object* v___y_3190_, lean_object* v___y_3191_){
_start:
{
lean_object* v_res_3192_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg(v_as_x27_3179_, v_b_3180_, v___y_3181_, v___y_3182_, v___y_3183_, v___y_3184_, v___y_3185_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_);
v_res_3192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3192_, 0, _res.v0);
}
lean_dec(v___y_3190_);
lean_dec_ref(v___y_3189_);
lean_dec(v___y_3188_);
lean_dec_ref(v___y_3187_);
lean_dec(v___y_3186_);
lean_dec_ref(v___y_3185_);
lean_dec(v___y_3184_);
lean_dec_ref(v___y_3183_);
lean_dec(v___y_3182_);
lean_dec(v___y_3181_);
lean_dec(v_as_x27_3179_);
return v_res_3192_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkElimStack(lean_object* v_a_3193_, lean_object* v_a_3194_, lean_object* v_a_3195_, lean_object* v_a_3196_, lean_object* v_a_3197_, lean_object* v_a_3198_, lean_object* v_a_3199_, lean_object* v_a_3200_, lean_object* v_a_3201_, lean_object* v_a_3202_){
_start:
{
lean_object* v___y_3204_; uint8_t v___y_3205_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_3193_, v_a_3201_);
v___y_3204_ = _res.v0;
v___y_3205_ = _res.v1;
}
if (v___y_3205_ == 0)
{
lean_object* v_elimStack_3206_; lean_object* v___x_3207_; lean_object* v___y_3208_; uint8_t v___y_3209_; 
v_elimStack_3206_ = lean_ctor_get(v___y_3204_, 11);
lean_inc(v_elimStack_3206_);
lean_dec(v___y_3204_);
v___x_3207_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg(v_elimStack_3206_, v___x_3207_, v_a_3193_, v_a_3194_, v_a_3195_, v_a_3196_, v_a_3197_, v_a_3198_, v_a_3199_, v_a_3200_, v_a_3201_, v_a_3202_);
v___y_3208_ = _res.v0;
v___y_3209_ = _res.v1;
}
lean_dec(v_elimStack_3206_);
if (v___y_3209_ == 0)
{
uint8_t v_tag_3210_; 
lean_dec(v___y_3208_);
v_tag_3210_ = 0;
struct lean_results_1 _res = {v___x_3207_, v_tag_3210_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_3208_, v___y_3209_};
return _res;
}
}
else
{
uint8_t v_tag_3211_; 
v_tag_3211_ = 1;
struct lean_results_1 _res = {v___y_3204_, v_tag_3211_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkElimStack___boxed(lean_object* v_a_3212_, lean_object* v_a_3213_, lean_object* v_a_3214_, lean_object* v_a_3215_, lean_object* v_a_3216_, lean_object* v_a_3217_, lean_object* v_a_3218_, lean_object* v_a_3219_, lean_object* v_a_3220_, lean_object* v_a_3221_, lean_object* v_a_3222_){
_start:
{
lean_object* v_res_3223_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkElimStack(v_a_3212_, v_a_3213_, v_a_3214_, v_a_3215_, v_a_3216_, v_a_3217_, v_a_3218_, v_a_3219_, v_a_3220_, v_a_3221_);
v_res_3223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3223_, 0, _res.v0);
}
lean_dec(v_a_3221_);
lean_dec_ref(v_a_3220_);
lean_dec(v_a_3219_);
lean_dec_ref(v_a_3218_);
lean_dec(v_a_3217_);
lean_dec_ref(v_a_3216_);
lean_dec(v_a_3215_);
lean_dec_ref(v_a_3214_);
lean_dec(v_a_3213_);
lean_dec(v_a_3212_);
return v_res_3223_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0(lean_object* v_as_3224_, lean_object* v_as_x27_3225_, lean_object* v_b_3226_, lean_object* v_a_3227_, lean_object* v___y_3228_, lean_object* v___y_3229_, lean_object* v___y_3230_, lean_object* v___y_3231_, lean_object* v___y_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___redArg(v_as_x27_3225_, v_b_3226_, v___y_3228_, v___y_3229_, v___y_3230_, v___y_3231_, v___y_3232_, v___y_3233_, v___y_3234_, v___y_3235_, v___y_3236_, v___y_3237_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0___boxed(lean_object* v_as_3241_, lean_object* v_as_x27_3242_, lean_object* v_b_3243_, lean_object* v_a_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_){
_start:
{
lean_object* v_res_3256_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Arith_Cutsat_checkElimStack_spec__0(v_as_3241_, v_as_x27_3242_, v_b_3243_, v_a_3244_, v___y_3245_, v___y_3246_, v___y_3247_, v___y_3248_, v___y_3249_, v___y_3250_, v___y_3251_, v___y_3252_, v___y_3253_, v___y_3254_);
v_res_3256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3256_, 0, _res.v0);
}
lean_dec(v___y_3254_);
lean_dec_ref(v___y_3253_);
lean_dec(v___y_3252_);
lean_dec_ref(v___y_3251_);
lean_dec(v___y_3250_);
lean_dec_ref(v___y_3249_);
lean_dec(v___y_3248_);
lean_dec_ref(v___y_3247_);
lean_dec(v___y_3246_);
lean_dec(v___y_3245_);
lean_dec(v_as_x27_3242_);
lean_dec(v_as_3241_);
return v_res_3256_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1_spec__4(lean_object* v_____s_3260_, lean_object* v_as_3261_, size_t v_sz_3262_, size_t v_i_3263_, lean_object* v_b_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_){
_start:
{
uint8_t v___x_3276_; 
v___x_3276_ = lean_usize_dec_lt(v_i_3263_, v_sz_3262_);
if (v___x_3276_ == 0)
{
uint8_t v_tag_3277_; 
v_tag_3277_ = 0;
struct lean_results_1 _res = {v_b_3264_, v_tag_3277_};
return _res;
}
else
{
lean_object* v_a_3278_; lean_object* v_p_3279_; lean_object* v___y_3280_; uint8_t v___y_3281_; 
lean_dec_ref(v_b_3264_);
v_a_3278_ = lean_array_uget_borrowed(v_as_3261_, v_i_3263_);
v_p_3279_ = lean_ctor_get(v_a_3278_, 0);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkCnstrOf(v_p_3279_, v_____s_3260_, v___y_3265_, v___y_3266_, v___y_3267_, v___y_3268_, v___y_3269_, v___y_3270_, v___y_3271_, v___y_3272_, v___y_3273_, v___y_3274_);
v___y_3280_ = _res.v0;
v___y_3281_ = _res.v1;
}
if (v___y_3281_ == 0)
{
lean_object* v___x_3282_; size_t v___x_3283_; size_t v___x_3284_; 
lean_dec(v___y_3280_);
v___x_3282_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1_spec__4___closed__0));
v___x_3283_ = ((size_t)1ULL);
v___x_3284_ = lean_usize_add(v_i_3263_, v___x_3283_);
v_i_3263_ = v___x_3284_;
v_b_3264_ = v___x_3282_;
goto _start;
}
else
{
uint8_t v_tag_3287_; 
v_tag_3287_ = 1;
struct lean_results_1 _res = {v___y_3280_, v_tag_3287_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1_spec__4___boxed(lean_object* v_____s_3288_, lean_object* v_as_3289_, lean_object* v_sz_3290_, lean_object* v_i_3291_, lean_object* v_b_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_, lean_object* v___y_3302_, lean_object* v___y_3303_){
_start:
{
size_t v_sz_boxed_3304_; size_t v_i_boxed_3305_; lean_object* v_res_3306_; 
v_sz_boxed_3304_ = lean_unbox_usize(v_sz_3290_);
lean_dec(v_sz_3290_);
v_i_boxed_3305_ = lean_unbox_usize(v_i_3291_);
lean_dec(v_i_3291_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1_spec__4(v_____s_3288_, v_as_3289_, v_sz_boxed_3304_, v_i_boxed_3305_, v_b_3292_, v___y_3293_, v___y_3294_, v___y_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_, v___y_3301_, v___y_3302_);
v_res_3306_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3306_, 0, _res.v0);
}
lean_dec(v___y_3302_);
lean_dec_ref(v___y_3301_);
lean_dec(v___y_3300_);
lean_dec_ref(v___y_3299_);
lean_dec(v___y_3298_);
lean_dec_ref(v___y_3297_);
lean_dec(v___y_3296_);
lean_dec_ref(v___y_3295_);
lean_dec(v___y_3294_);
lean_dec(v___y_3293_);
lean_dec_ref(v_as_3289_);
lean_dec(v_____s_3288_);
return v_res_3306_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1(lean_object* v_____s_3307_, lean_object* v_as_3308_, size_t v_sz_3309_, size_t v_i_3310_, lean_object* v_b_3311_, lean_object* v___y_3312_, lean_object* v___y_3313_, lean_object* v___y_3314_, lean_object* v___y_3315_, lean_object* v___y_3316_, lean_object* v___y_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_){
_start:
{
uint8_t v___x_3323_; 
v___x_3323_ = lean_usize_dec_lt(v_i_3310_, v_sz_3309_);
if (v___x_3323_ == 0)
{
uint8_t v_tag_3324_; 
v_tag_3324_ = 0;
struct lean_results_1 _res = {v_b_3311_, v_tag_3324_};
return _res;
}
else
{
lean_object* v_a_3325_; lean_object* v_p_3326_; lean_object* v___y_3327_; uint8_t v___y_3328_; 
lean_dec_ref(v_b_3311_);
v_a_3325_ = lean_array_uget_borrowed(v_as_3308_, v_i_3310_);
v_p_3326_ = lean_ctor_get(v_a_3325_, 0);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkCnstrOf(v_p_3326_, v_____s_3307_, v___y_3312_, v___y_3313_, v___y_3314_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_, v___y_3321_);
v___y_3327_ = _res.v0;
v___y_3328_ = _res.v1;
}
if (v___y_3328_ == 0)
{
lean_object* v___x_3329_; size_t v___x_3330_; size_t v___x_3331_; 
lean_dec(v___y_3327_);
v___x_3329_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1_spec__4___closed__0));
v___x_3330_ = ((size_t)1ULL);
v___x_3331_ = lean_usize_add(v_i_3310_, v___x_3330_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1_spec__4(v_____s_3307_, v_as_3308_, v_sz_3309_, v___x_3331_, v___x_3329_, v___y_3312_, v___y_3313_, v___y_3314_, v___y_3315_, v___y_3316_, v___y_3317_, v___y_3318_, v___y_3319_, v___y_3320_, v___y_3321_);
}
else
{
uint8_t v_tag_3334_; 
v_tag_3334_ = 1;
struct lean_results_1 _res = {v___y_3327_, v_tag_3334_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1___boxed(lean_object* v_____s_3335_, lean_object* v_as_3336_, lean_object* v_sz_3337_, lean_object* v_i_3338_, lean_object* v_b_3339_, lean_object* v___y_3340_, lean_object* v___y_3341_, lean_object* v___y_3342_, lean_object* v___y_3343_, lean_object* v___y_3344_, lean_object* v___y_3345_, lean_object* v___y_3346_, lean_object* v___y_3347_, lean_object* v___y_3348_, lean_object* v___y_3349_, lean_object* v___y_3350_){
_start:
{
size_t v_sz_boxed_3351_; size_t v_i_boxed_3352_; lean_object* v_res_3353_; 
v_sz_boxed_3351_ = lean_unbox_usize(v_sz_3337_);
lean_dec(v_sz_3337_);
v_i_boxed_3352_ = lean_unbox_usize(v_i_3338_);
lean_dec(v_i_3338_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1(v_____s_3335_, v_as_3336_, v_sz_boxed_3351_, v_i_boxed_3352_, v_b_3339_, v___y_3340_, v___y_3341_, v___y_3342_, v___y_3343_, v___y_3344_, v___y_3345_, v___y_3346_, v___y_3347_, v___y_3348_, v___y_3349_);
v_res_3353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3353_, 0, _res.v0);
}
lean_dec(v___y_3349_);
lean_dec_ref(v___y_3348_);
lean_dec(v___y_3347_);
lean_dec_ref(v___y_3346_);
lean_dec(v___y_3345_);
lean_dec_ref(v___y_3344_);
lean_dec(v___y_3343_);
lean_dec_ref(v___y_3342_);
lean_dec(v___y_3341_);
lean_dec(v___y_3340_);
lean_dec_ref(v_as_3336_);
lean_dec(v_____s_3335_);
return v_res_3353_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2_spec__4(lean_object* v_____s_3357_, lean_object* v_as_3358_, size_t v_sz_3359_, size_t v_i_3360_, lean_object* v_b_3361_, lean_object* v___y_3362_, lean_object* v___y_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_){
_start:
{
uint8_t v___x_3373_; 
v___x_3373_ = lean_usize_dec_lt(v_i_3360_, v_sz_3359_);
if (v___x_3373_ == 0)
{
uint8_t v_tag_3374_; 
v_tag_3374_ = 0;
struct lean_results_1 _res = {v_b_3361_, v_tag_3374_};
return _res;
}
else
{
lean_object* v_a_3375_; lean_object* v_p_3376_; lean_object* v___y_3377_; uint8_t v___y_3378_; 
lean_dec_ref(v_b_3361_);
v_a_3375_ = lean_array_uget_borrowed(v_as_3358_, v_i_3360_);
v_p_3376_ = lean_ctor_get(v_a_3375_, 0);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkCnstrOf(v_p_3376_, v_____s_3357_, v___y_3362_, v___y_3363_, v___y_3364_, v___y_3365_, v___y_3366_, v___y_3367_, v___y_3368_, v___y_3369_, v___y_3370_, v___y_3371_);
v___y_3377_ = _res.v0;
v___y_3378_ = _res.v1;
}
if (v___y_3378_ == 0)
{
lean_object* v___x_3379_; size_t v___x_3380_; size_t v___x_3381_; 
lean_dec(v___y_3377_);
v___x_3379_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2_spec__4___closed__0));
v___x_3380_ = ((size_t)1ULL);
v___x_3381_ = lean_usize_add(v_i_3360_, v___x_3380_);
v_i_3360_ = v___x_3381_;
v_b_3361_ = v___x_3379_;
goto _start;
}
else
{
uint8_t v_tag_3384_; 
v_tag_3384_ = 1;
struct lean_results_1 _res = {v___y_3377_, v_tag_3384_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_____s_3385_, lean_object* v_as_3386_, lean_object* v_sz_3387_, lean_object* v_i_3388_, lean_object* v_b_3389_, lean_object* v___y_3390_, lean_object* v___y_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_){
_start:
{
size_t v_sz_boxed_3401_; size_t v_i_boxed_3402_; lean_object* v_res_3403_; 
v_sz_boxed_3401_ = lean_unbox_usize(v_sz_3387_);
lean_dec(v_sz_3387_);
v_i_boxed_3402_ = lean_unbox_usize(v_i_3388_);
lean_dec(v_i_3388_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2_spec__4(v_____s_3385_, v_as_3386_, v_sz_boxed_3401_, v_i_boxed_3402_, v_b_3389_, v___y_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_);
v_res_3403_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3403_, 0, _res.v0);
}
lean_dec(v___y_3399_);
lean_dec_ref(v___y_3398_);
lean_dec(v___y_3397_);
lean_dec_ref(v___y_3396_);
lean_dec(v___y_3395_);
lean_dec_ref(v___y_3394_);
lean_dec(v___y_3393_);
lean_dec_ref(v___y_3392_);
lean_dec(v___y_3391_);
lean_dec(v___y_3390_);
lean_dec_ref(v_as_3386_);
lean_dec(v_____s_3385_);
return v_res_3403_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2(lean_object* v_____s_3404_, lean_object* v_as_3405_, size_t v_sz_3406_, size_t v_i_3407_, lean_object* v_b_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_){
_start:
{
uint8_t v___x_3420_; 
v___x_3420_ = lean_usize_dec_lt(v_i_3407_, v_sz_3406_);
if (v___x_3420_ == 0)
{
uint8_t v_tag_3421_; 
v_tag_3421_ = 0;
struct lean_results_1 _res = {v_b_3408_, v_tag_3421_};
return _res;
}
else
{
lean_object* v_a_3422_; lean_object* v_p_3423_; lean_object* v___y_3424_; uint8_t v___y_3425_; 
lean_dec_ref(v_b_3408_);
v_a_3422_ = lean_array_uget_borrowed(v_as_3405_, v_i_3407_);
v_p_3423_ = lean_ctor_get(v_a_3422_, 0);
{
struct lean_results_1 _res = l_Int_Internal_Linear_Poly_checkCnstrOf(v_p_3423_, v_____s_3404_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_);
v___y_3424_ = _res.v0;
v___y_3425_ = _res.v1;
}
if (v___y_3425_ == 0)
{
lean_object* v___x_3426_; size_t v___x_3427_; size_t v___x_3428_; 
lean_dec(v___y_3424_);
v___x_3426_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2_spec__4___closed__0));
v___x_3427_ = ((size_t)1ULL);
v___x_3428_ = lean_usize_add(v_i_3407_, v___x_3427_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2_spec__4(v_____s_3404_, v_as_3405_, v_sz_3406_, v___x_3428_, v___x_3426_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_);
}
else
{
uint8_t v_tag_3431_; 
v_tag_3431_ = 1;
struct lean_results_1 _res = {v___y_3424_, v_tag_3431_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2___boxed(lean_object* v_____s_3432_, lean_object* v_as_3433_, lean_object* v_sz_3434_, lean_object* v_i_3435_, lean_object* v_b_3436_, lean_object* v___y_3437_, lean_object* v___y_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_){
_start:
{
size_t v_sz_boxed_3448_; size_t v_i_boxed_3449_; lean_object* v_res_3450_; 
v_sz_boxed_3448_ = lean_unbox_usize(v_sz_3434_);
lean_dec(v_sz_3434_);
v_i_boxed_3449_ = lean_unbox_usize(v_i_3435_);
lean_dec(v_i_3435_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2(v_____s_3432_, v_as_3433_, v_sz_boxed_3448_, v_i_boxed_3449_, v_b_3436_, v___y_3437_, v___y_3438_, v___y_3439_, v___y_3440_, v___y_3441_, v___y_3442_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_);
v_res_3450_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3450_, 0, _res.v0);
}
lean_dec(v___y_3446_);
lean_dec_ref(v___y_3445_);
lean_dec(v___y_3444_);
lean_dec_ref(v___y_3443_);
lean_dec(v___y_3442_);
lean_dec_ref(v___y_3441_);
lean_dec(v___y_3440_);
lean_dec_ref(v___y_3439_);
lean_dec(v___y_3438_);
lean_dec(v___y_3437_);
lean_dec_ref(v_as_3433_);
lean_dec(v_____s_3432_);
return v_res_3450_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0(lean_object* v_init_3451_, lean_object* v_____s_3452_, lean_object* v_n_3453_, lean_object* v_b_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_, lean_object* v___y_3462_, lean_object* v___y_3463_, lean_object* v___y_3464_){
_start:
{
if (lean_ptr_tag(v_n_3453_) == 0)
{
lean_object* v_cs_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; size_t v_sz_3469_; size_t v___x_3470_; lean_object* v___y_3471_; uint8_t v___y_3472_; 
v_cs_3466_ = lean_ctor_get(v_n_3453_, 0);
v___x_3467_ = lean_box(0);
v___x_3468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3468_, 0, v___x_3467_);
lean_ctor_set(v___x_3468_, 1, v_b_3454_);
v_sz_3469_ = lean_array_size(v_cs_3466_);
v___x_3470_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__1(v_init_3451_, v_____s_3452_, v_cs_3466_, v_sz_3469_, v___x_3470_, v___x_3468_, v___y_3455_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_, v___y_3462_, v___y_3463_, v___y_3464_);
v___y_3471_ = _res.v0;
v___y_3472_ = _res.v1;
}
if (v___y_3472_ == 0)
{
lean_object* v_fst_3473_; 
v_fst_3473_ = lean_ctor_get(v___y_3471_, 0);
if (!lean_is_scalar(v_fst_3473_))
{
lean_object* v_val_3477_; uint8_t v_tag_3478_; 
lean_inc_ref(v_fst_3473_);
lean_dec(v___y_3471_);
v_val_3477_ = lean_ctor_get(v_fst_3473_, 0);
lean_inc(v_val_3477_);
lean_dec_ref_known(v_fst_3473_, 1);
v_tag_3478_ = 0;
struct lean_results_1 _res = {v_val_3477_, v_tag_3478_};
return _res;
}
else
{
lean_object* v_snd_3474_; lean_object* v___x_3475_; uint8_t v_tag_3476_; 
v_snd_3474_ = lean_ctor_get(v___y_3471_, 1);
lean_inc(v_snd_3474_);
lean_dec(v___y_3471_);
v___x_3475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3475_, 0, v_snd_3474_);
v_tag_3476_ = 0;
struct lean_results_1 _res = {v___x_3475_, v_tag_3476_};
return _res;
}
}
else
{
uint8_t v_tag_3479_; 
v_tag_3479_ = 1;
struct lean_results_1 _res = {v___y_3471_, v_tag_3479_};
return _res;
}
}
else
{
lean_object* v_vs_3480_; lean_object* v___x_3481_; lean_object* v___x_3482_; size_t v_sz_3483_; size_t v___x_3484_; lean_object* v___y_3485_; uint8_t v___y_3486_; 
v_vs_3480_ = lean_ctor_get(v_n_3453_, 0);
v___x_3481_ = lean_box(0);
v___x_3482_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3482_, 0, v___x_3481_);
lean_ctor_set(v___x_3482_, 1, v_b_3454_);
v_sz_3483_ = lean_array_size(v_vs_3480_);
v___x_3484_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__2(v_____s_3452_, v_vs_3480_, v_sz_3483_, v___x_3484_, v___x_3482_, v___y_3455_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_, v___y_3462_, v___y_3463_, v___y_3464_);
v___y_3485_ = _res.v0;
v___y_3486_ = _res.v1;
}
if (v___y_3486_ == 0)
{
lean_object* v_fst_3487_; 
v_fst_3487_ = lean_ctor_get(v___y_3485_, 0);
if (!lean_is_scalar(v_fst_3487_))
{
lean_object* v_val_3491_; uint8_t v_tag_3492_; 
lean_inc_ref(v_fst_3487_);
lean_dec(v___y_3485_);
v_val_3491_ = lean_ctor_get(v_fst_3487_, 0);
lean_inc(v_val_3491_);
lean_dec_ref_known(v_fst_3487_, 1);
v_tag_3492_ = 0;
struct lean_results_1 _res = {v_val_3491_, v_tag_3492_};
return _res;
}
else
{
lean_object* v_snd_3488_; lean_object* v___x_3489_; uint8_t v_tag_3490_; 
v_snd_3488_ = lean_ctor_get(v___y_3485_, 1);
lean_inc(v_snd_3488_);
lean_dec(v___y_3485_);
v___x_3489_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3489_, 0, v_snd_3488_);
v_tag_3490_ = 0;
struct lean_results_1 _res = {v___x_3489_, v_tag_3490_};
return _res;
}
}
else
{
uint8_t v_tag_3493_; 
v_tag_3493_ = 1;
struct lean_results_1 _res = {v___y_3485_, v_tag_3493_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__1(lean_object* v_init_3494_, lean_object* v_____s_3495_, lean_object* v_as_3496_, size_t v_sz_3497_, size_t v_i_3498_, lean_object* v_b_3499_, lean_object* v___y_3500_, lean_object* v___y_3501_, lean_object* v___y_3502_, lean_object* v___y_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_){
_start:
{
uint8_t v___x_3511_; 
v___x_3511_ = lean_usize_dec_lt(v_i_3498_, v_sz_3497_);
if (v___x_3511_ == 0)
{
uint8_t v_tag_3512_; 
v_tag_3512_ = 0;
struct lean_results_1 _res = {v_b_3499_, v_tag_3512_};
return _res;
}
else
{
lean_object* v_snd_3513_; lean_object* v___x_3515_; uint8_t v_isShared_3516_; uint8_t v_isSharedCheck_3535_; 
v_snd_3513_ = lean_ctor_get(v_b_3499_, 1);
v_isSharedCheck_3535_ = !lean_is_exclusive(v_b_3499_);
if (v_isSharedCheck_3535_ == 0)
{
lean_object* v_unused_3536_; 
v_unused_3536_ = lean_ctor_get(v_b_3499_, 0);
lean_dec(v_unused_3536_);
v___x_3515_ = v_b_3499_;
v_isShared_3516_ = v_isSharedCheck_3535_;
goto v_resetjp_3514_;
}
else
{
lean_inc(v_snd_3513_);
lean_dec(v_b_3499_);
v___x_3515_ = lean_box(0);
v_isShared_3516_ = v_isSharedCheck_3535_;
goto v_resetjp_3514_;
}
v_resetjp_3514_:
{
lean_object* v___x_3517_; lean_object* v_a_3518_; lean_object* v___y_3519_; uint8_t v___y_3520_; 
v___x_3517_ = lean_box(0);
v_a_3518_ = lean_array_uget_borrowed(v_as_3496_, v_i_3498_);
lean_inc(v_snd_3513_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0(v_init_3494_, v_____s_3495_, v_a_3518_, v_snd_3513_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_, v___y_3505_, v___y_3506_, v___y_3507_, v___y_3508_, v___y_3509_);
v___y_3519_ = _res.v0;
v___y_3520_ = _res.v1;
}
if (v___y_3520_ == 0)
{
if (lean_obj_tag(v___y_3519_) == 0)
{
lean_object* v___x_3521_; lean_object* v___x_3523_; 
v___x_3521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3521_, 0, v___y_3519_);
if (v_isShared_3516_ == 0)
{
lean_ctor_set(v___x_3515_, 0, v___x_3521_);
v___x_3523_ = v___x_3515_;
goto v_reusejp_3522_;
}
else
{
lean_object* v_reuseFailAlloc_3525_; 
v_reuseFailAlloc_3525_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3525_, 0, v___x_3521_);
lean_ctor_set(v_reuseFailAlloc_3525_, 1, v_snd_3513_);
v___x_3523_ = v_reuseFailAlloc_3525_;
goto v_reusejp_3522_;
}
v_reusejp_3522_:
{
uint8_t v_tag_3524_; 
v_tag_3524_ = 0;
struct lean_results_1 _res = {v___x_3523_, v_tag_3524_};
return _res;
}
}
else
{
lean_object* v_a_3526_; lean_object* v___x_3528_; 
lean_dec(v_snd_3513_);
v_a_3526_ = lean_ctor_get(v___y_3519_, 0);
lean_inc(v_a_3526_);
lean_dec_ref_known(v___y_3519_, 1);
if (v_isShared_3516_ == 0)
{
lean_ctor_set(v___x_3515_, 1, v_a_3526_);
lean_ctor_set(v___x_3515_, 0, v___x_3517_);
v___x_3528_ = v___x_3515_;
goto v_reusejp_3527_;
}
else
{
lean_object* v_reuseFailAlloc_3533_; 
v_reuseFailAlloc_3533_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3533_, 0, v___x_3517_);
lean_ctor_set(v_reuseFailAlloc_3533_, 1, v_a_3526_);
v___x_3528_ = v_reuseFailAlloc_3533_;
goto v_reusejp_3527_;
}
v_reusejp_3527_:
{
size_t v___x_3529_; size_t v___x_3530_; 
v___x_3529_ = ((size_t)1ULL);
v___x_3530_ = lean_usize_add(v_i_3498_, v___x_3529_);
v_i_3498_ = v___x_3530_;
v_b_3499_ = v___x_3528_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3534_; 
lean_del_object(v___x_3515_);
lean_dec(v_snd_3513_);
v_tag_3534_ = 1;
struct lean_results_1 _res = {v___y_3519_, v_tag_3534_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__1___boxed(lean_object** _args){
lean_object* v_init_3537_ = _args[0];
lean_object* v_____s_3538_ = _args[1];
lean_object* v_as_3539_ = _args[2];
lean_object* v_sz_3540_ = _args[3];
lean_object* v_i_3541_ = _args[4];
lean_object* v_b_3542_ = _args[5];
lean_object* v___y_3543_ = _args[6];
lean_object* v___y_3544_ = _args[7];
lean_object* v___y_3545_ = _args[8];
lean_object* v___y_3546_ = _args[9];
lean_object* v___y_3547_ = _args[10];
lean_object* v___y_3548_ = _args[11];
lean_object* v___y_3549_ = _args[12];
lean_object* v___y_3550_ = _args[13];
lean_object* v___y_3551_ = _args[14];
lean_object* v___y_3552_ = _args[15];
lean_object* v___y_3553_ = _args[16];
_start:
{
size_t v_sz_boxed_3554_; size_t v_i_boxed_3555_; lean_object* v_res_3556_; 
v_sz_boxed_3554_ = lean_unbox_usize(v_sz_3540_);
lean_dec(v_sz_3540_);
v_i_boxed_3555_ = lean_unbox_usize(v_i_3541_);
lean_dec(v_i_3541_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0_spec__1(v_init_3537_, v_____s_3538_, v_as_3539_, v_sz_boxed_3554_, v_i_boxed_3555_, v_b_3542_, v___y_3543_, v___y_3544_, v___y_3545_, v___y_3546_, v___y_3547_, v___y_3548_, v___y_3549_, v___y_3550_, v___y_3551_, v___y_3552_);
v_res_3556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3556_, 0, _res.v0);
}
lean_dec(v___y_3552_);
lean_dec_ref(v___y_3551_);
lean_dec(v___y_3550_);
lean_dec_ref(v___y_3549_);
lean_dec(v___y_3548_);
lean_dec_ref(v___y_3547_);
lean_dec(v___y_3546_);
lean_dec_ref(v___y_3545_);
lean_dec(v___y_3544_);
lean_dec(v___y_3543_);
lean_dec_ref(v_as_3539_);
lean_dec(v_____s_3538_);
return v_res_3556_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0___boxed(lean_object* v_init_3557_, lean_object* v_____s_3558_, lean_object* v_n_3559_, lean_object* v_b_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_, lean_object* v___y_3564_, lean_object* v___y_3565_, lean_object* v___y_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_, lean_object* v___y_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_){
_start:
{
lean_object* v_res_3572_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0(v_init_3557_, v_____s_3558_, v_n_3559_, v_b_3560_, v___y_3561_, v___y_3562_, v___y_3563_, v___y_3564_, v___y_3565_, v___y_3566_, v___y_3567_, v___y_3568_, v___y_3569_, v___y_3570_);
v_res_3572_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3572_, 0, _res.v0);
}
lean_dec(v___y_3570_);
lean_dec_ref(v___y_3569_);
lean_dec(v___y_3568_);
lean_dec_ref(v___y_3567_);
lean_dec(v___y_3566_);
lean_dec_ref(v___y_3565_);
lean_dec(v___y_3564_);
lean_dec_ref(v___y_3563_);
lean_dec(v___y_3562_);
lean_dec(v___y_3561_);
lean_dec_ref(v_n_3559_);
lean_dec(v_____s_3558_);
return v_res_3572_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0(lean_object* v_____s_3573_, lean_object* v_t_3574_, lean_object* v_init_3575_, lean_object* v___y_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_, lean_object* v___y_3581_, lean_object* v___y_3582_, lean_object* v___y_3583_, lean_object* v___y_3584_, lean_object* v___y_3585_){
_start:
{
lean_object* v_root_3587_; lean_object* v_tail_3588_; lean_object* v___y_3589_; uint8_t v___y_3590_; 
v_root_3587_ = lean_ctor_get(v_t_3574_, 0);
v_tail_3588_ = lean_ctor_get(v_t_3574_, 1);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__0(v_init_3575_, v_____s_3573_, v_root_3587_, v_init_3575_, v___y_3576_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_, v___y_3581_, v___y_3582_, v___y_3583_, v___y_3584_, v___y_3585_);
v___y_3589_ = _res.v0;
v___y_3590_ = _res.v1;
}
if (v___y_3590_ == 0)
{
if (lean_obj_tag(v___y_3589_) == 0)
{
lean_object* v_a_3591_; uint8_t v_tag_3592_; 
v_a_3591_ = lean_ctor_get(v___y_3589_, 0);
lean_inc(v_a_3591_);
lean_dec_ref_known(v___y_3589_, 1);
v_tag_3592_ = 0;
struct lean_results_1 _res = {v_a_3591_, v_tag_3592_};
return _res;
}
else
{
lean_object* v_a_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; size_t v_sz_3596_; size_t v___x_3597_; lean_object* v___y_3598_; uint8_t v___y_3599_; 
v_a_3593_ = lean_ctor_get(v___y_3589_, 0);
lean_inc(v_a_3593_);
lean_dec_ref_known(v___y_3589_, 1);
v___x_3594_ = lean_box(0);
v___x_3595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3595_, 0, v___x_3594_);
lean_ctor_set(v___x_3595_, 1, v_a_3593_);
v_sz_3596_ = lean_array_size(v_tail_3588_);
v___x_3597_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0_spec__1(v_____s_3573_, v_tail_3588_, v_sz_3596_, v___x_3597_, v___x_3595_, v___y_3576_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_, v___y_3581_, v___y_3582_, v___y_3583_, v___y_3584_, v___y_3585_);
v___y_3598_ = _res.v0;
v___y_3599_ = _res.v1;
}
if (v___y_3599_ == 0)
{
lean_object* v_fst_3600_; 
v_fst_3600_ = lean_ctor_get(v___y_3598_, 0);
if (!lean_is_scalar(v_fst_3600_))
{
lean_object* v_val_3603_; uint8_t v_tag_3604_; 
lean_inc_ref(v_fst_3600_);
lean_dec(v___y_3598_);
v_val_3603_ = lean_ctor_get(v_fst_3600_, 0);
lean_inc(v_val_3603_);
lean_dec_ref_known(v_fst_3600_, 1);
v_tag_3604_ = 0;
struct lean_results_1 _res = {v_val_3603_, v_tag_3604_};
return _res;
}
else
{
lean_object* v_snd_3601_; uint8_t v_tag_3602_; 
v_snd_3601_ = lean_ctor_get(v___y_3598_, 1);
lean_inc(v_snd_3601_);
lean_dec(v___y_3598_);
v_tag_3602_ = 0;
struct lean_results_1 _res = {v_snd_3601_, v_tag_3602_};
return _res;
}
}
else
{
uint8_t v_tag_3605_; 
v_tag_3605_ = 1;
struct lean_results_1 _res = {v___y_3598_, v_tag_3605_};
return _res;
}
}
}
else
{
uint8_t v_tag_3606_; 
v_tag_3606_ = 1;
struct lean_results_1 _res = {v___y_3589_, v_tag_3606_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0___boxed(lean_object* v_____s_3607_, lean_object* v_t_3608_, lean_object* v_init_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_, lean_object* v___y_3616_, lean_object* v___y_3617_, lean_object* v___y_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_){
_start:
{
lean_object* v_res_3621_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0(v_____s_3607_, v_t_3608_, v_init_3609_, v___y_3610_, v___y_3611_, v___y_3612_, v___y_3613_, v___y_3614_, v___y_3615_, v___y_3616_, v___y_3617_, v___y_3618_, v___y_3619_);
v_res_3621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3621_, 0, _res.v0);
}
lean_dec(v___y_3619_);
lean_dec_ref(v___y_3618_);
lean_dec(v___y_3617_);
lean_dec_ref(v___y_3616_);
lean_dec(v___y_3615_);
lean_dec_ref(v___y_3614_);
lean_dec(v___y_3613_);
lean_dec_ref(v___y_3612_);
lean_dec(v___y_3611_);
lean_dec(v___y_3610_);
lean_dec_ref(v_t_3608_);
lean_dec(v_____s_3607_);
return v_res_3621_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__8_spec__10(lean_object* v_as_3622_, size_t v_sz_3623_, size_t v_i_3624_, lean_object* v_b_3625_, lean_object* v___y_3626_, lean_object* v___y_3627_, lean_object* v___y_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_, lean_object* v___y_3631_, lean_object* v___y_3632_, lean_object* v___y_3633_, lean_object* v___y_3634_, lean_object* v___y_3635_){
_start:
{
uint8_t v___x_3637_; 
v___x_3637_ = lean_usize_dec_lt(v_i_3624_, v_sz_3623_);
if (v___x_3637_ == 0)
{
uint8_t v_tag_3638_; 
v_tag_3638_ = 0;
struct lean_results_1 _res = {v_b_3625_, v_tag_3638_};
return _res;
}
else
{
lean_object* v_snd_3639_; lean_object* v___x_3641_; uint8_t v_isShared_3642_; uint8_t v_isSharedCheck_3658_; 
v_snd_3639_ = lean_ctor_get(v_b_3625_, 1);
v_isSharedCheck_3658_ = !lean_is_exclusive(v_b_3625_);
if (v_isSharedCheck_3658_ == 0)
{
lean_object* v_unused_3659_; 
v_unused_3659_ = lean_ctor_get(v_b_3625_, 0);
lean_dec(v_unused_3659_);
v___x_3641_ = v_b_3625_;
v_isShared_3642_ = v_isSharedCheck_3658_;
goto v_resetjp_3640_;
}
else
{
lean_inc(v_snd_3639_);
lean_dec(v_b_3625_);
v___x_3641_ = lean_box(0);
v_isShared_3642_ = v_isSharedCheck_3658_;
goto v_resetjp_3640_;
}
v_resetjp_3640_:
{
lean_object* v___x_3643_; lean_object* v_a_3644_; lean_object* v___x_3645_; lean_object* v___y_3646_; uint8_t v___y_3647_; 
v___x_3643_ = lean_box(0);
v_a_3644_ = lean_array_uget_borrowed(v_as_3622_, v_i_3624_);
v___x_3645_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0(v_snd_3639_, v_a_3644_, v___x_3645_, v___y_3626_, v___y_3627_, v___y_3628_, v___y_3629_, v___y_3630_, v___y_3631_, v___y_3632_, v___y_3633_, v___y_3634_, v___y_3635_);
v___y_3646_ = _res.v0;
v___y_3647_ = _res.v1;
}
if (v___y_3647_ == 0)
{
lean_object* v___x_3648_; lean_object* v___x_3649_; lean_object* v___x_3651_; 
lean_dec(v___y_3646_);
v___x_3648_ = lean_unsigned_to_nat(1u);
v___x_3649_ = lean_nat_add(v_snd_3639_, v___x_3648_);
lean_dec(v_snd_3639_);
if (v_isShared_3642_ == 0)
{
lean_ctor_set(v___x_3641_, 1, v___x_3649_);
lean_ctor_set(v___x_3641_, 0, v___x_3643_);
v___x_3651_ = v___x_3641_;
goto v_reusejp_3650_;
}
else
{
lean_object* v_reuseFailAlloc_3656_; 
v_reuseFailAlloc_3656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3656_, 0, v___x_3643_);
lean_ctor_set(v_reuseFailAlloc_3656_, 1, v___x_3649_);
v___x_3651_ = v_reuseFailAlloc_3656_;
goto v_reusejp_3650_;
}
v_reusejp_3650_:
{
size_t v___x_3652_; size_t v___x_3653_; 
v___x_3652_ = ((size_t)1ULL);
v___x_3653_ = lean_usize_add(v_i_3624_, v___x_3652_);
v_i_3624_ = v___x_3653_;
v_b_3625_ = v___x_3651_;
goto _start;
}
}
else
{
uint8_t v_tag_3657_; 
lean_del_object(v___x_3641_);
lean_dec(v_snd_3639_);
v_tag_3657_ = 1;
struct lean_results_1 _res = {v___y_3646_, v_tag_3657_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__8_spec__10___boxed(lean_object* v_as_3660_, lean_object* v_sz_3661_, lean_object* v_i_3662_, lean_object* v_b_3663_, lean_object* v___y_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_, lean_object* v___y_3670_, lean_object* v___y_3671_, lean_object* v___y_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_){
_start:
{
size_t v_sz_boxed_3675_; size_t v_i_boxed_3676_; lean_object* v_res_3677_; 
v_sz_boxed_3675_ = lean_unbox_usize(v_sz_3661_);
lean_dec(v_sz_3661_);
v_i_boxed_3676_ = lean_unbox_usize(v_i_3662_);
lean_dec(v_i_3662_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__8_spec__10(v_as_3660_, v_sz_boxed_3675_, v_i_boxed_3676_, v_b_3663_, v___y_3664_, v___y_3665_, v___y_3666_, v___y_3667_, v___y_3668_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_);
v_res_3677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3677_, 0, _res.v0);
}
lean_dec(v___y_3673_);
lean_dec_ref(v___y_3672_);
lean_dec(v___y_3671_);
lean_dec_ref(v___y_3670_);
lean_dec(v___y_3669_);
lean_dec_ref(v___y_3668_);
lean_dec(v___y_3667_);
lean_dec_ref(v___y_3666_);
lean_dec(v___y_3665_);
lean_dec(v___y_3664_);
lean_dec_ref(v_as_3660_);
return v_res_3677_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__8(lean_object* v_as_3678_, size_t v_sz_3679_, size_t v_i_3680_, lean_object* v_b_3681_, lean_object* v___y_3682_, lean_object* v___y_3683_, lean_object* v___y_3684_, lean_object* v___y_3685_, lean_object* v___y_3686_, lean_object* v___y_3687_, lean_object* v___y_3688_, lean_object* v___y_3689_, lean_object* v___y_3690_, lean_object* v___y_3691_){
_start:
{
uint8_t v___x_3693_; 
v___x_3693_ = lean_usize_dec_lt(v_i_3680_, v_sz_3679_);
if (v___x_3693_ == 0)
{
uint8_t v_tag_3694_; 
v_tag_3694_ = 0;
struct lean_results_1 _res = {v_b_3681_, v_tag_3694_};
return _res;
}
else
{
lean_object* v_snd_3695_; lean_object* v___x_3697_; uint8_t v_isShared_3698_; uint8_t v_isSharedCheck_3714_; 
v_snd_3695_ = lean_ctor_get(v_b_3681_, 1);
v_isSharedCheck_3714_ = !lean_is_exclusive(v_b_3681_);
if (v_isSharedCheck_3714_ == 0)
{
lean_object* v_unused_3715_; 
v_unused_3715_ = lean_ctor_get(v_b_3681_, 0);
lean_dec(v_unused_3715_);
v___x_3697_ = v_b_3681_;
v_isShared_3698_ = v_isSharedCheck_3714_;
goto v_resetjp_3696_;
}
else
{
lean_inc(v_snd_3695_);
lean_dec(v_b_3681_);
v___x_3697_ = lean_box(0);
v_isShared_3698_ = v_isSharedCheck_3714_;
goto v_resetjp_3696_;
}
v_resetjp_3696_:
{
lean_object* v___x_3699_; lean_object* v_a_3700_; lean_object* v___x_3701_; lean_object* v___y_3702_; uint8_t v___y_3703_; 
v___x_3699_ = lean_box(0);
v_a_3700_ = lean_array_uget_borrowed(v_as_3678_, v_i_3680_);
v___x_3701_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0(v_snd_3695_, v_a_3700_, v___x_3701_, v___y_3682_, v___y_3683_, v___y_3684_, v___y_3685_, v___y_3686_, v___y_3687_, v___y_3688_, v___y_3689_, v___y_3690_, v___y_3691_);
v___y_3702_ = _res.v0;
v___y_3703_ = _res.v1;
}
if (v___y_3703_ == 0)
{
lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3707_; 
lean_dec(v___y_3702_);
v___x_3704_ = lean_unsigned_to_nat(1u);
v___x_3705_ = lean_nat_add(v_snd_3695_, v___x_3704_);
lean_dec(v_snd_3695_);
if (v_isShared_3698_ == 0)
{
lean_ctor_set(v___x_3697_, 1, v___x_3705_);
lean_ctor_set(v___x_3697_, 0, v___x_3699_);
v___x_3707_ = v___x_3697_;
goto v_reusejp_3706_;
}
else
{
lean_object* v_reuseFailAlloc_3712_; 
v_reuseFailAlloc_3712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3712_, 0, v___x_3699_);
lean_ctor_set(v_reuseFailAlloc_3712_, 1, v___x_3705_);
v___x_3707_ = v_reuseFailAlloc_3712_;
goto v_reusejp_3706_;
}
v_reusejp_3706_:
{
size_t v___x_3708_; size_t v___x_3709_; 
v___x_3708_ = ((size_t)1ULL);
v___x_3709_ = lean_usize_add(v_i_3680_, v___x_3708_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__8_spec__10(v_as_3678_, v_sz_3679_, v___x_3709_, v___x_3707_, v___y_3682_, v___y_3683_, v___y_3684_, v___y_3685_, v___y_3686_, v___y_3687_, v___y_3688_, v___y_3689_, v___y_3690_, v___y_3691_);
}
}
else
{
uint8_t v_tag_3713_; 
lean_del_object(v___x_3697_);
lean_dec(v_snd_3695_);
v_tag_3713_ = 1;
struct lean_results_1 _res = {v___y_3702_, v_tag_3713_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__8___boxed(lean_object* v_as_3716_, lean_object* v_sz_3717_, lean_object* v_i_3718_, lean_object* v_b_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_, lean_object* v___y_3727_, lean_object* v___y_3728_, lean_object* v___y_3729_, lean_object* v___y_3730_){
_start:
{
size_t v_sz_boxed_3731_; size_t v_i_boxed_3732_; lean_object* v_res_3733_; 
v_sz_boxed_3731_ = lean_unbox_usize(v_sz_3717_);
lean_dec(v_sz_3717_);
v_i_boxed_3732_ = lean_unbox_usize(v_i_3718_);
lean_dec(v_i_3718_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__8(v_as_3716_, v_sz_boxed_3731_, v_i_boxed_3732_, v_b_3719_, v___y_3720_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_, v___y_3726_, v___y_3727_, v___y_3728_, v___y_3729_);
v_res_3733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3733_, 0, _res.v0);
}
lean_dec(v___y_3729_);
lean_dec_ref(v___y_3728_);
lean_dec(v___y_3727_);
lean_dec_ref(v___y_3726_);
lean_dec(v___y_3725_);
lean_dec_ref(v___y_3724_);
lean_dec(v___y_3723_);
lean_dec_ref(v___y_3722_);
lean_dec(v___y_3721_);
lean_dec(v___y_3720_);
lean_dec_ref(v_as_3716_);
return v_res_3733_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3(lean_object* v_init_3734_, lean_object* v_n_3735_, lean_object* v_b_3736_, lean_object* v___y_3737_, lean_object* v___y_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_, lean_object* v___y_3742_, lean_object* v___y_3743_, lean_object* v___y_3744_, lean_object* v___y_3745_, lean_object* v___y_3746_){
_start:
{
if (lean_ptr_tag(v_n_3735_) == 0)
{
lean_object* v_cs_3748_; lean_object* v___x_3749_; lean_object* v___x_3750_; size_t v_sz_3751_; size_t v___x_3752_; lean_object* v___y_3753_; uint8_t v___y_3754_; 
v_cs_3748_ = lean_ctor_get(v_n_3735_, 0);
v___x_3749_ = lean_box(0);
v___x_3750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3750_, 0, v___x_3749_);
lean_ctor_set(v___x_3750_, 1, v_b_3736_);
v_sz_3751_ = lean_array_size(v_cs_3748_);
v___x_3752_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__7(v_init_3734_, v_cs_3748_, v_sz_3751_, v___x_3752_, v___x_3750_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_, v___y_3746_);
v___y_3753_ = _res.v0;
v___y_3754_ = _res.v1;
}
if (v___y_3754_ == 0)
{
lean_object* v_fst_3755_; 
v_fst_3755_ = lean_ctor_get(v___y_3753_, 0);
if (!lean_is_scalar(v_fst_3755_))
{
lean_object* v_val_3759_; uint8_t v_tag_3760_; 
lean_inc_ref(v_fst_3755_);
lean_dec(v___y_3753_);
v_val_3759_ = lean_ctor_get(v_fst_3755_, 0);
lean_inc(v_val_3759_);
lean_dec_ref_known(v_fst_3755_, 1);
v_tag_3760_ = 0;
struct lean_results_1 _res = {v_val_3759_, v_tag_3760_};
return _res;
}
else
{
lean_object* v_snd_3756_; lean_object* v___x_3757_; uint8_t v_tag_3758_; 
v_snd_3756_ = lean_ctor_get(v___y_3753_, 1);
lean_inc(v_snd_3756_);
lean_dec(v___y_3753_);
v___x_3757_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3757_, 0, v_snd_3756_);
v_tag_3758_ = 0;
struct lean_results_1 _res = {v___x_3757_, v_tag_3758_};
return _res;
}
}
else
{
uint8_t v_tag_3761_; 
v_tag_3761_ = 1;
struct lean_results_1 _res = {v___y_3753_, v_tag_3761_};
return _res;
}
}
else
{
lean_object* v_vs_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; size_t v_sz_3765_; size_t v___x_3766_; lean_object* v___y_3767_; uint8_t v___y_3768_; 
v_vs_3762_ = lean_ctor_get(v_n_3735_, 0);
v___x_3763_ = lean_box(0);
v___x_3764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3764_, 0, v___x_3763_);
lean_ctor_set(v___x_3764_, 1, v_b_3736_);
v_sz_3765_ = lean_array_size(v_vs_3762_);
v___x_3766_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__8(v_vs_3762_, v_sz_3765_, v___x_3766_, v___x_3764_, v___y_3737_, v___y_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_, v___y_3744_, v___y_3745_, v___y_3746_);
v___y_3767_ = _res.v0;
v___y_3768_ = _res.v1;
}
if (v___y_3768_ == 0)
{
lean_object* v_fst_3769_; 
v_fst_3769_ = lean_ctor_get(v___y_3767_, 0);
if (!lean_is_scalar(v_fst_3769_))
{
lean_object* v_val_3773_; uint8_t v_tag_3774_; 
lean_inc_ref(v_fst_3769_);
lean_dec(v___y_3767_);
v_val_3773_ = lean_ctor_get(v_fst_3769_, 0);
lean_inc(v_val_3773_);
lean_dec_ref_known(v_fst_3769_, 1);
v_tag_3774_ = 0;
struct lean_results_1 _res = {v_val_3773_, v_tag_3774_};
return _res;
}
else
{
lean_object* v_snd_3770_; lean_object* v___x_3771_; uint8_t v_tag_3772_; 
v_snd_3770_ = lean_ctor_get(v___y_3767_, 1);
lean_inc(v_snd_3770_);
lean_dec(v___y_3767_);
v___x_3771_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3771_, 0, v_snd_3770_);
v_tag_3772_ = 0;
struct lean_results_1 _res = {v___x_3771_, v_tag_3772_};
return _res;
}
}
else
{
uint8_t v_tag_3775_; 
v_tag_3775_ = 1;
struct lean_results_1 _res = {v___y_3767_, v_tag_3775_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__7(lean_object* v_init_3776_, lean_object* v_as_3777_, size_t v_sz_3778_, size_t v_i_3779_, lean_object* v_b_3780_, lean_object* v___y_3781_, lean_object* v___y_3782_, lean_object* v___y_3783_, lean_object* v___y_3784_, lean_object* v___y_3785_, lean_object* v___y_3786_, lean_object* v___y_3787_, lean_object* v___y_3788_, lean_object* v___y_3789_, lean_object* v___y_3790_){
_start:
{
uint8_t v___x_3792_; 
v___x_3792_ = lean_usize_dec_lt(v_i_3779_, v_sz_3778_);
if (v___x_3792_ == 0)
{
uint8_t v_tag_3793_; 
v_tag_3793_ = 0;
struct lean_results_1 _res = {v_b_3780_, v_tag_3793_};
return _res;
}
else
{
lean_object* v_snd_3794_; lean_object* v___x_3796_; uint8_t v_isShared_3797_; uint8_t v_isSharedCheck_3816_; 
v_snd_3794_ = lean_ctor_get(v_b_3780_, 1);
v_isSharedCheck_3816_ = !lean_is_exclusive(v_b_3780_);
if (v_isSharedCheck_3816_ == 0)
{
lean_object* v_unused_3817_; 
v_unused_3817_ = lean_ctor_get(v_b_3780_, 0);
lean_dec(v_unused_3817_);
v___x_3796_ = v_b_3780_;
v_isShared_3797_ = v_isSharedCheck_3816_;
goto v_resetjp_3795_;
}
else
{
lean_inc(v_snd_3794_);
lean_dec(v_b_3780_);
v___x_3796_ = lean_box(0);
v_isShared_3797_ = v_isSharedCheck_3816_;
goto v_resetjp_3795_;
}
v_resetjp_3795_:
{
lean_object* v___x_3798_; lean_object* v_a_3799_; lean_object* v___y_3800_; uint8_t v___y_3801_; 
v___x_3798_ = lean_box(0);
v_a_3799_ = lean_array_uget_borrowed(v_as_3777_, v_i_3779_);
lean_inc(v_snd_3794_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3(v_init_3776_, v_a_3799_, v_snd_3794_, v___y_3781_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_, v___y_3786_, v___y_3787_, v___y_3788_, v___y_3789_, v___y_3790_);
v___y_3800_ = _res.v0;
v___y_3801_ = _res.v1;
}
if (v___y_3801_ == 0)
{
if (lean_obj_tag(v___y_3800_) == 0)
{
lean_object* v___x_3802_; lean_object* v___x_3804_; 
v___x_3802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3802_, 0, v___y_3800_);
if (v_isShared_3797_ == 0)
{
lean_ctor_set(v___x_3796_, 0, v___x_3802_);
v___x_3804_ = v___x_3796_;
goto v_reusejp_3803_;
}
else
{
lean_object* v_reuseFailAlloc_3806_; 
v_reuseFailAlloc_3806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3806_, 0, v___x_3802_);
lean_ctor_set(v_reuseFailAlloc_3806_, 1, v_snd_3794_);
v___x_3804_ = v_reuseFailAlloc_3806_;
goto v_reusejp_3803_;
}
v_reusejp_3803_:
{
uint8_t v_tag_3805_; 
v_tag_3805_ = 0;
struct lean_results_1 _res = {v___x_3804_, v_tag_3805_};
return _res;
}
}
else
{
lean_object* v_a_3807_; lean_object* v___x_3809_; 
lean_dec(v_snd_3794_);
v_a_3807_ = lean_ctor_get(v___y_3800_, 0);
lean_inc(v_a_3807_);
lean_dec_ref_known(v___y_3800_, 1);
if (v_isShared_3797_ == 0)
{
lean_ctor_set(v___x_3796_, 1, v_a_3807_);
lean_ctor_set(v___x_3796_, 0, v___x_3798_);
v___x_3809_ = v___x_3796_;
goto v_reusejp_3808_;
}
else
{
lean_object* v_reuseFailAlloc_3814_; 
v_reuseFailAlloc_3814_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3814_, 0, v___x_3798_);
lean_ctor_set(v_reuseFailAlloc_3814_, 1, v_a_3807_);
v___x_3809_ = v_reuseFailAlloc_3814_;
goto v_reusejp_3808_;
}
v_reusejp_3808_:
{
size_t v___x_3810_; size_t v___x_3811_; 
v___x_3810_ = ((size_t)1ULL);
v___x_3811_ = lean_usize_add(v_i_3779_, v___x_3810_);
v_i_3779_ = v___x_3811_;
v_b_3780_ = v___x_3809_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3815_; 
lean_del_object(v___x_3796_);
lean_dec(v_snd_3794_);
v_tag_3815_ = 1;
struct lean_results_1 _res = {v___y_3800_, v_tag_3815_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__7___boxed(lean_object* v_init_3818_, lean_object* v_as_3819_, lean_object* v_sz_3820_, lean_object* v_i_3821_, lean_object* v_b_3822_, lean_object* v___y_3823_, lean_object* v___y_3824_, lean_object* v___y_3825_, lean_object* v___y_3826_, lean_object* v___y_3827_, lean_object* v___y_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_, lean_object* v___y_3832_, lean_object* v___y_3833_){
_start:
{
size_t v_sz_boxed_3834_; size_t v_i_boxed_3835_; lean_object* v_res_3836_; 
v_sz_boxed_3834_ = lean_unbox_usize(v_sz_3820_);
lean_dec(v_sz_3820_);
v_i_boxed_3835_ = lean_unbox_usize(v_i_3821_);
lean_dec(v_i_3821_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3_spec__7(v_init_3818_, v_as_3819_, v_sz_boxed_3834_, v_i_boxed_3835_, v_b_3822_, v___y_3823_, v___y_3824_, v___y_3825_, v___y_3826_, v___y_3827_, v___y_3828_, v___y_3829_, v___y_3830_, v___y_3831_, v___y_3832_);
v_res_3836_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3836_, 0, _res.v0);
}
lean_dec(v___y_3832_);
lean_dec_ref(v___y_3831_);
lean_dec(v___y_3830_);
lean_dec_ref(v___y_3829_);
lean_dec(v___y_3828_);
lean_dec_ref(v___y_3827_);
lean_dec(v___y_3826_);
lean_dec_ref(v___y_3825_);
lean_dec(v___y_3824_);
lean_dec(v___y_3823_);
lean_dec_ref(v_as_3819_);
lean_dec(v_init_3818_);
return v_res_3836_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3___boxed(lean_object* v_init_3837_, lean_object* v_n_3838_, lean_object* v_b_3839_, lean_object* v___y_3840_, lean_object* v___y_3841_, lean_object* v___y_3842_, lean_object* v___y_3843_, lean_object* v___y_3844_, lean_object* v___y_3845_, lean_object* v___y_3846_, lean_object* v___y_3847_, lean_object* v___y_3848_, lean_object* v___y_3849_, lean_object* v___y_3850_){
_start:
{
lean_object* v_res_3851_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3(v_init_3837_, v_n_3838_, v_b_3839_, v___y_3840_, v___y_3841_, v___y_3842_, v___y_3843_, v___y_3844_, v___y_3845_, v___y_3846_, v___y_3847_, v___y_3848_, v___y_3849_);
v_res_3851_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3851_, 0, _res.v0);
}
lean_dec(v___y_3849_);
lean_dec_ref(v___y_3848_);
lean_dec(v___y_3847_);
lean_dec_ref(v___y_3846_);
lean_dec(v___y_3845_);
lean_dec_ref(v___y_3844_);
lean_dec(v___y_3843_);
lean_dec_ref(v___y_3842_);
lean_dec(v___y_3841_);
lean_dec(v___y_3840_);
lean_dec_ref(v_n_3838_);
lean_dec(v_init_3837_);
return v_res_3851_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__4_spec__10(lean_object* v_as_3852_, size_t v_sz_3853_, size_t v_i_3854_, lean_object* v_b_3855_, lean_object* v___y_3856_, lean_object* v___y_3857_, lean_object* v___y_3858_, lean_object* v___y_3859_, lean_object* v___y_3860_, lean_object* v___y_3861_, lean_object* v___y_3862_, lean_object* v___y_3863_, lean_object* v___y_3864_, lean_object* v___y_3865_){
_start:
{
uint8_t v___x_3867_; 
v___x_3867_ = lean_usize_dec_lt(v_i_3854_, v_sz_3853_);
if (v___x_3867_ == 0)
{
uint8_t v_tag_3868_; 
v_tag_3868_ = 0;
struct lean_results_1 _res = {v_b_3855_, v_tag_3868_};
return _res;
}
else
{
lean_object* v_snd_3869_; lean_object* v___x_3871_; uint8_t v_isShared_3872_; uint8_t v_isSharedCheck_3888_; 
v_snd_3869_ = lean_ctor_get(v_b_3855_, 1);
v_isSharedCheck_3888_ = !lean_is_exclusive(v_b_3855_);
if (v_isSharedCheck_3888_ == 0)
{
lean_object* v_unused_3889_; 
v_unused_3889_ = lean_ctor_get(v_b_3855_, 0);
lean_dec(v_unused_3889_);
v___x_3871_ = v_b_3855_;
v_isShared_3872_ = v_isSharedCheck_3888_;
goto v_resetjp_3870_;
}
else
{
lean_inc(v_snd_3869_);
lean_dec(v_b_3855_);
v___x_3871_ = lean_box(0);
v_isShared_3872_ = v_isSharedCheck_3888_;
goto v_resetjp_3870_;
}
v_resetjp_3870_:
{
lean_object* v___x_3873_; lean_object* v_a_3874_; lean_object* v___x_3875_; lean_object* v___y_3876_; uint8_t v___y_3877_; 
v___x_3873_ = lean_box(0);
v_a_3874_ = lean_array_uget_borrowed(v_as_3852_, v_i_3854_);
v___x_3875_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0(v_snd_3869_, v_a_3874_, v___x_3875_, v___y_3856_, v___y_3857_, v___y_3858_, v___y_3859_, v___y_3860_, v___y_3861_, v___y_3862_, v___y_3863_, v___y_3864_, v___y_3865_);
v___y_3876_ = _res.v0;
v___y_3877_ = _res.v1;
}
if (v___y_3877_ == 0)
{
lean_object* v___x_3878_; lean_object* v___x_3879_; lean_object* v___x_3881_; 
lean_dec(v___y_3876_);
v___x_3878_ = lean_unsigned_to_nat(1u);
v___x_3879_ = lean_nat_add(v_snd_3869_, v___x_3878_);
lean_dec(v_snd_3869_);
if (v_isShared_3872_ == 0)
{
lean_ctor_set(v___x_3871_, 1, v___x_3879_);
lean_ctor_set(v___x_3871_, 0, v___x_3873_);
v___x_3881_ = v___x_3871_;
goto v_reusejp_3880_;
}
else
{
lean_object* v_reuseFailAlloc_3886_; 
v_reuseFailAlloc_3886_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3886_, 0, v___x_3873_);
lean_ctor_set(v_reuseFailAlloc_3886_, 1, v___x_3879_);
v___x_3881_ = v_reuseFailAlloc_3886_;
goto v_reusejp_3880_;
}
v_reusejp_3880_:
{
size_t v___x_3882_; size_t v___x_3883_; 
v___x_3882_ = ((size_t)1ULL);
v___x_3883_ = lean_usize_add(v_i_3854_, v___x_3882_);
v_i_3854_ = v___x_3883_;
v_b_3855_ = v___x_3881_;
goto _start;
}
}
else
{
uint8_t v_tag_3887_; 
lean_del_object(v___x_3871_);
lean_dec(v_snd_3869_);
v_tag_3887_ = 1;
struct lean_results_1 _res = {v___y_3876_, v_tag_3887_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__4_spec__10___boxed(lean_object* v_as_3890_, lean_object* v_sz_3891_, lean_object* v_i_3892_, lean_object* v_b_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_, lean_object* v___y_3901_, lean_object* v___y_3902_, lean_object* v___y_3903_, lean_object* v___y_3904_){
_start:
{
size_t v_sz_boxed_3905_; size_t v_i_boxed_3906_; lean_object* v_res_3907_; 
v_sz_boxed_3905_ = lean_unbox_usize(v_sz_3891_);
lean_dec(v_sz_3891_);
v_i_boxed_3906_ = lean_unbox_usize(v_i_3892_);
lean_dec(v_i_3892_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__4_spec__10(v_as_3890_, v_sz_boxed_3905_, v_i_boxed_3906_, v_b_3893_, v___y_3894_, v___y_3895_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_, v___y_3902_, v___y_3903_);
v_res_3907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3907_, 0, _res.v0);
}
lean_dec(v___y_3903_);
lean_dec_ref(v___y_3902_);
lean_dec(v___y_3901_);
lean_dec_ref(v___y_3900_);
lean_dec(v___y_3899_);
lean_dec_ref(v___y_3898_);
lean_dec(v___y_3897_);
lean_dec_ref(v___y_3896_);
lean_dec(v___y_3895_);
lean_dec(v___y_3894_);
lean_dec_ref(v_as_3890_);
return v_res_3907_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__4(lean_object* v_as_3908_, size_t v_sz_3909_, size_t v_i_3910_, lean_object* v_b_3911_, lean_object* v___y_3912_, lean_object* v___y_3913_, lean_object* v___y_3914_, lean_object* v___y_3915_, lean_object* v___y_3916_, lean_object* v___y_3917_, lean_object* v___y_3918_, lean_object* v___y_3919_, lean_object* v___y_3920_, lean_object* v___y_3921_){
_start:
{
uint8_t v___x_3923_; 
v___x_3923_ = lean_usize_dec_lt(v_i_3910_, v_sz_3909_);
if (v___x_3923_ == 0)
{
uint8_t v_tag_3924_; 
v_tag_3924_ = 0;
struct lean_results_1 _res = {v_b_3911_, v_tag_3924_};
return _res;
}
else
{
lean_object* v_snd_3925_; lean_object* v___x_3927_; uint8_t v_isShared_3928_; uint8_t v_isSharedCheck_3944_; 
v_snd_3925_ = lean_ctor_get(v_b_3911_, 1);
v_isSharedCheck_3944_ = !lean_is_exclusive(v_b_3911_);
if (v_isSharedCheck_3944_ == 0)
{
lean_object* v_unused_3945_; 
v_unused_3945_ = lean_ctor_get(v_b_3911_, 0);
lean_dec(v_unused_3945_);
v___x_3927_ = v_b_3911_;
v_isShared_3928_ = v_isSharedCheck_3944_;
goto v_resetjp_3926_;
}
else
{
lean_inc(v_snd_3925_);
lean_dec(v_b_3911_);
v___x_3927_ = lean_box(0);
v_isShared_3928_ = v_isSharedCheck_3944_;
goto v_resetjp_3926_;
}
v_resetjp_3926_:
{
lean_object* v___x_3929_; lean_object* v_a_3930_; lean_object* v___x_3931_; lean_object* v___y_3932_; uint8_t v___y_3933_; 
v___x_3929_ = lean_box(0);
v_a_3930_ = lean_array_uget_borrowed(v_as_3908_, v_i_3910_);
v___x_3931_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__0(v_snd_3925_, v_a_3930_, v___x_3931_, v___y_3912_, v___y_3913_, v___y_3914_, v___y_3915_, v___y_3916_, v___y_3917_, v___y_3918_, v___y_3919_, v___y_3920_, v___y_3921_);
v___y_3932_ = _res.v0;
v___y_3933_ = _res.v1;
}
if (v___y_3933_ == 0)
{
lean_object* v___x_3934_; lean_object* v___x_3935_; lean_object* v___x_3937_; 
lean_dec(v___y_3932_);
v___x_3934_ = lean_unsigned_to_nat(1u);
v___x_3935_ = lean_nat_add(v_snd_3925_, v___x_3934_);
lean_dec(v_snd_3925_);
if (v_isShared_3928_ == 0)
{
lean_ctor_set(v___x_3927_, 1, v___x_3935_);
lean_ctor_set(v___x_3927_, 0, v___x_3929_);
v___x_3937_ = v___x_3927_;
goto v_reusejp_3936_;
}
else
{
lean_object* v_reuseFailAlloc_3942_; 
v_reuseFailAlloc_3942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3942_, 0, v___x_3929_);
lean_ctor_set(v_reuseFailAlloc_3942_, 1, v___x_3935_);
v___x_3937_ = v_reuseFailAlloc_3942_;
goto v_reusejp_3936_;
}
v_reusejp_3936_:
{
size_t v___x_3938_; size_t v___x_3939_; 
v___x_3938_ = ((size_t)1ULL);
v___x_3939_ = lean_usize_add(v_i_3910_, v___x_3938_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__4_spec__10(v_as_3908_, v_sz_3909_, v___x_3939_, v___x_3937_, v___y_3912_, v___y_3913_, v___y_3914_, v___y_3915_, v___y_3916_, v___y_3917_, v___y_3918_, v___y_3919_, v___y_3920_, v___y_3921_);
}
}
else
{
uint8_t v_tag_3943_; 
lean_del_object(v___x_3927_);
lean_dec(v_snd_3925_);
v_tag_3943_ = 1;
struct lean_results_1 _res = {v___y_3932_, v_tag_3943_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__4___boxed(lean_object* v_as_3946_, lean_object* v_sz_3947_, lean_object* v_i_3948_, lean_object* v_b_3949_, lean_object* v___y_3950_, lean_object* v___y_3951_, lean_object* v___y_3952_, lean_object* v___y_3953_, lean_object* v___y_3954_, lean_object* v___y_3955_, lean_object* v___y_3956_, lean_object* v___y_3957_, lean_object* v___y_3958_, lean_object* v___y_3959_, lean_object* v___y_3960_){
_start:
{
size_t v_sz_boxed_3961_; size_t v_i_boxed_3962_; lean_object* v_res_3963_; 
v_sz_boxed_3961_ = lean_unbox_usize(v_sz_3947_);
lean_dec(v_sz_3947_);
v_i_boxed_3962_ = lean_unbox_usize(v_i_3948_);
lean_dec(v_i_3948_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__4(v_as_3946_, v_sz_boxed_3961_, v_i_boxed_3962_, v_b_3949_, v___y_3950_, v___y_3951_, v___y_3952_, v___y_3953_, v___y_3954_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_, v___y_3959_);
v_res_3963_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3963_, 0, _res.v0);
}
lean_dec(v___y_3959_);
lean_dec_ref(v___y_3958_);
lean_dec(v___y_3957_);
lean_dec_ref(v___y_3956_);
lean_dec(v___y_3955_);
lean_dec_ref(v___y_3954_);
lean_dec(v___y_3953_);
lean_dec_ref(v___y_3952_);
lean_dec(v___y_3951_);
lean_dec(v___y_3950_);
lean_dec_ref(v_as_3946_);
return v_res_3963_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1(lean_object* v_t_3964_, lean_object* v_init_3965_, lean_object* v___y_3966_, lean_object* v___y_3967_, lean_object* v___y_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_){
_start:
{
lean_object* v_root_3977_; lean_object* v_tail_3978_; lean_object* v___y_3979_; uint8_t v___y_3980_; 
v_root_3977_ = lean_ctor_get(v_t_3964_, 0);
v_tail_3978_ = lean_ctor_get(v_t_3964_, 1);
lean_inc(v_init_3965_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__3(v_init_3965_, v_root_3977_, v_init_3965_, v___y_3966_, v___y_3967_, v___y_3968_, v___y_3969_, v___y_3970_, v___y_3971_, v___y_3972_, v___y_3973_, v___y_3974_, v___y_3975_);
v___y_3979_ = _res.v0;
v___y_3980_ = _res.v1;
}
lean_dec(v_init_3965_);
if (v___y_3980_ == 0)
{
if (lean_obj_tag(v___y_3979_) == 0)
{
lean_object* v_a_3981_; uint8_t v_tag_3982_; 
v_a_3981_ = lean_ctor_get(v___y_3979_, 0);
lean_inc(v_a_3981_);
lean_dec_ref_known(v___y_3979_, 1);
v_tag_3982_ = 0;
struct lean_results_1 _res = {v_a_3981_, v_tag_3982_};
return _res;
}
else
{
lean_object* v_a_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; size_t v_sz_3986_; size_t v___x_3987_; lean_object* v___y_3988_; uint8_t v___y_3989_; 
v_a_3983_ = lean_ctor_get(v___y_3979_, 0);
lean_inc(v_a_3983_);
lean_dec_ref_known(v___y_3979_, 1);
v___x_3984_ = lean_box(0);
v___x_3985_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3985_, 0, v___x_3984_);
lean_ctor_set(v___x_3985_, 1, v_a_3983_);
v_sz_3986_ = lean_array_size(v_tail_3978_);
v___x_3987_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1_spec__4(v_tail_3978_, v_sz_3986_, v___x_3987_, v___x_3985_, v___y_3966_, v___y_3967_, v___y_3968_, v___y_3969_, v___y_3970_, v___y_3971_, v___y_3972_, v___y_3973_, v___y_3974_, v___y_3975_);
v___y_3988_ = _res.v0;
v___y_3989_ = _res.v1;
}
if (v___y_3989_ == 0)
{
lean_object* v_fst_3990_; 
v_fst_3990_ = lean_ctor_get(v___y_3988_, 0);
if (!lean_is_scalar(v_fst_3990_))
{
lean_object* v_val_3993_; uint8_t v_tag_3994_; 
lean_inc_ref(v_fst_3990_);
lean_dec(v___y_3988_);
v_val_3993_ = lean_ctor_get(v_fst_3990_, 0);
lean_inc(v_val_3993_);
lean_dec_ref_known(v_fst_3990_, 1);
v_tag_3994_ = 0;
struct lean_results_1 _res = {v_val_3993_, v_tag_3994_};
return _res;
}
else
{
lean_object* v_snd_3991_; uint8_t v_tag_3992_; 
v_snd_3991_ = lean_ctor_get(v___y_3988_, 1);
lean_inc(v_snd_3991_);
lean_dec(v___y_3988_);
v_tag_3992_ = 0;
struct lean_results_1 _res = {v_snd_3991_, v_tag_3992_};
return _res;
}
}
else
{
uint8_t v_tag_3995_; 
v_tag_3995_ = 1;
struct lean_results_1 _res = {v___y_3988_, v_tag_3995_};
return _res;
}
}
}
else
{
uint8_t v_tag_3996_; 
v_tag_3996_ = 1;
struct lean_results_1 _res = {v___y_3979_, v_tag_3996_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1___boxed(lean_object* v_t_3997_, lean_object* v_init_3998_, lean_object* v___y_3999_, lean_object* v___y_4000_, lean_object* v___y_4001_, lean_object* v___y_4002_, lean_object* v___y_4003_, lean_object* v___y_4004_, lean_object* v___y_4005_, lean_object* v___y_4006_, lean_object* v___y_4007_, lean_object* v___y_4008_, lean_object* v___y_4009_){
_start:
{
lean_object* v_res_4010_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1(v_t_3997_, v_init_3998_, v___y_3999_, v___y_4000_, v___y_4001_, v___y_4002_, v___y_4003_, v___y_4004_, v___y_4005_, v___y_4006_, v___y_4007_, v___y_4008_);
v_res_4010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4010_, 0, _res.v0);
}
lean_dec(v___y_4008_);
lean_dec_ref(v___y_4007_);
lean_dec(v___y_4006_);
lean_dec_ref(v___y_4005_);
lean_dec(v___y_4004_);
lean_dec_ref(v___y_4003_);
lean_dec(v___y_4002_);
lean_dec_ref(v___y_4001_);
lean_dec(v___y_4000_);
lean_dec(v___y_3999_);
lean_dec_ref(v_t_3997_);
return v_res_4010_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___closed__2(void){
_start:
{
lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; 
v___x_4013_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___closed__1));
v___x_4014_ = lean_unsigned_to_nat(2u);
v___x_4015_ = lean_unsigned_to_nat(104u);
v___x_4016_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___closed__0));
v___x_4017_ = ((lean_object*)(l_Int_Internal_Linear_Poly_checkNoElimVars___closed__0));
v___x_4018_ = l_mkPanicMessageWithDecl(v___x_4017_, v___x_4016_, v___x_4015_, v___x_4014_, v___x_4013_);
return v___x_4018_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs(lean_object* v_a_4019_, lean_object* v_a_4020_, lean_object* v_a_4021_, lean_object* v_a_4022_, lean_object* v_a_4023_, lean_object* v_a_4024_, lean_object* v_a_4025_, lean_object* v_a_4026_, lean_object* v_a_4027_, lean_object* v_a_4028_){
_start:
{
lean_object* v___y_4030_; uint8_t v___y_4031_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_4019_, v_a_4027_);
v___y_4030_ = _res.v0;
v___y_4031_ = _res.v1;
}
if (v___y_4031_ == 0)
{
lean_object* v_vars_4032_; lean_object* v_diseqs_4033_; lean_object* v_size_4034_; lean_object* v_size_4035_; uint8_t v___x_4036_; 
v_vars_4032_ = lean_ctor_get(v___y_4030_, 0);
lean_inc_ref(v_vars_4032_);
v_diseqs_4033_ = lean_ctor_get(v___y_4030_, 8);
lean_inc_ref(v_diseqs_4033_);
lean_dec(v___y_4030_);
v_size_4034_ = lean_ctor_get(v_vars_4032_, 2);
lean_inc(v_size_4034_);
lean_dec_ref(v_vars_4032_);
v_size_4035_ = lean_ctor_get(v_diseqs_4033_, 2);
v___x_4036_ = lean_nat_dec_eq(v_size_4034_, v_size_4035_);
lean_dec(v_size_4034_);
if (v___x_4036_ == 0)
{
lean_object* v___x_4037_; 
lean_dec_ref(v_diseqs_4033_);
v___x_4037_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___closed__2, &l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___closed__2_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___closed__2);
return l_panic___at___00Int_Internal_Linear_Poly_checkNoElimVars_spec__0(v___x_4037_, v_a_4019_, v_a_4020_, v_a_4021_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_);
}
else
{
lean_object* v___x_4040_; lean_object* v___y_4041_; uint8_t v___y_4042_; 
v___x_4040_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs_spec__1(v_diseqs_4033_, v___x_4040_, v_a_4019_, v_a_4020_, v_a_4021_, v_a_4022_, v_a_4023_, v_a_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_);
v___y_4041_ = _res.v0;
v___y_4042_ = _res.v1;
}
lean_dec_ref(v_diseqs_4033_);
if (v___y_4042_ == 0)
{
lean_object* v___x_4043_; uint8_t v_tag_4044_; 
lean_dec(v___y_4041_);
v___x_4043_ = lean_box(0);
v_tag_4044_ = 0;
struct lean_results_1 _res = {v___x_4043_, v_tag_4044_};
return _res;
}
else
{
uint8_t v_tag_4045_; 
v_tag_4045_ = 1;
struct lean_results_1 _res = {v___y_4041_, v_tag_4045_};
return _res;
}
}
}
else
{
uint8_t v_tag_4046_; 
v_tag_4046_ = 1;
struct lean_results_1 _res = {v___y_4030_, v_tag_4046_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs___boxed(lean_object* v_a_4047_, lean_object* v_a_4048_, lean_object* v_a_4049_, lean_object* v_a_4050_, lean_object* v_a_4051_, lean_object* v_a_4052_, lean_object* v_a_4053_, lean_object* v_a_4054_, lean_object* v_a_4055_, lean_object* v_a_4056_, lean_object* v_a_4057_){
_start:
{
lean_object* v_res_4058_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs(v_a_4047_, v_a_4048_, v_a_4049_, v_a_4050_, v_a_4051_, v_a_4052_, v_a_4053_, v_a_4054_, v_a_4055_, v_a_4056_);
v_res_4058_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4058_, 0, _res.v0);
}
lean_dec(v_a_4056_);
lean_dec_ref(v_a_4055_);
lean_dec(v_a_4054_);
lean_dec_ref(v_a_4053_);
lean_dec(v_a_4052_);
lean_dec_ref(v_a_4051_);
lean_dec(v_a_4050_);
lean_dec_ref(v_a_4049_);
lean_dec(v_a_4048_);
lean_dec(v_a_4047_);
return v_res_4058_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(lean_object* v_a_4059_, lean_object* v_a_4060_, lean_object* v_a_4061_, lean_object* v_a_4062_, lean_object* v_a_4063_, lean_object* v_a_4064_, lean_object* v_a_4065_, lean_object* v_a_4066_, lean_object* v_a_4067_, lean_object* v_a_4068_){
_start:
{
lean_object* v___y_4070_; uint8_t v___y_4071_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkVars(v_a_4059_, v_a_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_, v_a_4067_, v_a_4068_);
v___y_4070_ = _res.v0;
v___y_4071_ = _res.v1;
}
if (v___y_4071_ == 0)
{
lean_object* v___y_4072_; uint8_t v___y_4073_; 
lean_dec(v___y_4070_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkDvds(v_a_4059_, v_a_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_, v_a_4067_, v_a_4068_);
v___y_4072_ = _res.v0;
v___y_4073_ = _res.v1;
}
if (v___y_4073_ == 0)
{
lean_object* v___y_4074_; uint8_t v___y_4075_; 
lean_dec(v___y_4072_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkLowers(v_a_4059_, v_a_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_, v_a_4067_, v_a_4068_);
v___y_4074_ = _res.v0;
v___y_4075_ = _res.v1;
}
if (v___y_4075_ == 0)
{
lean_object* v___y_4076_; uint8_t v___y_4077_; 
lean_dec(v___y_4074_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkUppers(v_a_4059_, v_a_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_, v_a_4067_, v_a_4068_);
v___y_4076_ = _res.v0;
v___y_4077_ = _res.v1;
}
if (v___y_4077_ == 0)
{
lean_object* v___y_4078_; uint8_t v___y_4079_; 
lean_dec(v___y_4076_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkElimEqs(v_a_4059_, v_a_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_, v_a_4067_, v_a_4068_);
v___y_4078_ = _res.v0;
v___y_4079_ = _res.v1;
}
if (v___y_4079_ == 0)
{
lean_object* v___y_4080_; uint8_t v___y_4081_; 
lean_dec(v___y_4078_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkElimStack(v_a_4059_, v_a_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_, v_a_4067_, v_a_4068_);
v___y_4080_ = _res.v0;
v___y_4081_ = _res.v1;
}
if (v___y_4081_ == 0)
{
lean_dec(v___y_4080_);
return l_Lean_Meta_Grind_Arith_Cutsat_checkDiseqCnstrs(v_a_4059_, v_a_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_, v_a_4065_, v_a_4066_, v_a_4067_, v_a_4068_);
}
else
{
struct lean_results_1 _res = {v___y_4080_, v___y_4081_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_4078_, v___y_4079_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_4076_, v___y_4077_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_4074_, v___y_4075_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_4072_, v___y_4073_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_4070_, v___y_4071_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants___boxed(lean_object* v_a_4084_, lean_object* v_a_4085_, lean_object* v_a_4086_, lean_object* v_a_4087_, lean_object* v_a_4088_, lean_object* v_a_4089_, lean_object* v_a_4090_, lean_object* v_a_4091_, lean_object* v_a_4092_, lean_object* v_a_4093_, lean_object* v_a_4094_){
_start:
{
lean_object* v_res_4095_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkInvariants(v_a_4084_, v_a_4085_, v_a_4086_, v_a_4087_, v_a_4088_, v_a_4089_, v_a_4090_, v_a_4091_, v_a_4092_, v_a_4093_);
v_res_4095_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4095_, 0, _res.v0);
}
lean_dec(v_a_4093_);
lean_dec_ref(v_a_4092_);
lean_dec(v_a_4091_);
lean_dec_ref(v_a_4090_);
lean_dec(v_a_4089_);
lean_dec_ref(v_a_4088_);
lean_dec(v_a_4087_);
lean_dec_ref(v_a_4086_);
lean_dec(v_a_4085_);
lean_dec(v_a_4084_);
return v_res_4095_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Inv(builtin);
}
#ifdef __cplusplus
}
#endif
