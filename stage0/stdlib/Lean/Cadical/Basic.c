// Lean compiler output
// Module: Lean.Cadical.Basic
// Imports: import Lean.Cadical.Internal public import Std.Internal.Sat.CNF.Basic public import Init.Data.SInt.Basic public import Init.System.IO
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
uint32_t lean_int32_of_nat(lean_object*);
lean_object* lean_int32_to_int(uint32_t);
lean_object* l_Int_toNat(lean_object*);
uint8_t lean_cadical_solver_is_valid_option(lean_object*);
uint16_t lean_cadical_solver_state(lean_object*);
uint8_t lean_uint16_dec_eq(uint16_t, uint16_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint32_t lean_cadical_solver_val(lean_object*, uint32_t);
uint8_t lean_int32_dec_eq(uint32_t, uint32_t);
extern lean_object* l_instMonadBaseIO;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
uint16_t lean_uint16_land(uint16_t, uint16_t);
lean_object* l_BitVec_ofNat(lean_object*, lean_object*);
uint16_t lean_uint16_of_nat_mk(lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_cadical_solver_new();
uint8_t lean_cadical_solver_is_preprocessing_option(lean_object*);
lean_object* lean_cadical_solver_configurations();
lean_object* lean_cadical_solver_assume(lean_object*, uint32_t);
uint32_t lean_int32_neg(uint32_t);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_instInhabitedError;
lean_object* l_instInhabitedEIO___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_cadical_solver_resources(lean_object*);
uint8_t lean_cadical_solver_is_valid_configuration(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_cadical_solver_inconsistent(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_cadical_solver_add(lean_object*, uint32_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_byte_array_uget(lean_object*, size_t);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint64_t lean_uint16_to_uint64(uint16_t);
uint8_t lean_cadical_solver_status(lean_object*);
uint8_t lean_cadical_solver_set_long_option(lean_object*, lean_object*);
uint8_t lean_cadical_solver_set(lean_object*, lean_object*, uint32_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_cadical_solver_get(lean_object*, lean_object*);
lean_object* lean_cadical_solver_terminate(lean_object*);
uint8_t lean_cadical_solver_configure(lean_object*, lean_object*);
lean_object* lean_cadical_solver_statistics(lean_object*);
uint8_t lean_cadical_solver_is_valid_long_option(lean_object*);
uint8_t lean_cadical_solver_solve_with_terminator(lean_object*, lean_object*);
uint8_t lean_cadical_solver_solve(lean_object*);
lean_object* lean_cadical_solver_reset_assumptions(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
LEAN_EXPORT uint16_t l_Lean_Cadical_instInhabitedState_default;
LEAN_EXPORT uint16_t l_Lean_Cadical_instInhabitedState;
LEAN_EXPORT uint8_t l_Lean_Cadical_instDecidableEqState_decEq(uint16_t, uint16_t);
LEAN_EXPORT lean_object* l_Lean_Cadical_instDecidableEqState_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Cadical_instDecidableEqState(uint16_t, uint16_t);
LEAN_EXPORT lean_object* l_Lean_Cadical_instDecidableEqState___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Cadical_instHashableState_hash(uint16_t);
LEAN_EXPORT lean_object* l_Lean_Cadical_instHashableState_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Cadical_instHashableState___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Cadical_instHashableState_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Cadical_instHashableState___closed__0 = (const lean_object*)&l_Lean_Cadical_instHashableState___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Cadical_instHashableState = (const lean_object*)&l_Lean_Cadical_instHashableState___closed__0_value;
LEAN_EXPORT uint16_t l_Lean_Cadical_State_initializing;
LEAN_EXPORT uint16_t l_Lean_Cadical_State_configuring;
LEAN_EXPORT uint16_t l_Lean_Cadical_State_steady;
LEAN_EXPORT uint16_t l_Lean_Cadical_State_adding;
LEAN_EXPORT uint16_t l_Lean_Cadical_State_solving;
LEAN_EXPORT uint16_t l_Lean_Cadical_State_satisfied;
LEAN_EXPORT uint16_t l_Lean_Cadical_State_unsatisfied;
LEAN_EXPORT uint16_t l_Lean_Cadical_State_deleting;
LEAN_EXPORT uint16_t l_Lean_Cadical_State_inconclusive;
LEAN_EXPORT uint16_t l___private_Lean_Cadical_Basic_0__Lean_Cadical_State_ready;
LEAN_EXPORT uint16_t l___private_Lean_Cadical_Basic_0__Lean_Cadical_State_valid;
LEAN_EXPORT uint16_t l___private_Lean_Cadical_Basic_0__Lean_Cadical_State_invalid;
static lean_once_cell_t l_Lean_Cadical_State_isReady___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Cadical_State_isReady___closed__0;
static lean_once_cell_t l_Lean_Cadical_State_isReady___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint16_t l_Lean_Cadical_State_isReady___closed__1;
LEAN_EXPORT uint8_t l_Lean_Cadical_State_isReady(uint16_t);
LEAN_EXPORT lean_object* l_Lean_Cadical_State_isReady___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Cadical_State_isValid(uint16_t);
LEAN_EXPORT lean_object* l_Lean_Cadical_State_isValid___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Cadical_State_isInvalid(uint16_t);
LEAN_EXPORT lean_object* l_Lean_Cadical_State_isInvalid___boxed(lean_object*);
static const lean_string_object l_Lean_Cadical_State_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "INVALID_STATE"};
static const lean_object* l_Lean_Cadical_State_toString___closed__0 = (const lean_object*)&l_Lean_Cadical_State_toString___closed__0_value;
static const lean_string_object l_Lean_Cadical_State_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "INCONCLUSIVE"};
static const lean_object* l_Lean_Cadical_State_toString___closed__1 = (const lean_object*)&l_Lean_Cadical_State_toString___closed__1_value;
static const lean_string_object l_Lean_Cadical_State_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "UNSATISFIED"};
static const lean_object* l_Lean_Cadical_State_toString___closed__2 = (const lean_object*)&l_Lean_Cadical_State_toString___closed__2_value;
static const lean_string_object l_Lean_Cadical_State_toString___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "SATISFIED"};
static const lean_object* l_Lean_Cadical_State_toString___closed__3 = (const lean_object*)&l_Lean_Cadical_State_toString___closed__3_value;
static const lean_string_object l_Lean_Cadical_State_toString___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "SOLVING"};
static const lean_object* l_Lean_Cadical_State_toString___closed__4 = (const lean_object*)&l_Lean_Cadical_State_toString___closed__4_value;
static const lean_string_object l_Lean_Cadical_State_toString___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ADDING"};
static const lean_object* l_Lean_Cadical_State_toString___closed__5 = (const lean_object*)&l_Lean_Cadical_State_toString___closed__5_value;
static const lean_string_object l_Lean_Cadical_State_toString___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "STEADY"};
static const lean_object* l_Lean_Cadical_State_toString___closed__6 = (const lean_object*)&l_Lean_Cadical_State_toString___closed__6_value;
static const lean_string_object l_Lean_Cadical_State_toString___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "CONFIGURING"};
static const lean_object* l_Lean_Cadical_State_toString___closed__7 = (const lean_object*)&l_Lean_Cadical_State_toString___closed__7_value;
static const lean_string_object l_Lean_Cadical_State_toString___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "INITIALIZING"};
static const lean_object* l_Lean_Cadical_State_toString___closed__8 = (const lean_object*)&l_Lean_Cadical_State_toString___closed__8_value;
LEAN_EXPORT lean_object* l_Lean_Cadical_State_toString(uint16_t);
LEAN_EXPORT lean_object* l_Lean_Cadical_State_toString___boxed(lean_object*);
static const lean_closure_object l_Lean_Cadical_State_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Cadical_State_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Cadical_State_instToString___closed__0 = (const lean_object*)&l_Lean_Cadical_State_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Cadical_State_instToString = (const lean_object*)&l_Lean_Cadical_State_instToString___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_satisfiable_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_satisfiable_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_satisfiable_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_satisfiable_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unsatisfiable_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unsatisfiable_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unsatisfiable_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unsatisfiable_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unknown_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unknown_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unknown_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unknown_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Cadical_instInhabitedStatus_default;
LEAN_EXPORT uint8_t l_Lean_Cadical_instInhabitedStatus;
LEAN_EXPORT uint8_t l_Lean_Cadical_Status_ofNat(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_ofNat___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Cadical_instDecidableEqStatus(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Cadical_instDecidableEqStatus___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Cadical_instHashableStatus_hash(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Cadical_instHashableStatus_hash___boxed(lean_object*);
static const lean_closure_object l_Lean_Cadical_instHashableStatus___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Cadical_instHashableStatus_hash___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Cadical_instHashableStatus___closed__0 = (const lean_object*)&l_Lean_Cadical_instHashableStatus___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Cadical_instHashableStatus = (const lean_object*)&l_Lean_Cadical_instHashableStatus___closed__0_value;
static const lean_string_object l_Lean_Cadical_instReprStatus_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Cadical.Status.satisfiable"};
static const lean_object* l_Lean_Cadical_instReprStatus_repr___closed__0 = (const lean_object*)&l_Lean_Cadical_instReprStatus_repr___closed__0_value;
static const lean_ctor_object l_Lean_Cadical_instReprStatus_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Cadical_instReprStatus_repr___closed__0_value)}};
static const lean_object* l_Lean_Cadical_instReprStatus_repr___closed__1 = (const lean_object*)&l_Lean_Cadical_instReprStatus_repr___closed__1_value;
static const lean_string_object l_Lean_Cadical_instReprStatus_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Cadical.Status.unsatisfiable"};
static const lean_object* l_Lean_Cadical_instReprStatus_repr___closed__2 = (const lean_object*)&l_Lean_Cadical_instReprStatus_repr___closed__2_value;
static const lean_ctor_object l_Lean_Cadical_instReprStatus_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Cadical_instReprStatus_repr___closed__2_value)}};
static const lean_object* l_Lean_Cadical_instReprStatus_repr___closed__3 = (const lean_object*)&l_Lean_Cadical_instReprStatus_repr___closed__3_value;
static const lean_string_object l_Lean_Cadical_instReprStatus_repr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "Lean.Cadical.Status.unknown"};
static const lean_object* l_Lean_Cadical_instReprStatus_repr___closed__4 = (const lean_object*)&l_Lean_Cadical_instReprStatus_repr___closed__4_value;
static const lean_ctor_object l_Lean_Cadical_instReprStatus_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Cadical_instReprStatus_repr___closed__4_value)}};
static const lean_object* l_Lean_Cadical_instReprStatus_repr___closed__5 = (const lean_object*)&l_Lean_Cadical_instReprStatus_repr___closed__5_value;
static lean_once_cell_t l_Lean_Cadical_instReprStatus_repr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Cadical_instReprStatus_repr___closed__6;
static lean_once_cell_t l_Lean_Cadical_instReprStatus_repr___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Cadical_instReprStatus_repr___closed__7;
LEAN_EXPORT lean_object* l_Lean_Cadical_instReprStatus_repr(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_instReprStatus_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Cadical_instReprStatus___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Cadical_instReprStatus_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Cadical_instReprStatus___closed__0 = (const lean_object*)&l_Lean_Cadical_instReprStatus___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Cadical_instReprStatus = (const lean_object*)&l_Lean_Cadical_instReprStatus___closed__0_value;
static lean_once_cell_t l_Lean_Cadical_Status_toInt32___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint32_t l_Lean_Cadical_Status_toInt32___closed__0;
static lean_once_cell_t l_Lean_Cadical_Status_toInt32___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint32_t l_Lean_Cadical_Status_toInt32___closed__1;
static lean_once_cell_t l_Lean_Cadical_Status_toInt32___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static uint32_t l_Lean_Cadical_Status_toInt32___closed__2;
LEAN_EXPORT uint32_t l_Lean_Cadical_Status_toInt32(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_toInt32___boxed(lean_object*);
static const lean_string_object l_Lean_Cadical_Status_toString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "SAT"};
static const lean_object* l_Lean_Cadical_Status_toString___closed__0 = (const lean_object*)&l_Lean_Cadical_Status_toString___closed__0_value;
static const lean_string_object l_Lean_Cadical_Status_toString___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "UNSAT"};
static const lean_object* l_Lean_Cadical_Status_toString___closed__1 = (const lean_object*)&l_Lean_Cadical_Status_toString___closed__1_value;
static const lean_string_object l_Lean_Cadical_Status_toString___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "UNKNOWN"};
static const lean_object* l_Lean_Cadical_Status_toString___closed__2 = (const lean_object*)&l_Lean_Cadical_Status_toString___closed__2_value;
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_toString(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_toString___boxed(lean_object*);
static const lean_closure_object l_Lean_Cadical_Status_instToString___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Cadical_Status_toString___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Cadical_Status_instToString___closed__0 = (const lean_object*)&l_Lean_Cadical_Status_instToString___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Cadical_Status_instToString = (const lean_object*)&l_Lean_Cadical_Status_instToString___closed__0_value;
LEAN_EXPORT uint8_t l___private_Lean_Cadical_Basic_0__Lean_Cadical_Status_ofInternal(uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Cadical_Basic_0__Lean_Cadical_Status_ofInternal___boxed(lean_object*);
static lean_once_cell_t l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint32_t l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__0;
static lean_once_cell_t l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__1;
static lean_once_cell_t l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__2;
static const lean_string_object l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Literal {lit} too large for SAT API"};
static const lean_object* l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__3 = (const lean_object*)&l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__3_value;
static const lean_ctor_object l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 18}, .m_objs = {((lean_object*)&l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__3_value)}};
static const lean_object* l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__4 = (const lean_object*)&l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_new();
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_new___boxed(lean_object*);
LEAN_EXPORT uint16_t l_Lean_Cadical_Solver_state(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_state___boxed(lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Cadical_Solver_clause_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Cadical_Solver_clause_spec__1___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Cadical_Solver_clause_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Cadical_Solver_clause_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_CNF_Basic_0__Std_Internal_Sat_CNF_Clause_forIn_x27ImplUnsafe_loop___at___00Lean_Cadical_Solver_clause_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_CNF_Basic_0__Std_Internal_Sat_CNF_Clause_forIn_x27ImplUnsafe_loop___at___00Lean_Cadical_Solver_clause_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Cadical_Solver_clause___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Lean.Cadical.Basic"};
static const lean_object* l_Lean_Cadical_Solver_clause___closed__0 = (const lean_object*)&l_Lean_Cadical_Solver_clause___closed__0_value;
static const lean_string_object l_Lean_Cadical_Solver_clause___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Cadical.Solver.clause"};
static const lean_object* l_Lean_Cadical_Solver_clause___closed__1 = (const lean_object*)&l_Lean_Cadical_Solver_clause___closed__1_value;
static const lean_string_object l_Lean_Cadical_Solver_clause___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 97, .m_capacity = 97, .m_length = 96, .m_data = "assertion violation: ( __do_lift._@.Lean.Cadical.Basic.3562234251._hygCtx._hyg.11.0 ).isValid\n  "};
static const lean_object* l_Lean_Cadical_Solver_clause___closed__2 = (const lean_object*)&l_Lean_Cadical_Solver_clause___closed__2_value;
static lean_once_cell_t l_Lean_Cadical_Solver_clause___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Cadical_Solver_clause___closed__3;
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_clause(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_clause___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_inconsistent(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_inconsistent___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Cadical_Solver_assume___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Cadical.Solver.assume"};
static const lean_object* l_Lean_Cadical_Solver_assume___closed__0 = (const lean_object*)&l_Lean_Cadical_Solver_assume___closed__0_value;
static const lean_string_object l_Lean_Cadical_Solver_assume___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 97, .m_capacity = 97, .m_length = 96, .m_data = "assertion violation: ( __do_lift._@.Lean.Cadical.Basic.3174909903._hygCtx._hyg.11.0 ).isReady\n  "};
static const lean_object* l_Lean_Cadical_Solver_assume___closed__1 = (const lean_object*)&l_Lean_Cadical_Solver_assume___closed__1_value;
static lean_once_cell_t l_Lean_Cadical_Solver_assume___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Cadical_Solver_assume___closed__2;
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_assume(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_assume___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Cadical_Solver_solve_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Cadical_Solver_solve_spec__0___closed__0;
LEAN_EXPORT uint8_t l_panic___at___00Lean_Cadical_Solver_solve_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Cadical_Solver_solve_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Cadical_Solver_solve___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Lean.Cadical.Solver.solve"};
static const lean_object* l_Lean_Cadical_Solver_solve___closed__0 = (const lean_object*)&l_Lean_Cadical_Solver_solve___closed__0_value;
static const lean_string_object l_Lean_Cadical_Solver_solve___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 96, .m_capacity = 96, .m_length = 95, .m_data = "assertion violation: ( __do_lift._@.Lean.Cadical.Basic.3198481143._hygCtx._hyg.9.0 ).isReady\n  "};
static const lean_object* l_Lean_Cadical_Solver_solve___closed__1 = (const lean_object*)&l_Lean_Cadical_Solver_solve___closed__1_value;
static lean_once_cell_t l_Lean_Cadical_Solver_solve___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Cadical_Solver_solve___closed__2;
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_solve(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_solve___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Cadical_Solver_solveWithTerminator___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Lean.Cadical.Solver.solveWithTerminator"};
static const lean_object* l_Lean_Cadical_Solver_solveWithTerminator___closed__0 = (const lean_object*)&l_Lean_Cadical_Solver_solveWithTerminator___closed__0_value;
static const lean_string_object l_Lean_Cadical_Solver_solveWithTerminator___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 97, .m_capacity = 97, .m_length = 96, .m_data = "assertion violation: ( __do_lift._@.Lean.Cadical.Basic.3801630527._hygCtx._hyg.11.0 ).isReady\n  "};
static const lean_object* l_Lean_Cadical_Solver_solveWithTerminator___closed__1 = (const lean_object*)&l_Lean_Cadical_Solver_solveWithTerminator___closed__1_value;
static lean_once_cell_t l_Lean_Cadical_Solver_solveWithTerminator___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Cadical_Solver_solveWithTerminator___closed__2;
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_solveWithTerminator(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_solveWithTerminator___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Cadical_Solver_val___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "State should be "};
static const lean_object* l_Lean_Cadical_Solver_val___closed__0 = (const lean_object*)&l_Lean_Cadical_Solver_val___closed__0_value;
static lean_once_cell_t l_Lean_Cadical_Solver_val___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Cadical_Solver_val___closed__1;
static lean_once_cell_t l_Lean_Cadical_Solver_val___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Cadical_Solver_val___closed__2;
static const lean_string_object l_Lean_Cadical_Solver_val___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = " but is "};
static const lean_object* l_Lean_Cadical_Solver_val___closed__3 = (const lean_object*)&l_Lean_Cadical_Solver_val___closed__3_value;
static lean_once_cell_t l_Lean_Cadical_Solver_val___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Cadical_Solver_val___closed__4;
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_val(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_val___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_resetAssumptions(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_resetAssumptions___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_status(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_status___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_isValidOption(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_isValidOption___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_isPreprocessingOption(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_isPreprocessingOption___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_isValidLongOption(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_isValidLongOption___boxed(lean_object*);
LEAN_EXPORT uint32_t l_Lean_Cadical_Solver_getOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_getOption___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Cadical_Solver_setOption_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Cadical_Solver_setOption_spec__0___closed__0;
LEAN_EXPORT uint8_t l_panic___at___00Lean_Cadical_Solver_setOption_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Cadical_Solver_setOption_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Cadical_Solver_setOption___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.Cadical.Solver.setOption"};
static const lean_object* l_Lean_Cadical_Solver_setOption___closed__0 = (const lean_object*)&l_Lean_Cadical_Solver_setOption___closed__0_value;
static const lean_string_object l_Lean_Cadical_Solver_setOption___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 105, .m_capacity = 105, .m_length = 104, .m_data = "assertion violation: ( __do_lift._@.Lean.Cadical.Basic.2432095391._hygCtx._hyg.11.0 ) == .configuring\n  "};
static const lean_object* l_Lean_Cadical_Solver_setOption___closed__1 = (const lean_object*)&l_Lean_Cadical_Solver_setOption___closed__1_value;
static lean_once_cell_t l_Lean_Cadical_Solver_setOption___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Cadical_Solver_setOption___closed__2;
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_setOption(lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_setOption___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Cadical_Solver_setLongOption___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Cadical.Solver.setLongOption"};
static const lean_object* l_Lean_Cadical_Solver_setLongOption___closed__0 = (const lean_object*)&l_Lean_Cadical_Solver_setLongOption___closed__0_value;
static const lean_string_object l_Lean_Cadical_Solver_setLongOption___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 105, .m_capacity = 105, .m_length = 104, .m_data = "assertion violation: ( __do_lift._@.Lean.Cadical.Basic.2675852425._hygCtx._hyg.10.0 ) == .configuring\n  "};
static const lean_object* l_Lean_Cadical_Solver_setLongOption___closed__1 = (const lean_object*)&l_Lean_Cadical_Solver_setLongOption___closed__1_value;
static lean_once_cell_t l_Lean_Cadical_Solver_setLongOption___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Cadical_Solver_setLongOption___closed__2;
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_setLongOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_setLongOption___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_isValidConfiguration(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_isValidConfiguration___boxed(lean_object*);
static const lean_string_object l_Lean_Cadical_Solver_configure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.Cadical.Solver.configure"};
static const lean_object* l_Lean_Cadical_Solver_configure___closed__0 = (const lean_object*)&l_Lean_Cadical_Solver_configure___closed__0_value;
static const lean_string_object l_Lean_Cadical_Solver_configure___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 105, .m_capacity = 105, .m_length = 104, .m_data = "assertion violation: ( __do_lift._@.Lean.Cadical.Basic.3118119930._hygCtx._hyg.10.0 ) == .configuring\n  "};
static const lean_object* l_Lean_Cadical_Solver_configure___closed__1 = (const lean_object*)&l_Lean_Cadical_Solver_configure___closed__1_value;
static lean_once_cell_t l_Lean_Cadical_Solver_configure___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Cadical_Solver_configure___closed__2;
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_configure(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_configure___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Cadical_Solver_terminate_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Cadical_Solver_terminate_spec__0___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Cadical_Solver_terminate_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Cadical_Solver_terminate_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Cadical_Solver_terminate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "Lean.Cadical.Solver.terminate"};
static const lean_object* l_Lean_Cadical_Solver_terminate___closed__0 = (const lean_object*)&l_Lean_Cadical_Solver_terminate___closed__0_value;
static const lean_string_object l_Lean_Cadical_Solver_terminate___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "assertion violation: state == .solving || state.isReady\n  "};
static const lean_object* l_Lean_Cadical_Solver_terminate___closed__1 = (const lean_object*)&l_Lean_Cadical_Solver_terminate___closed__1_value;
static lean_once_cell_t l_Lean_Cadical_Solver_terminate___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Cadical_Solver_terminate___closed__2;
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_terminate(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_terminate___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_printConfigurations();
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_printConfigurations___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_printStatistics(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_printStatistics___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_printResources(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_printResources___boxed(lean_object*, lean_object*);
static uint16_t _init_l_Lean_Cadical_instInhabitedState_default(void){
_start:
{
uint16_t v___x_1_; 
v___x_1_ = 0;
return v___x_1_;
}
}
static uint16_t _init_l_Lean_Cadical_instInhabitedState(void){
_start:
{
uint16_t v___x_2_; 
v___x_2_ = 0;
return v___x_2_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_instDecidableEqState_decEq(uint16_t v_x_3_, uint16_t v_x_4_){
_start:
{
uint8_t v___x_5_; 
v___x_5_ = lean_uint16_dec_eq(v_x_3_, v_x_4_);
return v___x_5_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_instDecidableEqState_decEq___boxed(lean_object* v_x_6_, lean_object* v_x_7_){
_start:
{
uint16_t v_x_31__boxed_8_; uint16_t v_x_32__boxed_9_; uint8_t v_res_10_; lean_object* v_r_11_; 
v_x_31__boxed_8_ = lean_unbox(v_x_6_);
v_x_32__boxed_9_ = lean_unbox(v_x_7_);
v_res_10_ = l_Lean_Cadical_instDecidableEqState_decEq(v_x_31__boxed_8_, v_x_32__boxed_9_);
v_r_11_ = lean_box(v_res_10_);
return v_r_11_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_instDecidableEqState(uint16_t v_x_12_, uint16_t v_x_13_){
_start:
{
uint8_t v___x_14_; 
v___x_14_ = lean_uint16_dec_eq(v_x_12_, v_x_13_);
return v___x_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_instDecidableEqState___boxed(lean_object* v_x_15_, lean_object* v_x_16_){
_start:
{
uint16_t v_x_6__boxed_17_; uint16_t v_x_7__boxed_18_; uint8_t v_res_19_; lean_object* v_r_20_; 
v_x_6__boxed_17_ = lean_unbox(v_x_15_);
v_x_7__boxed_18_ = lean_unbox(v_x_16_);
v_res_19_ = l_Lean_Cadical_instDecidableEqState(v_x_6__boxed_17_, v_x_7__boxed_18_);
v_r_20_ = lean_box(v_res_19_);
return v_r_20_;
}
}
LEAN_EXPORT uint64_t l_Lean_Cadical_instHashableState_hash(uint16_t v_t_21_){
_start:
{
uint64_t v___x_22_; 
v___x_22_ = lean_uint16_to_uint64(v_t_21_);
return v___x_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_instHashableState_hash___boxed(lean_object* v_t_23_){
_start:
{
uint16_t v_t_boxed_24_; uint64_t v_res_25_; lean_object* v_r_26_; 
v_t_boxed_24_ = lean_unbox(v_t_23_);
v_res_25_ = l_Lean_Cadical_instHashableState_hash(v_t_boxed_24_);
v_r_26_ = lean_box_uint64(v_res_25_);
return v_r_26_;
}
}
static uint16_t _init_l_Lean_Cadical_State_initializing(void){
_start:
{
uint16_t v___x_29_; 
v___x_29_ = 1;
return v___x_29_;
}
}
static uint16_t _init_l_Lean_Cadical_State_configuring(void){
_start:
{
uint16_t v___x_30_; 
v___x_30_ = 2;
return v___x_30_;
}
}
static uint16_t _init_l_Lean_Cadical_State_steady(void){
_start:
{
uint16_t v___x_31_; 
v___x_31_ = 4;
return v___x_31_;
}
}
static uint16_t _init_l_Lean_Cadical_State_adding(void){
_start:
{
uint16_t v___x_32_; 
v___x_32_ = 8;
return v___x_32_;
}
}
static uint16_t _init_l_Lean_Cadical_State_solving(void){
_start:
{
uint16_t v___x_33_; 
v___x_33_ = 16;
return v___x_33_;
}
}
static uint16_t _init_l_Lean_Cadical_State_satisfied(void){
_start:
{
uint16_t v___x_34_; 
v___x_34_ = 32;
return v___x_34_;
}
}
static uint16_t _init_l_Lean_Cadical_State_unsatisfied(void){
_start:
{
uint16_t v___x_35_; 
v___x_35_ = 64;
return v___x_35_;
}
}
static uint16_t _init_l_Lean_Cadical_State_deleting(void){
_start:
{
uint16_t v___x_36_; 
v___x_36_ = 128;
return v___x_36_;
}
}
static uint16_t _init_l_Lean_Cadical_State_inconclusive(void){
_start:
{
uint16_t v___x_37_; 
v___x_37_ = 256;
return v___x_37_;
}
}
static uint16_t _init_l___private_Lean_Cadical_Basic_0__Lean_Cadical_State_ready(void){
_start:
{
uint16_t v___x_38_; 
v___x_38_ = 358;
return v___x_38_;
}
}
static uint16_t _init_l___private_Lean_Cadical_Basic_0__Lean_Cadical_State_valid(void){
_start:
{
uint16_t v___x_39_; 
v___x_39_ = 366;
return v___x_39_;
}
}
static uint16_t _init_l___private_Lean_Cadical_Basic_0__Lean_Cadical_State_invalid(void){
_start:
{
uint16_t v___x_40_; 
v___x_40_ = 129;
return v___x_40_;
}
}
static lean_object* _init_l_Lean_Cadical_State_isReady___closed__0(void){
_start:
{
lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_41_ = lean_unsigned_to_nat(0u);
v___x_42_ = lean_unsigned_to_nat(16u);
v___x_43_ = l_BitVec_ofNat(v___x_42_, v___x_41_);
return v___x_43_;
}
}
static uint16_t _init_l_Lean_Cadical_State_isReady___closed__1(void){
_start:
{
lean_object* v___x_44_; uint16_t v___x_45_; 
v___x_44_ = lean_obj_once(&l_Lean_Cadical_State_isReady___closed__0, &l_Lean_Cadical_State_isReady___closed__0_once, _init_l_Lean_Cadical_State_isReady___closed__0);
v___x_45_ = lean_uint16_of_nat_mk(v___x_44_);
return v___x_45_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_State_isReady(uint16_t v_s_46_){
_start:
{
uint16_t v___x_47_; uint16_t v___x_48_; uint16_t v___x_49_; uint8_t v___x_50_; 
v___x_47_ = 358;
v___x_48_ = lean_uint16_land(v_s_46_, v___x_47_);
v___x_49_ = lean_uint16_once(&l_Lean_Cadical_State_isReady___closed__1, &l_Lean_Cadical_State_isReady___closed__1_once, _init_l_Lean_Cadical_State_isReady___closed__1);
v___x_50_ = lean_uint16_dec_eq(v___x_48_, v___x_49_);
if (v___x_50_ == 0)
{
uint8_t v___x_51_; 
v___x_51_ = 1;
return v___x_51_;
}
else
{
uint8_t v___x_52_; 
v___x_52_ = 0;
return v___x_52_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_State_isReady___boxed(lean_object* v_s_53_){
_start:
{
uint16_t v_s_boxed_54_; uint8_t v_res_55_; lean_object* v_r_56_; 
v_s_boxed_54_ = lean_unbox(v_s_53_);
v_res_55_ = l_Lean_Cadical_State_isReady(v_s_boxed_54_);
v_r_56_ = lean_box(v_res_55_);
return v_r_56_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_State_isValid(uint16_t v_s_57_){
_start:
{
uint16_t v___x_58_; uint16_t v___x_59_; uint16_t v___x_60_; uint8_t v___x_61_; 
v___x_58_ = 366;
v___x_59_ = lean_uint16_land(v_s_57_, v___x_58_);
v___x_60_ = lean_uint16_once(&l_Lean_Cadical_State_isReady___closed__1, &l_Lean_Cadical_State_isReady___closed__1_once, _init_l_Lean_Cadical_State_isReady___closed__1);
v___x_61_ = lean_uint16_dec_eq(v___x_59_, v___x_60_);
if (v___x_61_ == 0)
{
uint8_t v___x_62_; 
v___x_62_ = 1;
return v___x_62_;
}
else
{
uint8_t v___x_63_; 
v___x_63_ = 0;
return v___x_63_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_State_isValid___boxed(lean_object* v_s_64_){
_start:
{
uint16_t v_s_boxed_65_; uint8_t v_res_66_; lean_object* v_r_67_; 
v_s_boxed_65_ = lean_unbox(v_s_64_);
v_res_66_ = l_Lean_Cadical_State_isValid(v_s_boxed_65_);
v_r_67_ = lean_box(v_res_66_);
return v_r_67_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_State_isInvalid(uint16_t v_s_68_){
_start:
{
uint16_t v___x_69_; uint16_t v___x_70_; uint16_t v___x_71_; uint8_t v___x_72_; 
v___x_69_ = 129;
v___x_70_ = lean_uint16_land(v_s_68_, v___x_69_);
v___x_71_ = lean_uint16_once(&l_Lean_Cadical_State_isReady___closed__1, &l_Lean_Cadical_State_isReady___closed__1_once, _init_l_Lean_Cadical_State_isReady___closed__1);
v___x_72_ = lean_uint16_dec_eq(v___x_70_, v___x_71_);
if (v___x_72_ == 0)
{
uint8_t v___x_73_; 
v___x_73_ = 1;
return v___x_73_;
}
else
{
uint8_t v___x_74_; 
v___x_74_ = 0;
return v___x_74_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_State_isInvalid___boxed(lean_object* v_s_75_){
_start:
{
uint16_t v_s_boxed_76_; uint8_t v_res_77_; lean_object* v_r_78_; 
v_s_boxed_76_ = lean_unbox(v_s_75_);
v_res_77_ = l_Lean_Cadical_State_isInvalid(v_s_boxed_76_);
v_r_78_ = lean_box(v_res_77_);
return v_r_78_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_State_toString(uint16_t v_s_88_){
_start:
{
uint16_t v___x_89_; uint8_t v___x_90_; 
v___x_89_ = 1;
v___x_90_ = lean_uint16_dec_eq(v_s_88_, v___x_89_);
if (v___x_90_ == 0)
{
uint16_t v___x_91_; uint8_t v___x_92_; 
v___x_91_ = 2;
v___x_92_ = lean_uint16_dec_eq(v_s_88_, v___x_91_);
if (v___x_92_ == 0)
{
uint16_t v___x_93_; uint8_t v___x_94_; 
v___x_93_ = 4;
v___x_94_ = lean_uint16_dec_eq(v_s_88_, v___x_93_);
if (v___x_94_ == 0)
{
uint16_t v___x_95_; uint8_t v___x_96_; 
v___x_95_ = 8;
v___x_96_ = lean_uint16_dec_eq(v_s_88_, v___x_95_);
if (v___x_96_ == 0)
{
uint16_t v___x_97_; uint8_t v___x_98_; 
v___x_97_ = 16;
v___x_98_ = lean_uint16_dec_eq(v_s_88_, v___x_97_);
if (v___x_98_ == 0)
{
uint16_t v___x_99_; uint8_t v___x_100_; 
v___x_99_ = 32;
v___x_100_ = lean_uint16_dec_eq(v_s_88_, v___x_99_);
if (v___x_100_ == 0)
{
uint16_t v___x_101_; uint8_t v___x_102_; 
v___x_101_ = 64;
v___x_102_ = lean_uint16_dec_eq(v_s_88_, v___x_101_);
if (v___x_102_ == 0)
{
uint16_t v___x_103_; uint8_t v___x_104_; 
v___x_103_ = 256;
v___x_104_ = lean_uint16_dec_eq(v_s_88_, v___x_103_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; 
v___x_105_ = ((lean_object*)(l_Lean_Cadical_State_toString___closed__0));
return v___x_105_;
}
else
{
lean_object* v___x_106_; 
v___x_106_ = ((lean_object*)(l_Lean_Cadical_State_toString___closed__1));
return v___x_106_;
}
}
else
{
lean_object* v___x_107_; 
v___x_107_ = ((lean_object*)(l_Lean_Cadical_State_toString___closed__2));
return v___x_107_;
}
}
else
{
lean_object* v___x_108_; 
v___x_108_ = ((lean_object*)(l_Lean_Cadical_State_toString___closed__3));
return v___x_108_;
}
}
else
{
lean_object* v___x_109_; 
v___x_109_ = ((lean_object*)(l_Lean_Cadical_State_toString___closed__4));
return v___x_109_;
}
}
else
{
lean_object* v___x_110_; 
v___x_110_ = ((lean_object*)(l_Lean_Cadical_State_toString___closed__5));
return v___x_110_;
}
}
else
{
lean_object* v___x_111_; 
v___x_111_ = ((lean_object*)(l_Lean_Cadical_State_toString___closed__6));
return v___x_111_;
}
}
else
{
lean_object* v___x_112_; 
v___x_112_ = ((lean_object*)(l_Lean_Cadical_State_toString___closed__7));
return v___x_112_;
}
}
else
{
lean_object* v___x_113_; 
v___x_113_ = ((lean_object*)(l_Lean_Cadical_State_toString___closed__8));
return v___x_113_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_State_toString___boxed(lean_object* v_s_114_){
_start:
{
uint16_t v_s_boxed_115_; lean_object* v_res_116_; 
v_s_boxed_115_ = lean_unbox(v_s_114_);
v_res_116_ = l_Lean_Cadical_State_toString(v_s_boxed_115_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_ctorIdx___impl(uint8_t v_x_119_){
_start:
{
lean_object* v___x_120_; lean_object* v___x_121_; 
v___x_120_ = lean_box(v_x_119_);
v___x_121_ = lean_obj_tag_nat(v___x_120_);
lean_dec(v___x_120_);
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_ctorIdx___impl___boxed(lean_object* v_x_122_){
_start:
{
uint8_t v_x_4__boxed_123_; lean_object* v_res_124_; 
v_x_4__boxed_123_ = lean_unbox(v_x_122_);
v_res_124_ = l_Lean_Cadical_Status_ctorIdx___impl(v_x_4__boxed_123_);
return v_res_124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_ctorElim___redArg(lean_object* v_k_125_){
_start:
{
lean_inc(v_k_125_);
return v_k_125_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_ctorElim___redArg___boxed(lean_object* v_k_126_){
_start:
{
lean_object* v_res_127_; 
v_res_127_ = l_Lean_Cadical_Status_ctorElim___redArg(v_k_126_);
lean_dec(v_k_126_);
return v_res_127_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_ctorElim(lean_object* v_motive_128_, lean_object* v_ctorIdx_129_, uint8_t v_t_130_, lean_object* v_h_131_, lean_object* v_k_132_){
_start:
{
lean_inc(v_k_132_);
return v_k_132_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_ctorElim___boxed(lean_object* v_motive_133_, lean_object* v_ctorIdx_134_, lean_object* v_t_135_, lean_object* v_h_136_, lean_object* v_k_137_){
_start:
{
uint8_t v_t_boxed_138_; lean_object* v_res_139_; 
v_t_boxed_138_ = lean_unbox(v_t_135_);
v_res_139_ = l_Lean_Cadical_Status_ctorElim(v_motive_133_, v_ctorIdx_134_, v_t_boxed_138_, v_h_136_, v_k_137_);
lean_dec(v_k_137_);
lean_dec(v_ctorIdx_134_);
return v_res_139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_satisfiable_elim___redArg(lean_object* v_satisfiable_140_){
_start:
{
lean_inc(v_satisfiable_140_);
return v_satisfiable_140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_satisfiable_elim___redArg___boxed(lean_object* v_satisfiable_141_){
_start:
{
lean_object* v_res_142_; 
v_res_142_ = l_Lean_Cadical_Status_satisfiable_elim___redArg(v_satisfiable_141_);
lean_dec(v_satisfiable_141_);
return v_res_142_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_satisfiable_elim(lean_object* v_motive_143_, uint8_t v_t_144_, lean_object* v_h_145_, lean_object* v_satisfiable_146_){
_start:
{
lean_inc(v_satisfiable_146_);
return v_satisfiable_146_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_satisfiable_elim___boxed(lean_object* v_motive_147_, lean_object* v_t_148_, lean_object* v_h_149_, lean_object* v_satisfiable_150_){
_start:
{
uint8_t v_t_boxed_151_; lean_object* v_res_152_; 
v_t_boxed_151_ = lean_unbox(v_t_148_);
v_res_152_ = l_Lean_Cadical_Status_satisfiable_elim(v_motive_147_, v_t_boxed_151_, v_h_149_, v_satisfiable_150_);
lean_dec(v_satisfiable_150_);
return v_res_152_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unsatisfiable_elim___redArg(lean_object* v_unsatisfiable_153_){
_start:
{
lean_inc(v_unsatisfiable_153_);
return v_unsatisfiable_153_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unsatisfiable_elim___redArg___boxed(lean_object* v_unsatisfiable_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l_Lean_Cadical_Status_unsatisfiable_elim___redArg(v_unsatisfiable_154_);
lean_dec(v_unsatisfiable_154_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unsatisfiable_elim(lean_object* v_motive_156_, uint8_t v_t_157_, lean_object* v_h_158_, lean_object* v_unsatisfiable_159_){
_start:
{
lean_inc(v_unsatisfiable_159_);
return v_unsatisfiable_159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unsatisfiable_elim___boxed(lean_object* v_motive_160_, lean_object* v_t_161_, lean_object* v_h_162_, lean_object* v_unsatisfiable_163_){
_start:
{
uint8_t v_t_boxed_164_; lean_object* v_res_165_; 
v_t_boxed_164_ = lean_unbox(v_t_161_);
v_res_165_ = l_Lean_Cadical_Status_unsatisfiable_elim(v_motive_160_, v_t_boxed_164_, v_h_162_, v_unsatisfiable_163_);
lean_dec(v_unsatisfiable_163_);
return v_res_165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unknown_elim___redArg(lean_object* v_unknown_166_){
_start:
{
lean_inc(v_unknown_166_);
return v_unknown_166_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unknown_elim___redArg___boxed(lean_object* v_unknown_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l_Lean_Cadical_Status_unknown_elim___redArg(v_unknown_167_);
lean_dec(v_unknown_167_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unknown_elim(lean_object* v_motive_169_, uint8_t v_t_170_, lean_object* v_h_171_, lean_object* v_unknown_172_){
_start:
{
lean_inc(v_unknown_172_);
return v_unknown_172_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_unknown_elim___boxed(lean_object* v_motive_173_, lean_object* v_t_174_, lean_object* v_h_175_, lean_object* v_unknown_176_){
_start:
{
uint8_t v_t_boxed_177_; lean_object* v_res_178_; 
v_t_boxed_177_ = lean_unbox(v_t_174_);
v_res_178_ = l_Lean_Cadical_Status_unknown_elim(v_motive_173_, v_t_boxed_177_, v_h_175_, v_unknown_176_);
lean_dec(v_unknown_176_);
return v_res_178_;
}
}
static uint8_t _init_l_Lean_Cadical_instInhabitedStatus_default(void){
_start:
{
uint8_t v___x_179_; 
v___x_179_ = 0;
return v___x_179_;
}
}
static uint8_t _init_l_Lean_Cadical_instInhabitedStatus(void){
_start:
{
uint8_t v___x_180_; 
v___x_180_ = 0;
return v___x_180_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_Status_ofNat(lean_object* v_n_181_){
_start:
{
lean_object* v___x_182_; uint8_t v___x_183_; 
v___x_182_ = lean_unsigned_to_nat(0u);
v___x_183_ = lean_nat_dec_le(v_n_181_, v___x_182_);
if (v___x_183_ == 0)
{
lean_object* v___x_184_; uint8_t v___x_185_; 
v___x_184_ = lean_unsigned_to_nat(1u);
v___x_185_ = lean_nat_dec_le(v_n_181_, v___x_184_);
if (v___x_185_ == 0)
{
uint8_t v___x_186_; 
v___x_186_ = 2;
return v___x_186_;
}
else
{
uint8_t v___x_187_; 
v___x_187_ = 1;
return v___x_187_;
}
}
else
{
uint8_t v___x_188_; 
v___x_188_ = 0;
return v___x_188_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_ofNat___boxed(lean_object* v_n_189_){
_start:
{
uint8_t v_res_190_; lean_object* v_r_191_; 
v_res_190_ = l_Lean_Cadical_Status_ofNat(v_n_189_);
lean_dec(v_n_189_);
v_r_191_ = lean_box(v_res_190_);
return v_r_191_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_instDecidableEqStatus(uint8_t v_x_192_, uint8_t v_y_193_){
_start:
{
lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; uint8_t v___x_198_; 
v___x_194_ = lean_box(v_x_192_);
v___x_195_ = lean_obj_tag_nat(v___x_194_);
lean_dec(v___x_194_);
v___x_196_ = lean_box(v_y_193_);
v___x_197_ = lean_obj_tag_nat(v___x_196_);
lean_dec(v___x_196_);
v___x_198_ = lean_nat_dec_eq(v___x_195_, v___x_197_);
return v___x_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_instDecidableEqStatus___boxed(lean_object* v_x_199_, lean_object* v_y_200_){
_start:
{
uint8_t v_x_23__boxed_201_; uint8_t v_y_24__boxed_202_; uint8_t v_res_203_; lean_object* v_r_204_; 
v_x_23__boxed_201_ = lean_unbox(v_x_199_);
v_y_24__boxed_202_ = lean_unbox(v_y_200_);
v_res_203_ = l_Lean_Cadical_instDecidableEqStatus(v_x_23__boxed_201_, v_y_24__boxed_202_);
v_r_204_ = lean_box(v_res_203_);
return v_r_204_;
}
}
LEAN_EXPORT uint64_t l_Lean_Cadical_instHashableStatus_hash(uint8_t v_t_205_){
_start:
{
switch(v_t_205_)
{
case 0:
{
uint64_t v___x_206_; 
v___x_206_ = 0ULL;
return v___x_206_;
}
case 1:
{
uint64_t v___x_207_; 
v___x_207_ = 1ULL;
return v___x_207_;
}
case 2:
{
uint64_t v___x_208_; 
v___x_208_ = 2ULL;
return v___x_208_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_instHashableStatus_hash___boxed(lean_object* v_t_209_){
_start:
{
uint8_t v_t_boxed_210_; uint64_t v_res_211_; lean_object* v_r_212_; 
v_t_boxed_210_ = lean_unbox(v_t_209_);
v_res_211_ = l_Lean_Cadical_instHashableStatus_hash(v_t_boxed_210_);
v_r_212_ = lean_box_uint64(v_res_211_);
return v_r_212_;
}
}
static lean_object* _init_l_Lean_Cadical_instReprStatus_repr___closed__6(void){
_start:
{
lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_224_ = lean_unsigned_to_nat(2u);
v___x_225_ = lean_nat_to_int(v___x_224_);
return v___x_225_;
}
}
static lean_object* _init_l_Lean_Cadical_instReprStatus_repr___closed__7(void){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_226_ = lean_unsigned_to_nat(1u);
v___x_227_ = lean_nat_to_int(v___x_226_);
return v___x_227_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_instReprStatus_repr(uint8_t v_x_228_, lean_object* v_prec_229_){
_start:
{
lean_object* v___y_231_; lean_object* v___y_238_; lean_object* v___y_245_; 
switch(v_x_228_)
{
case 0:
{
lean_object* v___x_251_; uint8_t v___x_252_; 
v___x_251_ = lean_unsigned_to_nat(1024u);
v___x_252_ = lean_nat_dec_le(v___x_251_, v_prec_229_);
if (v___x_252_ == 0)
{
lean_object* v___x_253_; 
v___x_253_ = lean_obj_once(&l_Lean_Cadical_instReprStatus_repr___closed__6, &l_Lean_Cadical_instReprStatus_repr___closed__6_once, _init_l_Lean_Cadical_instReprStatus_repr___closed__6);
v___y_231_ = v___x_253_;
goto v___jp_230_;
}
else
{
lean_object* v___x_254_; 
v___x_254_ = lean_obj_once(&l_Lean_Cadical_instReprStatus_repr___closed__7, &l_Lean_Cadical_instReprStatus_repr___closed__7_once, _init_l_Lean_Cadical_instReprStatus_repr___closed__7);
v___y_231_ = v___x_254_;
goto v___jp_230_;
}
}
case 1:
{
lean_object* v___x_255_; uint8_t v___x_256_; 
v___x_255_ = lean_unsigned_to_nat(1024u);
v___x_256_ = lean_nat_dec_le(v___x_255_, v_prec_229_);
if (v___x_256_ == 0)
{
lean_object* v___x_257_; 
v___x_257_ = lean_obj_once(&l_Lean_Cadical_instReprStatus_repr___closed__6, &l_Lean_Cadical_instReprStatus_repr___closed__6_once, _init_l_Lean_Cadical_instReprStatus_repr___closed__6);
v___y_238_ = v___x_257_;
goto v___jp_237_;
}
else
{
lean_object* v___x_258_; 
v___x_258_ = lean_obj_once(&l_Lean_Cadical_instReprStatus_repr___closed__7, &l_Lean_Cadical_instReprStatus_repr___closed__7_once, _init_l_Lean_Cadical_instReprStatus_repr___closed__7);
v___y_238_ = v___x_258_;
goto v___jp_237_;
}
}
case 2:
{
lean_object* v___x_259_; uint8_t v___x_260_; 
v___x_259_ = lean_unsigned_to_nat(1024u);
v___x_260_ = lean_nat_dec_le(v___x_259_, v_prec_229_);
if (v___x_260_ == 0)
{
lean_object* v___x_261_; 
v___x_261_ = lean_obj_once(&l_Lean_Cadical_instReprStatus_repr___closed__6, &l_Lean_Cadical_instReprStatus_repr___closed__6_once, _init_l_Lean_Cadical_instReprStatus_repr___closed__6);
v___y_245_ = v___x_261_;
goto v___jp_244_;
}
else
{
lean_object* v___x_262_; 
v___x_262_ = lean_obj_once(&l_Lean_Cadical_instReprStatus_repr___closed__7, &l_Lean_Cadical_instReprStatus_repr___closed__7_once, _init_l_Lean_Cadical_instReprStatus_repr___closed__7);
v___y_245_ = v___x_262_;
goto v___jp_244_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_230_:
{
lean_object* v___x_232_; lean_object* v___x_233_; uint8_t v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; 
v___x_232_ = ((lean_object*)(l_Lean_Cadical_instReprStatus_repr___closed__1));
lean_inc(v___y_231_);
v___x_233_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_233_, 0, v___y_231_);
lean_ctor_set(v___x_233_, 1, v___x_232_);
v___x_234_ = 0;
v___x_235_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_235_, 0, v___x_233_);
lean_ctor_set_uint8(v___x_235_, sizeof(void*)*1, v___x_234_);
v___x_236_ = l_Repr_addAppParen(v___x_235_, v_prec_229_);
return v___x_236_;
}
v___jp_237_:
{
lean_object* v___x_239_; lean_object* v___x_240_; uint8_t v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_239_ = ((lean_object*)(l_Lean_Cadical_instReprStatus_repr___closed__3));
lean_inc(v___y_238_);
v___x_240_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_240_, 0, v___y_238_);
lean_ctor_set(v___x_240_, 1, v___x_239_);
v___x_241_ = 0;
v___x_242_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_242_, 0, v___x_240_);
lean_ctor_set_uint8(v___x_242_, sizeof(void*)*1, v___x_241_);
v___x_243_ = l_Repr_addAppParen(v___x_242_, v_prec_229_);
return v___x_243_;
}
v___jp_244_:
{
lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_246_ = ((lean_object*)(l_Lean_Cadical_instReprStatus_repr___closed__5));
lean_inc(v___y_245_);
v___x_247_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_247_, 0, v___y_245_);
lean_ctor_set(v___x_247_, 1, v___x_246_);
v___x_248_ = 0;
v___x_249_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_249_, 0, v___x_247_);
lean_ctor_set_uint8(v___x_249_, sizeof(void*)*1, v___x_248_);
v___x_250_ = l_Repr_addAppParen(v___x_249_, v_prec_229_);
return v___x_250_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_instReprStatus_repr___boxed(lean_object* v_x_263_, lean_object* v_prec_264_){
_start:
{
uint8_t v_x_171__boxed_265_; lean_object* v_res_266_; 
v_x_171__boxed_265_ = lean_unbox(v_x_263_);
v_res_266_ = l_Lean_Cadical_instReprStatus_repr(v_x_171__boxed_265_, v_prec_264_);
lean_dec(v_prec_264_);
return v_res_266_;
}
}
static uint32_t _init_l_Lean_Cadical_Status_toInt32___closed__0(void){
_start:
{
lean_object* v___x_269_; uint32_t v___x_270_; 
v___x_269_ = lean_unsigned_to_nat(10u);
v___x_270_ = lean_int32_of_nat(v___x_269_);
return v___x_270_;
}
}
static uint32_t _init_l_Lean_Cadical_Status_toInt32___closed__1(void){
_start:
{
lean_object* v___x_271_; uint32_t v___x_272_; 
v___x_271_ = lean_unsigned_to_nat(20u);
v___x_272_ = lean_int32_of_nat(v___x_271_);
return v___x_272_;
}
}
static uint32_t _init_l_Lean_Cadical_Status_toInt32___closed__2(void){
_start:
{
lean_object* v___x_273_; uint32_t v___x_274_; 
v___x_273_ = lean_unsigned_to_nat(0u);
v___x_274_ = lean_int32_of_nat(v___x_273_);
return v___x_274_;
}
}
LEAN_EXPORT uint32_t l_Lean_Cadical_Status_toInt32(uint8_t v_x_275_){
_start:
{
switch(v_x_275_)
{
case 0:
{
uint32_t v___x_276_; 
v___x_276_ = lean_uint32_once(&l_Lean_Cadical_Status_toInt32___closed__0, &l_Lean_Cadical_Status_toInt32___closed__0_once, _init_l_Lean_Cadical_Status_toInt32___closed__0);
return v___x_276_;
}
case 1:
{
uint32_t v___x_277_; 
v___x_277_ = lean_uint32_once(&l_Lean_Cadical_Status_toInt32___closed__1, &l_Lean_Cadical_Status_toInt32___closed__1_once, _init_l_Lean_Cadical_Status_toInt32___closed__1);
return v___x_277_;
}
case 2:
{
uint32_t v___x_278_; 
v___x_278_ = lean_uint32_once(&l_Lean_Cadical_Status_toInt32___closed__2, &l_Lean_Cadical_Status_toInt32___closed__2_once, _init_l_Lean_Cadical_Status_toInt32___closed__2);
return v___x_278_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_toInt32___boxed(lean_object* v_x_279_){
_start:
{
uint8_t v_x_52__boxed_280_; uint32_t v_res_281_; lean_object* v_r_282_; 
v_x_52__boxed_280_ = lean_unbox(v_x_279_);
v_res_281_ = l_Lean_Cadical_Status_toInt32(v_x_52__boxed_280_);
v_r_282_ = lean_box_uint32(v_res_281_);
return v_r_282_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_toString(uint8_t v_x_286_){
_start:
{
switch(v_x_286_)
{
case 0:
{
lean_object* v___x_287_; 
v___x_287_ = ((lean_object*)(l_Lean_Cadical_Status_toString___closed__0));
return v___x_287_;
}
case 1:
{
lean_object* v___x_288_; 
v___x_288_ = ((lean_object*)(l_Lean_Cadical_Status_toString___closed__1));
return v___x_288_;
}
case 2:
{
lean_object* v___x_289_; 
v___x_289_ = ((lean_object*)(l_Lean_Cadical_Status_toString___closed__2));
return v___x_289_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Status_toString___boxed(lean_object* v_x_290_){
_start:
{
uint8_t v_x_31__boxed_291_; lean_object* v_res_292_; 
v_x_31__boxed_291_ = lean_unbox(v_x_290_);
v_res_292_ = l_Lean_Cadical_Status_toString(v_x_31__boxed_291_);
return v_res_292_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Cadical_Basic_0__Lean_Cadical_Status_ofInternal(uint8_t v_s_295_){
_start:
{
switch(v_s_295_)
{
case 0:
{
uint8_t v___x_296_; 
v___x_296_ = 0;
return v___x_296_;
}
case 1:
{
uint8_t v___x_297_; 
v___x_297_ = 1;
return v___x_297_;
}
case 2:
{
uint8_t v___x_298_; 
v___x_298_ = 2;
return v___x_298_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Cadical_Basic_0__Lean_Cadical_Status_ofInternal___boxed(lean_object* v_s_299_){
_start:
{
uint8_t v_s_boxed_300_; uint8_t v_res_301_; lean_object* v_r_302_; 
v_s_boxed_300_ = lean_unbox(v_s_299_);
v_res_301_ = l___private_Lean_Cadical_Basic_0__Lean_Cadical_Status_ofInternal(v_s_boxed_300_);
v_r_302_ = lean_box(v_res_301_);
return v_r_302_;
}
}
static uint32_t _init_l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__0(void){
_start:
{
lean_object* v___x_303_; uint32_t v___x_304_; 
v___x_303_ = lean_unsigned_to_nat(2147483647u);
v___x_304_ = lean_int32_of_nat(v___x_303_);
return v___x_304_;
}
}
static lean_object* _init_l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__1(void){
_start:
{
uint32_t v___x_305_; lean_object* v___x_306_; 
v___x_305_ = lean_uint32_once(&l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__0, &l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__0_once, _init_l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__0);
v___x_306_ = lean_int32_to_int(v___x_305_);
return v___x_306_;
}
}
static lean_object* _init_l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__2(void){
_start:
{
lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_307_ = lean_obj_once(&l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__1, &l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__1_once, _init_l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__1);
v___x_308_ = l_Int_toNat(v___x_307_);
return v___x_308_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit(lean_object* v_lit_312_, uint8_t v_pol_313_){
_start:
{
lean_object* v___x_315_; lean_object* v_lit_316_; lean_object* v___x_317_; uint8_t v___x_318_; 
v___x_315_ = lean_unsigned_to_nat(1u);
v_lit_316_ = lean_nat_add(v_lit_312_, v___x_315_);
v___x_317_ = lean_obj_once(&l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__2, &l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__2_once, _init_l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__2);
v___x_318_ = lean_nat_dec_lt(v___x_317_, v_lit_316_);
if (v___x_318_ == 0)
{
uint32_t v_lit_319_; 
v_lit_319_ = lean_int32_of_nat(v_lit_316_);
lean_dec(v_lit_316_);
if (v_pol_313_ == 0)
{
uint32_t v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_320_ = lean_int32_neg(v_lit_319_);
v___x_321_ = lean_box_uint32(v___x_320_);
v___x_322_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_322_, 0, v___x_321_);
return v___x_322_;
}
else
{
lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_323_ = lean_box_uint32(v_lit_319_);
v___x_324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_324_, 0, v___x_323_);
return v___x_324_;
}
}
else
{
lean_object* v___x_325_; lean_object* v___x_326_; 
lean_dec(v_lit_316_);
v___x_325_ = ((lean_object*)(l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__4));
v___x_326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_326_, 0, v___x_325_);
return v___x_326_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___boxed(lean_object* v_lit_327_, lean_object* v_pol_328_, lean_object* v_a_329_){
_start:
{
uint8_t v_pol_boxed_330_; lean_object* v_res_331_; 
v_pol_boxed_330_ = lean_unbox(v_pol_328_);
v_res_331_ = l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit(v_lit_327_, v_pol_boxed_330_);
lean_dec(v_lit_327_);
return v_res_331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_new(){
_start:
{
lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_333_ = lean_cadical_solver_new();
v___x_334_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_334_, 0, v___x_333_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_new___boxed(lean_object* v_a_335_){
_start:
{
lean_object* v_res_336_; 
v_res_336_ = l_Lean_Cadical_Solver_new();
return v_res_336_;
}
}
LEAN_EXPORT uint16_t l_Lean_Cadical_Solver_state(lean_object* v_s_337_){
_start:
{
lean_object* v_solver_339_; uint16_t v___x_340_; 
v_solver_339_ = lean_ctor_get(v_s_337_, 0);
v___x_340_ = lean_cadical_solver_state(v_solver_339_);
return v___x_340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_state___boxed(lean_object* v_s_341_, lean_object* v_a_342_){
_start:
{
uint16_t v_res_343_; lean_object* v_r_344_; 
v_res_343_ = l_Lean_Cadical_Solver_state(v_s_341_);
lean_dec_ref(v_s_341_);
v_r_344_ = lean_box(v_res_343_);
return v_r_344_;
}
}
static lean_object* _init_l_panic___at___00Lean_Cadical_Solver_clause_spec__1___closed__0(void){
_start:
{
lean_object* v___x_345_; lean_object* v___x_346_; 
v___x_345_ = l_instInhabitedError;
v___x_346_ = lean_alloc_closure((void*)(l_instInhabitedEIO___aux__1___boxed), 4, 3);
lean_closure_set(v___x_346_, 0, lean_box(0));
lean_closure_set(v___x_346_, 1, lean_box(0));
lean_closure_set(v___x_346_, 2, v___x_345_);
return v___x_346_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Cadical_Solver_clause_spec__1(lean_object* v_msg_347_){
_start:
{
lean_object* v___x_349_; lean_object* v___x_748__overap_350_; lean_object* v___x_351_; 
v___x_349_ = lean_obj_once(&l_panic___at___00Lean_Cadical_Solver_clause_spec__1___closed__0, &l_panic___at___00Lean_Cadical_Solver_clause_spec__1___closed__0_once, _init_l_panic___at___00Lean_Cadical_Solver_clause_spec__1___closed__0);
v___x_748__overap_350_ = lean_panic_fn_borrowed(v___x_349_, v_msg_347_);
v___x_351_ = lean_apply_1(v___x_748__overap_350_, lean_box(0));
return v___x_351_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Cadical_Solver_clause_spec__1___boxed(lean_object* v_msg_352_, lean_object* v___y_353_){
_start:
{
lean_object* v_res_354_; 
v_res_354_ = l_panic___at___00Lean_Cadical_Solver_clause_spec__1(v_msg_352_);
return v_res_354_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_CNF_Basic_0__Std_Internal_Sat_CNF_Clause_forIn_x27ImplUnsafe_loop___at___00Lean_Cadical_Solver_clause_spec__0(lean_object* v_s_355_, lean_object* v_c_356_, size_t v_sz_357_, size_t v_i_358_, lean_object* v_b_359_){
_start:
{
uint8_t v___x_361_; 
v___x_361_ = lean_usize_dec_lt(v_i_358_, v_sz_357_);
if (v___x_361_ == 0)
{
lean_object* v___x_362_; 
v___x_362_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_362_, 0, v_b_359_);
return v___x_362_;
}
else
{
lean_object* v_atoms_363_; lean_object* v_polarities_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v_lit_367_; lean_object* v___x_368_; uint8_t v___x_369_; 
v_atoms_363_ = lean_ctor_get(v_c_356_, 0);
v_polarities_364_ = lean_ctor_get(v_c_356_, 1);
v___x_365_ = lean_array_uget_borrowed(v_atoms_363_, v_i_358_);
v___x_366_ = lean_unsigned_to_nat(1u);
v_lit_367_ = lean_nat_add(v___x_365_, v___x_366_);
v___x_368_ = lean_obj_once(&l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__2, &l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__2_once, _init_l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__2);
v___x_369_ = lean_nat_dec_lt(v___x_368_, v_lit_367_);
if (v___x_369_ == 0)
{
lean_object* v___x_370_; uint32_t v_a_372_; uint8_t v___x_378_; uint8_t v___x_379_; uint8_t v___x_380_; uint32_t v_lit_381_; 
v___x_370_ = lean_box(0);
v___x_378_ = lean_byte_array_uget(v_polarities_364_, v_i_358_);
v___x_379_ = 1;
v___x_380_ = lean_uint8_dec_eq(v___x_378_, v___x_379_);
v_lit_381_ = lean_int32_of_nat(v_lit_367_);
lean_dec(v_lit_367_);
if (v___x_380_ == 0)
{
uint32_t v___x_382_; 
v___x_382_ = lean_int32_neg(v_lit_381_);
v_a_372_ = v___x_382_;
goto v___jp_371_;
}
else
{
v_a_372_ = v_lit_381_;
goto v___jp_371_;
}
v___jp_371_:
{
lean_object* v_solver_373_; lean_object* v___x_374_; size_t v___x_375_; size_t v___x_376_; 
v_solver_373_ = lean_ctor_get(v_s_355_, 0);
v___x_374_ = lean_cadical_solver_add(v_solver_373_, v_a_372_);
v___x_375_ = ((size_t)1ULL);
v___x_376_ = lean_usize_add(v_i_358_, v___x_375_);
v_i_358_ = v___x_376_;
v_b_359_ = v___x_370_;
goto _start;
}
}
else
{
lean_object* v___x_383_; lean_object* v___x_384_; 
lean_dec(v_lit_367_);
v___x_383_ = ((lean_object*)(l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__4));
v___x_384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_384_, 0, v___x_383_);
return v___x_384_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Internal_Sat_CNF_Basic_0__Std_Internal_Sat_CNF_Clause_forIn_x27ImplUnsafe_loop___at___00Lean_Cadical_Solver_clause_spec__0___boxed(lean_object* v_s_385_, lean_object* v_c_386_, lean_object* v_sz_387_, lean_object* v_i_388_, lean_object* v_b_389_, lean_object* v___y_390_){
_start:
{
size_t v_sz_boxed_391_; size_t v_i_boxed_392_; lean_object* v_res_393_; 
v_sz_boxed_391_ = lean_unbox_usize(v_sz_387_);
lean_dec(v_sz_387_);
v_i_boxed_392_ = lean_unbox_usize(v_i_388_);
lean_dec(v_i_388_);
v_res_393_ = l___private_Std_Internal_Sat_CNF_Basic_0__Std_Internal_Sat_CNF_Clause_forIn_x27ImplUnsafe_loop___at___00Lean_Cadical_Solver_clause_spec__0(v_s_385_, v_c_386_, v_sz_boxed_391_, v_i_boxed_392_, v_b_389_);
lean_dec_ref(v_c_386_);
lean_dec_ref(v_s_385_);
return v_res_393_;
}
}
static lean_object* _init_l_Lean_Cadical_Solver_clause___closed__3(void){
_start:
{
lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_397_ = ((lean_object*)(l_Lean_Cadical_Solver_clause___closed__2));
v___x_398_ = lean_unsigned_to_nat(2u);
v___x_399_ = lean_unsigned_to_nat(176u);
v___x_400_ = ((lean_object*)(l_Lean_Cadical_Solver_clause___closed__1));
v___x_401_ = ((lean_object*)(l_Lean_Cadical_Solver_clause___closed__0));
v___x_402_ = l_mkPanicMessageWithDecl(v___x_401_, v___x_400_, v___x_399_, v___x_398_, v___x_397_);
return v___x_402_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_clause(lean_object* v_s_403_, lean_object* v_clause_404_){
_start:
{
uint16_t v___x_406_; uint16_t v___x_407_; uint16_t v___x_408_; uint16_t v___x_409_; uint8_t v___x_410_; 
v___x_406_ = l_Lean_Cadical_Solver_state(v_s_403_);
v___x_407_ = 366;
v___x_408_ = lean_uint16_land(v___x_406_, v___x_407_);
v___x_409_ = lean_uint16_once(&l_Lean_Cadical_State_isReady___closed__1, &l_Lean_Cadical_State_isReady___closed__1_once, _init_l_Lean_Cadical_State_isReady___closed__1);
v___x_410_ = lean_uint16_dec_eq(v___x_408_, v___x_409_);
if (v___x_410_ == 0)
{
lean_object* v_atoms_411_; lean_object* v___x_412_; size_t v_sz_413_; size_t v___x_414_; lean_object* v___x_415_; 
v_atoms_411_ = lean_ctor_get(v_clause_404_, 0);
v___x_412_ = lean_box(0);
v_sz_413_ = lean_array_size(v_atoms_411_);
v___x_414_ = ((size_t)0ULL);
v___x_415_ = l___private_Std_Internal_Sat_CNF_Basic_0__Std_Internal_Sat_CNF_Clause_forIn_x27ImplUnsafe_loop___at___00Lean_Cadical_Solver_clause_spec__0(v_s_403_, v_clause_404_, v_sz_413_, v___x_414_, v___x_412_);
if (lean_ptr_tag(v___x_415_) == 0)
{
lean_object* v___x_417_; uint8_t v_isShared_418_; uint8_t v_isSharedCheck_425_; 
v_isSharedCheck_425_ = !lean_is_exclusive(v___x_415_);
if (v_isSharedCheck_425_ == 0)
{
lean_object* v_unused_426_; 
v_unused_426_ = lean_ctor_get(v___x_415_, 0);
lean_dec(v_unused_426_);
v___x_417_ = v___x_415_;
v_isShared_418_ = v_isSharedCheck_425_;
goto v_resetjp_416_;
}
else
{
lean_dec(v___x_415_);
v___x_417_ = lean_box(0);
v_isShared_418_ = v_isSharedCheck_425_;
goto v_resetjp_416_;
}
v_resetjp_416_:
{
lean_object* v_solver_419_; uint32_t v___x_420_; lean_object* v___x_421_; lean_object* v___x_423_; 
v_solver_419_ = lean_ctor_get(v_s_403_, 0);
v___x_420_ = lean_uint32_once(&l_Lean_Cadical_Status_toInt32___closed__2, &l_Lean_Cadical_Status_toInt32___closed__2_once, _init_l_Lean_Cadical_Status_toInt32___closed__2);
v___x_421_ = lean_cadical_solver_add(v_solver_419_, v___x_420_);
if (v_isShared_418_ == 0)
{
lean_ctor_set(v___x_417_, 0, v___x_421_);
v___x_423_ = v___x_417_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v___x_421_);
v___x_423_ = v_reuseFailAlloc_424_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
return v___x_423_;
}
}
}
else
{
return v___x_415_;
}
}
else
{
lean_object* v___x_427_; lean_object* v___x_428_; 
v___x_427_ = lean_obj_once(&l_Lean_Cadical_Solver_clause___closed__3, &l_Lean_Cadical_Solver_clause___closed__3_once, _init_l_Lean_Cadical_Solver_clause___closed__3);
v___x_428_ = l_panic___at___00Lean_Cadical_Solver_clause_spec__1(v___x_427_);
return v___x_428_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_clause___boxed(lean_object* v_s_429_, lean_object* v_clause_430_, lean_object* v_a_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l_Lean_Cadical_Solver_clause(v_s_429_, v_clause_430_);
lean_dec_ref(v_clause_430_);
lean_dec_ref(v_s_429_);
return v_res_432_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_inconsistent(lean_object* v_s_433_){
_start:
{
lean_object* v_solver_435_; uint8_t v___x_436_; 
v_solver_435_ = lean_ctor_get(v_s_433_, 0);
v___x_436_ = lean_cadical_solver_inconsistent(v_solver_435_);
return v___x_436_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_inconsistent___boxed(lean_object* v_s_437_, lean_object* v_a_438_){
_start:
{
uint8_t v_res_439_; lean_object* v_r_440_; 
v_res_439_ = l_Lean_Cadical_Solver_inconsistent(v_s_437_);
lean_dec_ref(v_s_437_);
v_r_440_ = lean_box(v_res_439_);
return v_r_440_;
}
}
static lean_object* _init_l_Lean_Cadical_Solver_assume___closed__2(void){
_start:
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_443_ = ((lean_object*)(l_Lean_Cadical_Solver_assume___closed__1));
v___x_444_ = lean_unsigned_to_nat(2u);
v___x_445_ = lean_unsigned_to_nat(191u);
v___x_446_ = ((lean_object*)(l_Lean_Cadical_Solver_assume___closed__0));
v___x_447_ = ((lean_object*)(l_Lean_Cadical_Solver_clause___closed__0));
v___x_448_ = l_mkPanicMessageWithDecl(v___x_447_, v___x_446_, v___x_445_, v___x_444_, v___x_443_);
return v___x_448_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_assume(lean_object* v_s_449_, lean_object* v_lit_450_, uint8_t v_pol_451_){
_start:
{
uint32_t v_a_454_; uint16_t v___x_464_; uint16_t v___x_465_; uint16_t v___x_466_; uint16_t v___x_467_; uint8_t v___x_468_; 
v___x_464_ = l_Lean_Cadical_Solver_state(v_s_449_);
v___x_465_ = 358;
v___x_466_ = lean_uint16_land(v___x_464_, v___x_465_);
v___x_467_ = lean_uint16_once(&l_Lean_Cadical_State_isReady___closed__1, &l_Lean_Cadical_State_isReady___closed__1_once, _init_l_Lean_Cadical_State_isReady___closed__1);
v___x_468_ = lean_uint16_dec_eq(v___x_466_, v___x_467_);
if (v___x_468_ == 0)
{
lean_object* v___x_469_; lean_object* v_lit_470_; lean_object* v___x_471_; uint8_t v___x_472_; 
v___x_469_ = lean_unsigned_to_nat(1u);
v_lit_470_ = lean_nat_add(v_lit_450_, v___x_469_);
v___x_471_ = lean_obj_once(&l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__2, &l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__2_once, _init_l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__2);
v___x_472_ = lean_nat_dec_lt(v___x_471_, v_lit_470_);
if (v___x_472_ == 0)
{
uint32_t v_lit_473_; 
v_lit_473_ = lean_int32_of_nat(v_lit_470_);
lean_dec(v_lit_470_);
if (v_pol_451_ == 0)
{
uint32_t v___x_474_; 
v___x_474_ = lean_int32_neg(v_lit_473_);
v_a_454_ = v___x_474_;
goto v___jp_453_;
}
else
{
v_a_454_ = v_lit_473_;
goto v___jp_453_;
}
}
else
{
lean_object* v___x_475_; lean_object* v___x_476_; 
lean_dec(v_lit_470_);
lean_dec_ref(v_s_449_);
v___x_475_ = ((lean_object*)(l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__4));
v___x_476_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_476_, 0, v___x_475_);
return v___x_476_;
}
}
else
{
lean_object* v___x_477_; lean_object* v___x_478_; 
lean_dec_ref(v_s_449_);
v___x_477_ = lean_obj_once(&l_Lean_Cadical_Solver_assume___closed__2, &l_Lean_Cadical_Solver_assume___closed__2_once, _init_l_Lean_Cadical_Solver_assume___closed__2);
v___x_478_ = l_panic___at___00Lean_Cadical_Solver_clause_spec__1(v___x_477_);
return v___x_478_;
}
v___jp_453_:
{
lean_object* v_solver_455_; lean_object* v___x_457_; uint8_t v_isShared_458_; uint8_t v_isSharedCheck_463_; 
v_solver_455_ = lean_ctor_get(v_s_449_, 0);
v_isSharedCheck_463_ = !lean_is_exclusive(v_s_449_);
if (v_isSharedCheck_463_ == 0)
{
v___x_457_ = v_s_449_;
v_isShared_458_ = v_isSharedCheck_463_;
goto v_resetjp_456_;
}
else
{
lean_inc(v_solver_455_);
lean_dec(v_s_449_);
v___x_457_ = lean_box(0);
v_isShared_458_ = v_isSharedCheck_463_;
goto v_resetjp_456_;
}
v_resetjp_456_:
{
lean_object* v___x_459_; lean_object* v___x_461_; 
v___x_459_ = lean_cadical_solver_assume(v_solver_455_, v_a_454_);
lean_dec(v_solver_455_);
if (v_isShared_458_ == 0)
{
lean_ctor_set(v___x_457_, 0, v___x_459_);
v___x_461_ = v___x_457_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v___x_459_);
v___x_461_ = v_reuseFailAlloc_462_;
goto v_reusejp_460_;
}
v_reusejp_460_:
{
return v___x_461_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_assume___boxed(lean_object* v_s_479_, lean_object* v_lit_480_, lean_object* v_pol_481_, lean_object* v_a_482_){
_start:
{
uint8_t v_pol_boxed_483_; lean_object* v_res_484_; 
v_pol_boxed_483_ = lean_unbox(v_pol_481_);
v_res_484_ = l_Lean_Cadical_Solver_assume(v_s_479_, v_lit_480_, v_pol_boxed_483_);
lean_dec(v_lit_480_);
return v_res_484_;
}
}
static lean_object* _init_l_panic___at___00Lean_Cadical_Solver_solve_spec__0___closed__0(void){
_start:
{
uint8_t v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_485_ = 0;
v___x_486_ = l_instMonadBaseIO;
v___x_487_ = lean_box(v___x_485_);
v___x_488_ = l_instInhabitedOfMonad___redArg(v___x_486_, v___x_487_);
return v___x_488_;
}
}
LEAN_EXPORT uint8_t l_panic___at___00Lean_Cadical_Solver_solve_spec__0(lean_object* v_msg_489_){
_start:
{
lean_object* v___x_491_; lean_object* v___x_188__overap_492_; lean_object* v___x_493_; uint8_t v___x_494_; 
v___x_491_ = lean_obj_once(&l_panic___at___00Lean_Cadical_Solver_solve_spec__0___closed__0, &l_panic___at___00Lean_Cadical_Solver_solve_spec__0___closed__0_once, _init_l_panic___at___00Lean_Cadical_Solver_solve_spec__0___closed__0);
v___x_188__overap_492_ = lean_panic_fn_borrowed(v___x_491_, v_msg_489_);
v___x_493_ = lean_apply_1(v___x_188__overap_492_, lean_box(0));
v___x_494_ = lean_unbox(v___x_493_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Cadical_Solver_solve_spec__0___boxed(lean_object* v_msg_495_, lean_object* v___y_496_){
_start:
{
uint8_t v_res_497_; lean_object* v_r_498_; 
v_res_497_ = l_panic___at___00Lean_Cadical_Solver_solve_spec__0(v_msg_495_);
v_r_498_ = lean_box(v_res_497_);
return v_r_498_;
}
}
static lean_object* _init_l_Lean_Cadical_Solver_solve___closed__2(void){
_start:
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_501_ = ((lean_object*)(l_Lean_Cadical_Solver_solve___closed__1));
v___x_502_ = lean_unsigned_to_nat(2u);
v___x_503_ = lean_unsigned_to_nat(198u);
v___x_504_ = ((lean_object*)(l_Lean_Cadical_Solver_solve___closed__0));
v___x_505_ = ((lean_object*)(l_Lean_Cadical_Solver_clause___closed__0));
v___x_506_ = l_mkPanicMessageWithDecl(v___x_505_, v___x_504_, v___x_503_, v___x_502_, v___x_501_);
return v___x_506_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_solve(lean_object* v_s_507_){
_start:
{
uint16_t v___x_509_; uint16_t v___x_510_; uint16_t v___x_511_; uint16_t v___x_512_; uint8_t v___x_513_; 
v___x_509_ = l_Lean_Cadical_Solver_state(v_s_507_);
v___x_510_ = 358;
v___x_511_ = lean_uint16_land(v___x_509_, v___x_510_);
v___x_512_ = lean_uint16_once(&l_Lean_Cadical_State_isReady___closed__1, &l_Lean_Cadical_State_isReady___closed__1_once, _init_l_Lean_Cadical_State_isReady___closed__1);
v___x_513_ = lean_uint16_dec_eq(v___x_511_, v___x_512_);
if (v___x_513_ == 0)
{
lean_object* v_solver_514_; uint8_t v___x_515_; 
v_solver_514_ = lean_ctor_get(v_s_507_, 0);
v___x_515_ = lean_cadical_solver_solve(v_solver_514_);
switch(v___x_515_)
{
case 0:
{
uint8_t v___x_516_; 
v___x_516_ = 0;
return v___x_516_;
}
case 1:
{
uint8_t v___x_517_; 
v___x_517_ = 1;
return v___x_517_;
}
case 2:
{
uint8_t v___x_518_; 
v___x_518_ = 2;
return v___x_518_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_519_; uint8_t v___x_520_; 
v___x_519_ = lean_obj_once(&l_Lean_Cadical_Solver_solve___closed__2, &l_Lean_Cadical_Solver_solve___closed__2_once, _init_l_Lean_Cadical_Solver_solve___closed__2);
v___x_520_ = l_panic___at___00Lean_Cadical_Solver_solve_spec__0(v___x_519_);
return v___x_520_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_solve___boxed(lean_object* v_s_521_, lean_object* v_a_522_){
_start:
{
uint8_t v_res_523_; lean_object* v_r_524_; 
v_res_523_ = l_Lean_Cadical_Solver_solve(v_s_521_);
lean_dec_ref(v_s_521_);
v_r_524_ = lean_box(v_res_523_);
return v_r_524_;
}
}
static lean_object* _init_l_Lean_Cadical_Solver_solveWithTerminator___closed__2(void){
_start:
{
lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; 
v___x_527_ = ((lean_object*)(l_Lean_Cadical_Solver_solveWithTerminator___closed__1));
v___x_528_ = lean_unsigned_to_nat(2u);
v___x_529_ = lean_unsigned_to_nat(208u);
v___x_530_ = ((lean_object*)(l_Lean_Cadical_Solver_solveWithTerminator___closed__0));
v___x_531_ = ((lean_object*)(l_Lean_Cadical_Solver_clause___closed__0));
v___x_532_ = l_mkPanicMessageWithDecl(v___x_531_, v___x_530_, v___x_529_, v___x_528_, v___x_527_);
return v___x_532_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_solveWithTerminator(lean_object* v_s_533_, lean_object* v_shouldTerminate_534_){
_start:
{
uint16_t v___x_536_; uint16_t v___x_537_; uint16_t v___x_538_; uint16_t v___x_539_; uint8_t v___x_540_; 
v___x_536_ = l_Lean_Cadical_Solver_state(v_s_533_);
v___x_537_ = 358;
v___x_538_ = lean_uint16_land(v___x_536_, v___x_537_);
v___x_539_ = lean_uint16_once(&l_Lean_Cadical_State_isReady___closed__1, &l_Lean_Cadical_State_isReady___closed__1_once, _init_l_Lean_Cadical_State_isReady___closed__1);
v___x_540_ = lean_uint16_dec_eq(v___x_538_, v___x_539_);
if (v___x_540_ == 0)
{
lean_object* v_solver_541_; uint8_t v___x_542_; 
v_solver_541_ = lean_ctor_get(v_s_533_, 0);
v___x_542_ = lean_cadical_solver_solve_with_terminator(v_solver_541_, v_shouldTerminate_534_);
switch(v___x_542_)
{
case 0:
{
uint8_t v___x_543_; 
v___x_543_ = 0;
return v___x_543_;
}
case 1:
{
uint8_t v___x_544_; 
v___x_544_ = 1;
return v___x_544_;
}
case 2:
{
uint8_t v___x_545_; 
v___x_545_ = 2;
return v___x_545_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_546_; uint8_t v___x_547_; 
v___x_546_ = lean_obj_once(&l_Lean_Cadical_Solver_solveWithTerminator___closed__2, &l_Lean_Cadical_Solver_solveWithTerminator___closed__2_once, _init_l_Lean_Cadical_Solver_solveWithTerminator___closed__2);
v___x_547_ = l_panic___at___00Lean_Cadical_Solver_solve_spec__0(v___x_546_);
return v___x_547_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_solveWithTerminator___boxed(lean_object* v_s_548_, lean_object* v_shouldTerminate_549_, lean_object* v_a_550_){
_start:
{
uint8_t v_res_551_; lean_object* v_r_552_; 
v_res_551_ = l_Lean_Cadical_Solver_solveWithTerminator(v_s_548_, v_shouldTerminate_549_);
lean_dec_ref(v_shouldTerminate_549_);
lean_dec_ref(v_s_548_);
v_r_552_ = lean_box(v_res_551_);
return v_r_552_;
}
}
static lean_object* _init_l_Lean_Cadical_Solver_val___closed__1(void){
_start:
{
uint16_t v___x_554_; lean_object* v___x_555_; 
v___x_554_ = 32;
v___x_555_ = l_Lean_Cadical_State_toString(v___x_554_);
return v___x_555_;
}
}
static lean_object* _init_l_Lean_Cadical_Solver_val___closed__2(void){
_start:
{
lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; 
v___x_556_ = lean_obj_once(&l_Lean_Cadical_Solver_val___closed__1, &l_Lean_Cadical_Solver_val___closed__1_once, _init_l_Lean_Cadical_Solver_val___closed__1);
v___x_557_ = ((lean_object*)(l_Lean_Cadical_Solver_val___closed__0));
v___x_558_ = lean_string_append(v___x_557_, v___x_556_);
return v___x_558_;
}
}
static lean_object* _init_l_Lean_Cadical_Solver_val___closed__4(void){
_start:
{
lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; 
v___x_560_ = ((lean_object*)(l_Lean_Cadical_Solver_val___closed__3));
v___x_561_ = lean_obj_once(&l_Lean_Cadical_Solver_val___closed__2, &l_Lean_Cadical_Solver_val___closed__2_once, _init_l_Lean_Cadical_Solver_val___closed__2);
v___x_562_ = lean_string_append(v___x_561_, v___x_560_);
return v___x_562_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_val(lean_object* v_s_563_, lean_object* v_lit_564_){
_start:
{
uint16_t v___x_566_; uint16_t v___x_567_; uint8_t v___x_568_; 
v___x_566_ = l_Lean_Cadical_Solver_state(v_s_563_);
v___x_567_ = 32;
v___x_568_ = lean_uint16_dec_eq(v___x_566_, v___x_567_);
if (v___x_568_ == 0)
{
lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
lean_dec_ref(v_s_563_);
v___x_569_ = lean_obj_once(&l_Lean_Cadical_Solver_val___closed__4, &l_Lean_Cadical_Solver_val___closed__4_once, _init_l_Lean_Cadical_Solver_val___closed__4);
v___x_570_ = l_Lean_Cadical_State_toString(v___x_566_);
v___x_571_ = lean_string_append(v___x_569_, v___x_570_);
lean_dec_ref(v___x_570_);
v___x_572_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_572_, 0, v___x_571_);
v___x_573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_573_, 0, v___x_572_);
return v___x_573_;
}
else
{
lean_object* v___x_574_; lean_object* v_lit_575_; lean_object* v___x_576_; uint8_t v___x_577_; 
v___x_574_ = lean_unsigned_to_nat(1u);
v_lit_575_ = lean_nat_add(v_lit_564_, v___x_574_);
v___x_576_ = lean_obj_once(&l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__2, &l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__2_once, _init_l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__2);
v___x_577_ = lean_nat_dec_lt(v___x_576_, v_lit_575_);
if (v___x_577_ == 0)
{
lean_object* v_solver_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_589_; 
v_solver_578_ = lean_ctor_get(v_s_563_, 0);
v_isSharedCheck_589_ = !lean_is_exclusive(v_s_563_);
if (v_isSharedCheck_589_ == 0)
{
v___x_580_ = v_s_563_;
v_isShared_581_ = v_isSharedCheck_589_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_solver_578_);
lean_dec(v_s_563_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_589_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
uint32_t v_lit_582_; uint32_t v___x_583_; uint8_t v___x_584_; lean_object* v___x_585_; lean_object* v___x_587_; 
v_lit_582_ = lean_int32_of_nat(v_lit_575_);
lean_dec(v_lit_575_);
v___x_583_ = lean_cadical_solver_val(v_solver_578_, v_lit_582_);
lean_dec(v_solver_578_);
v___x_584_ = lean_int32_dec_eq(v_lit_582_, v___x_583_);
v___x_585_ = lean_box(v___x_584_);
if (v_isShared_581_ == 0)
{
lean_ctor_set(v___x_580_, 0, v___x_585_);
v___x_587_ = v___x_580_;
goto v_reusejp_586_;
}
else
{
lean_object* v_reuseFailAlloc_588_; 
v_reuseFailAlloc_588_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_588_, 0, v___x_585_);
v___x_587_ = v_reuseFailAlloc_588_;
goto v_reusejp_586_;
}
v_reusejp_586_:
{
return v___x_587_;
}
}
}
else
{
lean_object* v___x_590_; lean_object* v___x_591_; 
lean_dec(v_lit_575_);
lean_dec_ref(v_s_563_);
v___x_590_ = ((lean_object*)(l___private_Lean_Cadical_Basic_0__Lean_Cadical_Solver_toApiLit___closed__4));
v___x_591_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_591_, 0, v___x_590_);
return v___x_591_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_val___boxed(lean_object* v_s_592_, lean_object* v_lit_593_, lean_object* v_a_594_){
_start:
{
lean_object* v_res_595_; 
v_res_595_ = l_Lean_Cadical_Solver_val(v_s_592_, v_lit_593_);
lean_dec(v_lit_593_);
return v_res_595_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_resetAssumptions(lean_object* v_s_596_){
_start:
{
lean_object* v_solver_598_; lean_object* v___x_599_; 
v_solver_598_ = lean_ctor_get(v_s_596_, 0);
v___x_599_ = lean_cadical_solver_reset_assumptions(v_solver_598_);
return v___x_599_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_resetAssumptions___boxed(lean_object* v_s_600_, lean_object* v_a_601_){
_start:
{
lean_object* v_res_602_; 
v_res_602_ = l_Lean_Cadical_Solver_resetAssumptions(v_s_600_);
lean_dec_ref(v_s_600_);
return v_res_602_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_status(lean_object* v_s_603_){
_start:
{
lean_object* v_solver_605_; uint8_t v___x_606_; 
v_solver_605_ = lean_ctor_get(v_s_603_, 0);
v___x_606_ = lean_cadical_solver_status(v_solver_605_);
switch(v___x_606_)
{
case 0:
{
uint8_t v___x_607_; 
v___x_607_ = 0;
return v___x_607_;
}
case 1:
{
uint8_t v___x_608_; 
v___x_608_ = 1;
return v___x_608_;
}
case 2:
{
uint8_t v___x_609_; 
v___x_609_ = 2;
return v___x_609_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_status___boxed(lean_object* v_s_610_, lean_object* v_a_611_){
_start:
{
uint8_t v_res_612_; lean_object* v_r_613_; 
v_res_612_ = l_Lean_Cadical_Solver_status(v_s_610_);
lean_dec_ref(v_s_610_);
v_r_613_ = lean_box(v_res_612_);
return v_r_613_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_isValidOption(lean_object* v_opt_614_){
_start:
{
uint8_t v___x_615_; 
v___x_615_ = lean_cadical_solver_is_valid_option(v_opt_614_);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_isValidOption___boxed(lean_object* v_opt_616_){
_start:
{
uint8_t v_res_617_; lean_object* v_r_618_; 
v_res_617_ = l_Lean_Cadical_Solver_isValidOption(v_opt_616_);
lean_dec_ref(v_opt_616_);
v_r_618_ = lean_box(v_res_617_);
return v_r_618_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_isPreprocessingOption(lean_object* v_opt_619_){
_start:
{
uint8_t v___x_620_; 
v___x_620_ = lean_cadical_solver_is_preprocessing_option(v_opt_619_);
return v___x_620_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_isPreprocessingOption___boxed(lean_object* v_opt_621_){
_start:
{
uint8_t v_res_622_; lean_object* v_r_623_; 
v_res_622_ = l_Lean_Cadical_Solver_isPreprocessingOption(v_opt_621_);
lean_dec_ref(v_opt_621_);
v_r_623_ = lean_box(v_res_622_);
return v_r_623_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_isValidLongOption(lean_object* v_opt_624_){
_start:
{
uint8_t v___x_625_; 
v___x_625_ = lean_cadical_solver_is_valid_long_option(v_opt_624_);
return v___x_625_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_isValidLongOption___boxed(lean_object* v_opt_626_){
_start:
{
uint8_t v_res_627_; lean_object* v_r_628_; 
v_res_627_ = l_Lean_Cadical_Solver_isValidLongOption(v_opt_626_);
lean_dec_ref(v_opt_626_);
v_r_628_ = lean_box(v_res_627_);
return v_r_628_;
}
}
LEAN_EXPORT uint32_t l_Lean_Cadical_Solver_getOption(lean_object* v_s_629_, lean_object* v_opt_630_){
_start:
{
lean_object* v_solver_632_; uint32_t v___x_633_; 
v_solver_632_ = lean_ctor_get(v_s_629_, 0);
v___x_633_ = lean_cadical_solver_get(v_solver_632_, v_opt_630_);
return v___x_633_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_getOption___boxed(lean_object* v_s_634_, lean_object* v_opt_635_, lean_object* v_a_636_){
_start:
{
uint32_t v_res_637_; lean_object* v_r_638_; 
v_res_637_ = l_Lean_Cadical_Solver_getOption(v_s_634_, v_opt_635_);
lean_dec_ref(v_opt_635_);
lean_dec_ref(v_s_634_);
v_r_638_ = lean_box_uint32(v_res_637_);
return v_r_638_;
}
}
static lean_object* _init_l_panic___at___00Lean_Cadical_Solver_setOption_spec__0___closed__0(void){
_start:
{
uint8_t v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; 
v___x_639_ = 0;
v___x_640_ = l_instMonadBaseIO;
v___x_641_ = lean_box(v___x_639_);
v___x_642_ = l_instInhabitedOfMonad___redArg(v___x_640_, v___x_641_);
return v___x_642_;
}
}
LEAN_EXPORT uint8_t l_panic___at___00Lean_Cadical_Solver_setOption_spec__0(lean_object* v_msg_643_){
_start:
{
lean_object* v___x_645_; lean_object* v___x_120__overap_646_; lean_object* v___x_647_; uint8_t v___x_648_; 
v___x_645_ = lean_obj_once(&l_panic___at___00Lean_Cadical_Solver_setOption_spec__0___closed__0, &l_panic___at___00Lean_Cadical_Solver_setOption_spec__0___closed__0_once, _init_l_panic___at___00Lean_Cadical_Solver_setOption_spec__0___closed__0);
v___x_120__overap_646_ = lean_panic_fn_borrowed(v___x_645_, v_msg_643_);
v___x_647_ = lean_apply_1(v___x_120__overap_646_, lean_box(0));
v___x_648_ = lean_unbox(v___x_647_);
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Cadical_Solver_setOption_spec__0___boxed(lean_object* v_msg_649_, lean_object* v___y_650_){
_start:
{
uint8_t v_res_651_; lean_object* v_r_652_; 
v_res_651_ = l_panic___at___00Lean_Cadical_Solver_setOption_spec__0(v_msg_649_);
v_r_652_ = lean_box(v_res_651_);
return v_r_652_;
}
}
static lean_object* _init_l_Lean_Cadical_Solver_setOption___closed__2(void){
_start:
{
lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_655_ = ((lean_object*)(l_Lean_Cadical_Solver_setOption___closed__1));
v___x_656_ = lean_unsigned_to_nat(2u);
v___x_657_ = lean_unsigned_to_nat(245u);
v___x_658_ = ((lean_object*)(l_Lean_Cadical_Solver_setOption___closed__0));
v___x_659_ = ((lean_object*)(l_Lean_Cadical_Solver_clause___closed__0));
v___x_660_ = l_mkPanicMessageWithDecl(v___x_659_, v___x_658_, v___x_657_, v___x_656_, v___x_655_);
return v___x_660_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_setOption(lean_object* v_s_661_, lean_object* v_opt_662_, uint32_t v_val_663_){
_start:
{
uint16_t v___x_665_; uint16_t v___x_666_; uint8_t v___x_667_; 
v___x_665_ = l_Lean_Cadical_Solver_state(v_s_661_);
v___x_666_ = 2;
v___x_667_ = lean_uint16_dec_eq(v___x_665_, v___x_666_);
if (v___x_667_ == 0)
{
lean_object* v___x_668_; uint8_t v___x_669_; 
v___x_668_ = lean_obj_once(&l_Lean_Cadical_Solver_setOption___closed__2, &l_Lean_Cadical_Solver_setOption___closed__2_once, _init_l_Lean_Cadical_Solver_setOption___closed__2);
v___x_669_ = l_panic___at___00Lean_Cadical_Solver_setOption_spec__0(v___x_668_);
return v___x_669_;
}
else
{
lean_object* v_solver_670_; uint8_t v___x_671_; 
v_solver_670_ = lean_ctor_get(v_s_661_, 0);
v___x_671_ = lean_cadical_solver_set(v_solver_670_, v_opt_662_, v_val_663_);
return v___x_671_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_setOption___boxed(lean_object* v_s_672_, lean_object* v_opt_673_, lean_object* v_val_674_, lean_object* v_a_675_){
_start:
{
uint32_t v_val_boxed_676_; uint8_t v_res_677_; lean_object* v_r_678_; 
v_val_boxed_676_ = lean_unbox_uint32(v_val_674_);
lean_dec(v_val_674_);
v_res_677_ = l_Lean_Cadical_Solver_setOption(v_s_672_, v_opt_673_, v_val_boxed_676_);
lean_dec_ref(v_opt_673_);
lean_dec_ref(v_s_672_);
v_r_678_ = lean_box(v_res_677_);
return v_r_678_;
}
}
static lean_object* _init_l_Lean_Cadical_Solver_setLongOption___closed__2(void){
_start:
{
lean_object* v___x_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; 
v___x_681_ = ((lean_object*)(l_Lean_Cadical_Solver_setLongOption___closed__1));
v___x_682_ = lean_unsigned_to_nat(2u);
v___x_683_ = lean_unsigned_to_nat(249u);
v___x_684_ = ((lean_object*)(l_Lean_Cadical_Solver_setLongOption___closed__0));
v___x_685_ = ((lean_object*)(l_Lean_Cadical_Solver_clause___closed__0));
v___x_686_ = l_mkPanicMessageWithDecl(v___x_685_, v___x_684_, v___x_683_, v___x_682_, v___x_681_);
return v___x_686_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_setLongOption(lean_object* v_s_687_, lean_object* v_opt_688_){
_start:
{
uint16_t v___x_690_; uint16_t v___x_691_; uint8_t v___x_692_; 
v___x_690_ = l_Lean_Cadical_Solver_state(v_s_687_);
v___x_691_ = 2;
v___x_692_ = lean_uint16_dec_eq(v___x_690_, v___x_691_);
if (v___x_692_ == 0)
{
lean_object* v___x_693_; uint8_t v___x_694_; 
v___x_693_ = lean_obj_once(&l_Lean_Cadical_Solver_setLongOption___closed__2, &l_Lean_Cadical_Solver_setLongOption___closed__2_once, _init_l_Lean_Cadical_Solver_setLongOption___closed__2);
v___x_694_ = l_panic___at___00Lean_Cadical_Solver_setOption_spec__0(v___x_693_);
return v___x_694_;
}
else
{
lean_object* v_solver_695_; uint8_t v___x_696_; 
v_solver_695_ = lean_ctor_get(v_s_687_, 0);
v___x_696_ = lean_cadical_solver_set_long_option(v_solver_695_, v_opt_688_);
return v___x_696_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_setLongOption___boxed(lean_object* v_s_697_, lean_object* v_opt_698_, lean_object* v_a_699_){
_start:
{
uint8_t v_res_700_; lean_object* v_r_701_; 
v_res_700_ = l_Lean_Cadical_Solver_setLongOption(v_s_697_, v_opt_698_);
lean_dec_ref(v_opt_698_);
lean_dec_ref(v_s_697_);
v_r_701_ = lean_box(v_res_700_);
return v_r_701_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_isValidConfiguration(lean_object* v_opt_702_){
_start:
{
uint8_t v___x_703_; 
v___x_703_ = lean_cadical_solver_is_valid_configuration(v_opt_702_);
return v___x_703_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_isValidConfiguration___boxed(lean_object* v_opt_704_){
_start:
{
uint8_t v_res_705_; lean_object* v_r_706_; 
v_res_705_ = l_Lean_Cadical_Solver_isValidConfiguration(v_opt_704_);
lean_dec_ref(v_opt_704_);
v_r_706_ = lean_box(v_res_705_);
return v_r_706_;
}
}
static lean_object* _init_l_Lean_Cadical_Solver_configure___closed__2(void){
_start:
{
lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
v___x_709_ = ((lean_object*)(l_Lean_Cadical_Solver_configure___closed__1));
v___x_710_ = lean_unsigned_to_nat(2u);
v___x_711_ = lean_unsigned_to_nat(255u);
v___x_712_ = ((lean_object*)(l_Lean_Cadical_Solver_configure___closed__0));
v___x_713_ = ((lean_object*)(l_Lean_Cadical_Solver_clause___closed__0));
v___x_714_ = l_mkPanicMessageWithDecl(v___x_713_, v___x_712_, v___x_711_, v___x_710_, v___x_709_);
return v___x_714_;
}
}
LEAN_EXPORT uint8_t l_Lean_Cadical_Solver_configure(lean_object* v_s_715_, lean_object* v_opt_716_){
_start:
{
uint16_t v___x_718_; uint16_t v___x_719_; uint8_t v___x_720_; 
v___x_718_ = l_Lean_Cadical_Solver_state(v_s_715_);
v___x_719_ = 2;
v___x_720_ = lean_uint16_dec_eq(v___x_718_, v___x_719_);
if (v___x_720_ == 0)
{
lean_object* v___x_721_; uint8_t v___x_722_; 
v___x_721_ = lean_obj_once(&l_Lean_Cadical_Solver_configure___closed__2, &l_Lean_Cadical_Solver_configure___closed__2_once, _init_l_Lean_Cadical_Solver_configure___closed__2);
v___x_722_ = l_panic___at___00Lean_Cadical_Solver_setOption_spec__0(v___x_721_);
return v___x_722_;
}
else
{
lean_object* v_solver_723_; uint8_t v___x_724_; 
v_solver_723_ = lean_ctor_get(v_s_715_, 0);
v___x_724_ = lean_cadical_solver_configure(v_solver_723_, v_opt_716_);
return v___x_724_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_configure___boxed(lean_object* v_s_725_, lean_object* v_opt_726_, lean_object* v_a_727_){
_start:
{
uint8_t v_res_728_; lean_object* v_r_729_; 
v_res_728_ = l_Lean_Cadical_Solver_configure(v_s_725_, v_opt_726_);
lean_dec_ref(v_opt_726_);
lean_dec_ref(v_s_725_);
v_r_729_ = lean_box(v_res_728_);
return v_r_729_;
}
}
static lean_object* _init_l_panic___at___00Lean_Cadical_Solver_terminate_spec__0___closed__0(void){
_start:
{
lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; 
v___x_730_ = lean_box(0);
v___x_731_ = l_instMonadBaseIO;
v___x_732_ = l_instInhabitedOfMonad___redArg(v___x_731_, v___x_730_);
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Cadical_Solver_terminate_spec__0(lean_object* v_msg_733_){
_start:
{
lean_object* v___x_735_; lean_object* v___x_234__overap_736_; lean_object* v___x_737_; 
v___x_735_ = lean_obj_once(&l_panic___at___00Lean_Cadical_Solver_terminate_spec__0___closed__0, &l_panic___at___00Lean_Cadical_Solver_terminate_spec__0___closed__0_once, _init_l_panic___at___00Lean_Cadical_Solver_terminate_spec__0___closed__0);
v___x_234__overap_736_ = lean_panic_fn_borrowed(v___x_735_, v_msg_733_);
v___x_737_ = lean_apply_1(v___x_234__overap_736_, lean_box(0));
return v___x_737_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Cadical_Solver_terminate_spec__0___boxed(lean_object* v_msg_738_, lean_object* v___y_739_){
_start:
{
lean_object* v_res_740_; 
v_res_740_ = l_panic___at___00Lean_Cadical_Solver_terminate_spec__0(v_msg_738_);
return v_res_740_;
}
}
static lean_object* _init_l_Lean_Cadical_Solver_terminate___closed__2(void){
_start:
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_743_ = ((lean_object*)(l_Lean_Cadical_Solver_terminate___closed__1));
v___x_744_ = lean_unsigned_to_nat(2u);
v___x_745_ = lean_unsigned_to_nat(260u);
v___x_746_ = ((lean_object*)(l_Lean_Cadical_Solver_terminate___closed__0));
v___x_747_ = ((lean_object*)(l_Lean_Cadical_Solver_clause___closed__0));
v___x_748_ = l_mkPanicMessageWithDecl(v___x_747_, v___x_746_, v___x_745_, v___x_744_, v___x_743_);
return v___x_748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_terminate(lean_object* v_s_749_){
_start:
{
uint16_t v___x_751_; uint16_t v___x_755_; uint8_t v___x_756_; 
v___x_751_ = l_Lean_Cadical_Solver_state(v_s_749_);
v___x_755_ = 16;
v___x_756_ = lean_uint16_dec_eq(v___x_751_, v___x_755_);
if (v___x_756_ == 0)
{
uint16_t v___x_757_; uint16_t v___x_758_; uint16_t v___x_759_; uint8_t v___x_760_; 
v___x_757_ = 358;
v___x_758_ = lean_uint16_land(v___x_751_, v___x_757_);
v___x_759_ = lean_uint16_once(&l_Lean_Cadical_State_isReady___closed__1, &l_Lean_Cadical_State_isReady___closed__1_once, _init_l_Lean_Cadical_State_isReady___closed__1);
v___x_760_ = lean_uint16_dec_eq(v___x_758_, v___x_759_);
if (v___x_760_ == 0)
{
goto v___jp_752_;
}
else
{
lean_object* v___x_761_; lean_object* v___x_762_; 
v___x_761_ = lean_obj_once(&l_Lean_Cadical_Solver_terminate___closed__2, &l_Lean_Cadical_Solver_terminate___closed__2_once, _init_l_Lean_Cadical_Solver_terminate___closed__2);
v___x_762_ = l_panic___at___00Lean_Cadical_Solver_terminate_spec__0(v___x_761_);
return v___x_762_;
}
}
else
{
goto v___jp_752_;
}
v___jp_752_:
{
lean_object* v_solver_753_; lean_object* v___x_754_; 
v_solver_753_ = lean_ctor_get(v_s_749_, 0);
v___x_754_ = lean_cadical_solver_terminate(v_solver_753_);
return v___x_754_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_terminate___boxed(lean_object* v_s_763_, lean_object* v_a_764_){
_start:
{
lean_object* v_res_765_; 
v_res_765_ = l_Lean_Cadical_Solver_terminate(v_s_763_);
lean_dec_ref(v_s_763_);
return v_res_765_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_printConfigurations(){
_start:
{
lean_object* v___x_767_; 
v___x_767_ = lean_cadical_solver_configurations();
return v___x_767_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_printConfigurations___boxed(lean_object* v_a_768_){
_start:
{
lean_object* v_res_769_; 
v_res_769_ = l_Lean_Cadical_Solver_printConfigurations();
return v_res_769_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_printStatistics(lean_object* v_s_770_){
_start:
{
lean_object* v_solver_772_; lean_object* v___x_773_; 
v_solver_772_ = lean_ctor_get(v_s_770_, 0);
v___x_773_ = lean_cadical_solver_statistics(v_solver_772_);
return v___x_773_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_printStatistics___boxed(lean_object* v_s_774_, lean_object* v_a_775_){
_start:
{
lean_object* v_res_776_; 
v_res_776_ = l_Lean_Cadical_Solver_printStatistics(v_s_774_);
lean_dec_ref(v_s_774_);
return v_res_776_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_printResources(lean_object* v_s_777_){
_start:
{
lean_object* v_solver_779_; lean_object* v___x_780_; 
v_solver_779_ = lean_ctor_get(v_s_777_, 0);
v___x_780_ = lean_cadical_solver_resources(v_solver_779_);
return v___x_780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Cadical_Solver_printResources___boxed(lean_object* v_s_781_, lean_object* v_a_782_){
_start:
{
lean_object* v_res_783_; 
v_res_783_ = l_Lean_Cadical_Solver_printResources(v_s_781_);
lean_dec_ref(v_s_781_);
return v_res_783_;
}
}
lean_object* runtime_initialize_Lean_Cadical_Internal(uint8_t builtin);
lean_object* runtime_initialize_Std_Internal_Sat_CNF_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_SInt_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Cadical_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Cadical_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Internal_Sat_CNF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_SInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Cadical_instInhabitedState_default = _init_l_Lean_Cadical_instInhabitedState_default();
l_Lean_Cadical_instInhabitedState = _init_l_Lean_Cadical_instInhabitedState();
l_Lean_Cadical_State_initializing = _init_l_Lean_Cadical_State_initializing();
l_Lean_Cadical_State_configuring = _init_l_Lean_Cadical_State_configuring();
l_Lean_Cadical_State_steady = _init_l_Lean_Cadical_State_steady();
l_Lean_Cadical_State_adding = _init_l_Lean_Cadical_State_adding();
l_Lean_Cadical_State_solving = _init_l_Lean_Cadical_State_solving();
l_Lean_Cadical_State_satisfied = _init_l_Lean_Cadical_State_satisfied();
l_Lean_Cadical_State_unsatisfied = _init_l_Lean_Cadical_State_unsatisfied();
l_Lean_Cadical_State_deleting = _init_l_Lean_Cadical_State_deleting();
l_Lean_Cadical_State_inconclusive = _init_l_Lean_Cadical_State_inconclusive();
l___private_Lean_Cadical_Basic_0__Lean_Cadical_State_ready = _init_l___private_Lean_Cadical_Basic_0__Lean_Cadical_State_ready();
l___private_Lean_Cadical_Basic_0__Lean_Cadical_State_valid = _init_l___private_Lean_Cadical_Basic_0__Lean_Cadical_State_valid();
l___private_Lean_Cadical_Basic_0__Lean_Cadical_State_invalid = _init_l___private_Lean_Cadical_Basic_0__Lean_Cadical_State_invalid();
l_Lean_Cadical_instInhabitedStatus_default = _init_l_Lean_Cadical_instInhabitedStatus_default();
l_Lean_Cadical_instInhabitedStatus = _init_l_Lean_Cadical_instInhabitedStatus();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Cadical_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Cadical_Internal(uint8_t builtin);
lean_object* initialize_Std_Internal_Sat_CNF_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_SInt_Basic(uint8_t builtin);
lean_object* initialize_Init_System_IO(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Cadical_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Cadical_Internal(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Internal_Sat_CNF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_SInt_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Cadical_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Cadical_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Cadical_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
