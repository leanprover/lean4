// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Cutsat.SearchM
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
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_quoteIfArithTerm(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedState_default;
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_diseq_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_diseq_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_cooper_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_cooper_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__1;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "_inhabitedExprDummy"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__2_value),LEAN_SCALAR_PTR_LITERAL(37, 247, 56, 151, 29, 116, 116, 243)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__4;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__5;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__6;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__7;
static const lean_array_object l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__9;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_ctorIdx___impl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_ctorElim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_ctorElim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_ctorElim(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_rat_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_rat_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_rat_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_rat_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_int_elim___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_int_elim___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_int_elim(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_int_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_Search_instInhabitedKind_default;
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_Search_instInhabitedKind;
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_Search_instBEqKind_beq(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_instBEqKind_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_Cutsat_Search_instBEqKind___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_Cutsat_Search_instBEqKind_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_instBEqKind___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_Search_instBEqKind___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_instBEqKind = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_Search_instBEqKind___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isApprox___redArg(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isApprox___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isApprox(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isApprox___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_setImprecise___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_setImprecise___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_setImprecise(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_setImprecise___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkMaxSteps___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkMaxSteps___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkMaxSteps(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkMaxSteps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_saveSteps___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_saveSteps___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_saveSteps___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_saveSteps___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_saveSteps(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_saveSteps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lia"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "search"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__2_value),LEAN_SCALAR_PTR_LITERAL(87, 130, 109, 65, 232, 6, 169, 172)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__4_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__3_value),LEAN_SCALAR_PTR_LITERAL(116, 65, 210, 255, 142, 133, 148, 120)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__4_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__5_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__7;
static const lean_string_object l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "reordering request for "};
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__8_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_requestReorder(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkCase___lam__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_Cutsat_mkCase___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_Cutsat_mkCase___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkCase___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Cutsat_mkCase___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_mkCase(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkCase___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_ptr_tag(v_t_5_) == 0)
{
lean_object* v_d_7_; lean_object* v___x_8_; 
v_d_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_d_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_d_7_);
return v___x_8_;
}
else
{
lean_object* v_s_9_; lean_object* v_hs_10_; lean_object* v_decVars_11_; lean_object* v___x_12_; 
v_s_9_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_s_9_);
v_hs_10_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_hs_10_);
v_decVars_11_ = lean_ctor_get(v_t_5_, 2);
lean_inc(v_decVars_11_);
lean_dec_ref_known(v_t_5_, 3);
v___x_12_ = lean_apply_3(v_k_6_, v_s_9_, v_hs_10_, v_decVars_11_);
return v___x_12_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorElim(lean_object* v_motive_13_, lean_object* v_ctorIdx_14_, lean_object* v_t_15_, lean_object* v_h_16_, lean_object* v_k_17_){
_start:
{
lean_object* v___x_18_; 
v___x_18_ = l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorElim___redArg(v_t_15_, v_k_17_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorElim___boxed(lean_object* v_motive_19_, lean_object* v_ctorIdx_20_, lean_object* v_t_21_, lean_object* v_h_22_, lean_object* v_k_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorElim(v_motive_19_, v_ctorIdx_20_, v_t_21_, v_h_22_, v_k_23_);
lean_dec(v_ctorIdx_20_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_diseq_elim___redArg(lean_object* v_t_25_, lean_object* v_diseq_26_){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorElim___redArg(v_t_25_, v_diseq_26_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_diseq_elim(lean_object* v_motive_28_, lean_object* v_t_29_, lean_object* v_h_30_, lean_object* v_diseq_31_){
_start:
{
lean_object* v___x_32_; 
v___x_32_ = l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorElim___redArg(v_t_29_, v_diseq_31_);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_cooper_elim___redArg(lean_object* v_t_33_, lean_object* v_cooper_34_){
_start:
{
lean_object* v___x_35_; 
v___x_35_ = l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorElim___redArg(v_t_33_, v_cooper_34_);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_cooper_elim(lean_object* v_motive_36_, lean_object* v_t_37_, lean_object* v_h_38_, lean_object* v_cooper_39_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = l_Lean_Meta_Grind_Arith_Cutsat_CaseKind_ctorElim___redArg(v_t_37_, v_cooper_39_);
return v___x_40_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__0(void){
_start:
{
lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_41_ = lean_unsigned_to_nat(0u);
v___x_42_ = lean_nat_to_int(v___x_41_);
return v___x_42_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__1(void){
_start:
{
lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_43_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__0);
v___x_44_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_44_, 0, v___x_43_);
return v___x_44_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__4(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_48_ = lean_box(0);
v___x_49_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__3));
v___x_50_ = l_Lean_Expr_const___override(v___x_49_, v___x_48_);
return v___x_50_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__5(void){
_start:
{
lean_object* v___x_51_; lean_object* v___x_52_; 
v___x_51_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__4, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__4_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__4);
v___x_52_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_52_, 0, v___x_51_);
return v___x_52_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__6(void){
_start:
{
lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; 
v___x_53_ = lean_box(0);
v___x_54_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__5, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__5_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__5);
v___x_55_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__1, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__1);
v___x_56_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_56_, 0, v___x_55_);
lean_ctor_set(v___x_56_, 1, v___x_54_);
lean_ctor_set(v___x_56_, 2, v___x_53_);
return v___x_56_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__7(void){
_start:
{
lean_object* v___x_57_; lean_object* v___x_58_; uint8_t v___x_59_; lean_object* v___x_60_; 
v___x_57_ = lean_box(0);
v___x_58_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__6, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__6_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__6);
v___x_59_ = 0;
v___x_60_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_60_, 0, v___x_58_);
lean_ctor_set(v___x_60_, 1, v___x_58_);
lean_ctor_set(v___x_60_, 2, v___x_57_);
lean_ctor_set_uint8(v___x_60_, sizeof(void*)*3, v___x_59_);
return v___x_60_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__9(void){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_63_ = lean_box(1);
v___x_64_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__8));
v___x_65_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__7, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__7_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__7);
v___x_66_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_66_, 0, v___x_65_);
lean_ctor_set(v___x_66_, 1, v___x_64_);
lean_ctor_set(v___x_66_, 2, v___x_63_);
return v___x_66_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default(void){
_start:
{
lean_object* v___x_67_; 
v___x_67_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__9, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__9_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default___closed__9);
return v___x_67_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind(void){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default;
return v___x_68_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase_default___closed__0(void){
_start:
{
lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_69_ = l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedState_default;
v___x_70_ = lean_box(0);
v___x_71_ = l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default;
v___x_72_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_72_, 0, v___x_71_);
lean_ctor_set(v___x_72_, 1, v___x_70_);
lean_ctor_set(v___x_72_, 2, v___x_69_);
return v___x_72_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase_default(void){
_start:
{
lean_object* v___x_73_; 
v___x_73_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase_default___closed__0, &l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase_default___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase_default___closed__0);
return v___x_73_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase(void){
_start:
{
lean_object* v___x_74_; 
v___x_74_ = l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase_default;
return v___x_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_ctorIdx___impl(uint8_t v_x_75_){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; 
v___x_76_ = lean_box(v_x_75_);
v___x_77_ = lean_obj_tag_nat(v___x_76_);
lean_dec(v___x_76_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_ctorIdx___impl___boxed(lean_object* v_x_78_){
_start:
{
uint8_t v_x_4__boxed_79_; lean_object* v_res_80_; 
v_x_4__boxed_79_ = lean_unbox(v_x_78_);
v_res_80_ = l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_ctorIdx___impl(v_x_4__boxed_79_);
return v_res_80_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_ctorElim___redArg(lean_object* v_k_81_){
_start:
{
lean_inc(v_k_81_);
return v_k_81_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_ctorElim___redArg___boxed(lean_object* v_k_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_ctorElim___redArg(v_k_82_);
lean_dec(v_k_82_);
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_ctorElim(lean_object* v_motive_84_, lean_object* v_ctorIdx_85_, uint8_t v_t_86_, lean_object* v_h_87_, lean_object* v_k_88_){
_start:
{
lean_inc(v_k_88_);
return v_k_88_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_ctorElim___boxed(lean_object* v_motive_89_, lean_object* v_ctorIdx_90_, lean_object* v_t_91_, lean_object* v_h_92_, lean_object* v_k_93_){
_start:
{
uint8_t v_t_boxed_94_; lean_object* v_res_95_; 
v_t_boxed_94_ = lean_unbox(v_t_91_);
v_res_95_ = l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_ctorElim(v_motive_89_, v_ctorIdx_90_, v_t_boxed_94_, v_h_92_, v_k_93_);
lean_dec(v_k_93_);
lean_dec(v_ctorIdx_90_);
return v_res_95_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_rat_elim___redArg(lean_object* v_rat_96_){
_start:
{
lean_inc(v_rat_96_);
return v_rat_96_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_rat_elim___redArg___boxed(lean_object* v_rat_97_){
_start:
{
lean_object* v_res_98_; 
v_res_98_ = l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_rat_elim___redArg(v_rat_97_);
lean_dec(v_rat_97_);
return v_res_98_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_rat_elim(lean_object* v_motive_99_, uint8_t v_t_100_, lean_object* v_h_101_, lean_object* v_rat_102_){
_start:
{
lean_inc(v_rat_102_);
return v_rat_102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_rat_elim___boxed(lean_object* v_motive_103_, lean_object* v_t_104_, lean_object* v_h_105_, lean_object* v_rat_106_){
_start:
{
uint8_t v_t_boxed_107_; lean_object* v_res_108_; 
v_t_boxed_107_ = lean_unbox(v_t_104_);
v_res_108_ = l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_rat_elim(v_motive_103_, v_t_boxed_107_, v_h_105_, v_rat_106_);
lean_dec(v_rat_106_);
return v_res_108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_int_elim___redArg(lean_object* v_int_109_){
_start:
{
lean_inc(v_int_109_);
return v_int_109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_int_elim___redArg___boxed(lean_object* v_int_110_){
_start:
{
lean_object* v_res_111_; 
v_res_111_ = l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_int_elim___redArg(v_int_110_);
lean_dec(v_int_110_);
return v_res_111_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_int_elim(lean_object* v_motive_112_, uint8_t v_t_113_, lean_object* v_h_114_, lean_object* v_int_115_){
_start:
{
lean_inc(v_int_115_);
return v_int_115_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_int_elim___boxed(lean_object* v_motive_116_, lean_object* v_t_117_, lean_object* v_h_118_, lean_object* v_int_119_){
_start:
{
uint8_t v_t_boxed_120_; lean_object* v_res_121_; 
v_t_boxed_120_ = lean_unbox(v_t_117_);
v_res_121_ = l_Lean_Meta_Grind_Arith_Cutsat_Search_Kind_int_elim(v_motive_116_, v_t_boxed_120_, v_h_118_, v_int_119_);
lean_dec(v_int_119_);
return v_res_121_;
}
}
static uint8_t _init_l_Lean_Meta_Grind_Arith_Cutsat_Search_instInhabitedKind_default(void){
_start:
{
uint8_t v___x_122_; 
v___x_122_ = 0;
return v___x_122_;
}
}
static uint8_t _init_l_Lean_Meta_Grind_Arith_Cutsat_Search_instInhabitedKind(void){
_start:
{
uint8_t v___x_123_; 
v___x_123_ = 0;
return v___x_123_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Arith_Cutsat_Search_instBEqKind_beq(uint8_t v_x_124_, uint8_t v_y_125_){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; uint8_t v___x_130_; 
v___x_126_ = lean_box(v_x_124_);
v___x_127_ = lean_obj_tag_nat(v___x_126_);
lean_dec(v___x_126_);
v___x_128_ = lean_box(v_y_125_);
v___x_129_ = lean_obj_tag_nat(v___x_128_);
lean_dec(v___x_128_);
v___x_130_ = lean_nat_dec_eq(v___x_127_, v___x_129_);
return v___x_130_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_Search_instBEqKind_beq___boxed(lean_object* v_x_131_, lean_object* v_y_132_){
_start:
{
uint8_t v_x_24__boxed_133_; uint8_t v_y_25__boxed_134_; uint8_t v_res_135_; lean_object* v_r_136_; 
v_x_24__boxed_133_ = lean_unbox(v_x_131_);
v_y_25__boxed_134_ = lean_unbox(v_y_132_);
v_res_135_ = l_Lean_Meta_Grind_Arith_Cutsat_Search_instBEqKind_beq(v_x_24__boxed_133_, v_y_25__boxed_134_);
v_r_136_ = lean_box(v_res_135_);
return v_r_136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isApprox___redArg(uint8_t v_a_139_){
_start:
{
uint8_t v___x_141_; uint8_t v___x_142_; uint8_t v_tag_143_; lean_object* v___x_144_; 
v___x_141_ = 0;
v___x_142_ = l_Lean_Meta_Grind_Arith_Cutsat_Search_instBEqKind_beq(v_a_139_, v___x_141_);
v_tag_143_ = 0;
v___x_144_ = lean_box(v___x_142_);
struct lean_results_1 _res = {v___x_144_, v_tag_143_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isApprox___redArg___boxed(lean_object* v_a_145_, lean_object* v_a_146_){
_start:
{
uint8_t v_a_boxed_147_; lean_object* v_res_148_; 
v_a_boxed_147_ = lean_unbox(v_a_145_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isApprox___redArg(v_a_boxed_147_);
v_res_148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_148_, 0, _res.v0);
}
return v_res_148_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isApprox(uint8_t v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_isApprox___redArg(v_a_149_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_isApprox___boxed(lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_){
_start:
{
uint8_t v_a_boxed_177_; lean_object* v_res_178_; 
v_a_boxed_177_ = lean_unbox(v_a_164_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isApprox(v_a_boxed_177_, v_a_165_, v_a_166_, v_a_167_, v_a_168_, v_a_169_, v_a_170_, v_a_171_, v_a_172_, v_a_173_, v_a_174_, v_a_175_);
v_res_178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_178_, 0, _res.v0);
}
lean_dec(v_a_175_);
lean_dec_ref(v_a_174_);
lean_dec(v_a_173_);
lean_dec_ref(v_a_172_);
lean_dec(v_a_171_);
lean_dec_ref(v_a_170_);
lean_dec(v_a_169_);
lean_dec_ref(v_a_168_);
lean_dec(v_a_167_);
lean_dec(v_a_166_);
lean_dec(v_a_165_);
return v_res_178_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_setImprecise___redArg(lean_object* v_a_179_){
_start:
{
lean_object* v___x_181_; lean_object* v_cases_182_; lean_object* v_decVars_183_; lean_object* v_steps_184_; lean_object* v_reorderRequest_x3f_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_196_; 
v___x_181_ = lean_st_ref_take(v_a_179_);
v_cases_182_ = lean_ctor_get(v___x_181_, 0);
v_decVars_183_ = lean_ctor_get(v___x_181_, 1);
v_steps_184_ = lean_ctor_get(v___x_181_, 2);
v_reorderRequest_x3f_185_ = lean_ctor_get(v___x_181_, 3);
v_isSharedCheck_196_ = !lean_is_exclusive(v___x_181_);
if (v_isSharedCheck_196_ == 0)
{
v___x_187_ = v___x_181_;
v_isShared_188_ = v_isSharedCheck_196_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_reorderRequest_x3f_185_);
lean_inc(v_steps_184_);
lean_inc(v_decVars_183_);
lean_inc(v_cases_182_);
lean_dec(v___x_181_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_196_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v___x_189_; uint8_t v___x_190_; lean_object* v___x_192_; 
v___x_189_ = lean_box(0);
v___x_190_ = 0;
if (v_isShared_188_ == 0)
{
v___x_192_ = v___x_187_;
goto v_reusejp_191_;
}
else
{
lean_object* v_reuseFailAlloc_195_; 
v_reuseFailAlloc_195_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_195_, 0, v_cases_182_);
lean_ctor_set(v_reuseFailAlloc_195_, 1, v_decVars_183_);
lean_ctor_set(v_reuseFailAlloc_195_, 2, v_steps_184_);
lean_ctor_set(v_reuseFailAlloc_195_, 3, v_reorderRequest_x3f_185_);
v___x_192_ = v_reuseFailAlloc_195_;
goto v_reusejp_191_;
}
v_reusejp_191_:
{
lean_object* v___x_193_; uint8_t v_tag_194_; 
lean_ctor_set_uint8(v___x_192_, sizeof(void*)*4, v___x_190_);
v___x_193_ = lean_st_ref_put(v_a_179_, v___x_192_);
v_tag_194_ = 0;
struct lean_results_1 _res = {v___x_189_, v_tag_194_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_setImprecise___redArg___boxed(lean_object* v_a_197_, lean_object* v_a_198_){
_start:
{
lean_object* v_res_199_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_setImprecise___redArg(v_a_197_);
v_res_199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_199_, 0, _res.v0);
}
lean_dec(v_a_197_);
return v_res_199_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_setImprecise(uint8_t v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_setImprecise___redArg(v_a_201_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_setImprecise___boxed(lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_){
_start:
{
uint8_t v_a_boxed_228_; lean_object* v_res_229_; 
v_a_boxed_228_ = lean_unbox(v_a_215_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_setImprecise(v_a_boxed_228_, v_a_216_, v_a_217_, v_a_218_, v_a_219_, v_a_220_, v_a_221_, v_a_222_, v_a_223_, v_a_224_, v_a_225_, v_a_226_);
v_res_229_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_229_, 0, _res.v0);
}
lean_dec(v_a_226_);
lean_dec_ref(v_a_225_);
lean_dec(v_a_224_);
lean_dec_ref(v_a_223_);
lean_dec(v_a_222_);
lean_dec_ref(v_a_221_);
lean_dec(v_a_220_);
lean_dec_ref(v_a_219_);
lean_dec(v_a_218_);
lean_dec(v_a_217_);
lean_dec(v_a_216_);
return v_res_229_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkMaxSteps___redArg(lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_){
_start:
{
lean_object* v___x_235_; lean_object* v_cases_236_; uint8_t v_precise_237_; lean_object* v_decVars_238_; lean_object* v_steps_239_; lean_object* v_reorderRequest_x3f_240_; lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_264_; 
v___x_235_ = lean_st_ref_take(v_a_230_);
v_cases_236_ = lean_ctor_get(v___x_235_, 0);
v_precise_237_ = lean_ctor_get_uint8(v___x_235_, sizeof(void*)*4);
v_decVars_238_ = lean_ctor_get(v___x_235_, 1);
v_steps_239_ = lean_ctor_get(v___x_235_, 2);
v_reorderRequest_x3f_240_ = lean_ctor_get(v___x_235_, 3);
v_isSharedCheck_264_ = !lean_is_exclusive(v___x_235_);
if (v_isSharedCheck_264_ == 0)
{
v___x_242_ = v___x_235_;
v_isShared_243_ = v_isSharedCheck_264_;
goto v_resetjp_241_;
}
else
{
lean_inc(v_reorderRequest_x3f_240_);
lean_inc(v_steps_239_);
lean_inc(v_decVars_238_);
lean_inc(v_cases_236_);
lean_dec(v___x_235_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_264_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_247_; 
v___x_244_ = lean_unsigned_to_nat(1u);
v___x_245_ = lean_nat_add(v_steps_239_, v___x_244_);
lean_dec(v_steps_239_);
if (v_isShared_243_ == 0)
{
lean_ctor_set(v___x_242_, 2, v___x_245_);
v___x_247_ = v___x_242_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_263_, 0, v_cases_236_);
lean_ctor_set(v_reuseFailAlloc_263_, 1, v_decVars_238_);
lean_ctor_set(v_reuseFailAlloc_263_, 2, v___x_245_);
lean_ctor_set(v_reuseFailAlloc_263_, 3, v_reorderRequest_x3f_240_);
lean_ctor_set_uint8(v_reuseFailAlloc_263_, sizeof(void*)*4, v_precise_237_);
v___x_247_ = v_reuseFailAlloc_263_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
lean_object* v___x_248_; lean_object* v___y_249_; uint8_t v___y_250_; 
v___x_248_ = lean_st_ref_put(v_a_230_, v___x_247_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_231_, v_a_233_);
v___y_249_ = _res.v0;
v___y_250_ = _res.v1;
}
if (v___y_250_ == 0)
{
lean_object* v___x_251_; lean_object* v___y_252_; uint8_t v___y_253_; 
v___x_251_ = lean_st_ref_get(v_a_230_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_232_);
v___y_252_ = _res.v0;
v___y_253_ = _res.v1;
}
if (v___y_253_ == 0)
{
lean_object* v_liaSteps_254_; lean_object* v_steps_255_; lean_object* v_steps_256_; lean_object* v___x_257_; uint8_t v___x_258_; uint8_t v_tag_259_; lean_object* v___x_260_; 
v_liaSteps_254_ = lean_ctor_get(v___y_252_, 11);
lean_inc(v_liaSteps_254_);
lean_dec(v___y_252_);
v_steps_255_ = lean_ctor_get(v___y_249_, 15);
lean_inc(v_steps_255_);
lean_dec(v___y_249_);
v_steps_256_ = lean_ctor_get(v___x_251_, 2);
lean_inc(v_steps_256_);
lean_dec(v___x_251_);
v___x_257_ = lean_nat_add(v_steps_255_, v_steps_256_);
lean_dec(v_steps_256_);
lean_dec(v_steps_255_);
v___x_258_ = lean_nat_dec_lt(v_liaSteps_254_, v___x_257_);
lean_dec(v___x_257_);
lean_dec(v_liaSteps_254_);
v_tag_259_ = 0;
v___x_260_ = lean_box(v___x_258_);
struct lean_results_1 _res = {v___x_260_, v_tag_259_};
return _res;
}
else
{
uint8_t v_tag_261_; 
lean_dec(v___x_251_);
lean_dec(v___y_249_);
v_tag_261_ = 1;
struct lean_results_1 _res = {v___y_252_, v_tag_261_};
return _res;
}
}
else
{
uint8_t v_tag_262_; 
v_tag_262_ = 1;
struct lean_results_1 _res = {v___y_249_, v_tag_262_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkMaxSteps___redArg___boxed(lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_){
_start:
{
lean_object* v_res_270_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkMaxSteps___redArg(v_a_265_, v_a_266_, v_a_267_, v_a_268_);
v_res_270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_270_, 0, _res.v0);
}
lean_dec_ref(v_a_268_);
lean_dec_ref(v_a_267_);
lean_dec(v_a_266_);
lean_dec(v_a_265_);
return v_res_270_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_checkMaxSteps(uint8_t v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_checkMaxSteps___redArg(v_a_272_, v_a_273_, v_a_275_, v_a_281_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_checkMaxSteps___boxed(lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_){
_start:
{
uint8_t v_a_boxed_299_; lean_object* v_res_300_; 
v_a_boxed_299_ = lean_unbox(v_a_286_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_checkMaxSteps(v_a_boxed_299_, v_a_287_, v_a_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_, v_a_297_);
v_res_300_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_300_, 0, _res.v0);
}
lean_dec(v_a_297_);
lean_dec_ref(v_a_296_);
lean_dec(v_a_295_);
lean_dec_ref(v_a_294_);
lean_dec(v_a_293_);
lean_dec_ref(v_a_292_);
lean_dec(v_a_291_);
lean_dec_ref(v_a_290_);
lean_dec(v_a_289_);
lean_dec(v_a_288_);
lean_dec(v_a_287_);
return v_res_300_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_saveSteps___redArg___lam__0(lean_object* v_steps_301_, lean_object* v_s_302_){
_start:
{
lean_object* v_vars_303_; lean_object* v_varMap_304_; lean_object* v_varsHistory_305_; lean_object* v_natToIntMap_306_; lean_object* v_natDef_307_; lean_object* v_dvds_308_; lean_object* v_lowers_309_; lean_object* v_uppers_310_; lean_object* v_diseqs_311_; lean_object* v_elimEqs_312_; lean_object* v_active_313_; lean_object* v_elimStack_314_; lean_object* v_occurs_315_; lean_object* v_assignment_316_; lean_object* v_nextCnstrId_317_; uint8_t v_caseSplits_318_; lean_object* v_steps_319_; lean_object* v_penalties_320_; lean_object* v_numReorderRequests_321_; lean_object* v_conflict_x3f_322_; lean_object* v_diseqSplits_323_; lean_object* v_divMod_324_; uint8_t v_usedCommRing_325_; lean_object* v_nonlinearOccs_326_; lean_object* v___x_328_; uint8_t v_isShared_329_; uint8_t v_isSharedCheck_334_; 
v_vars_303_ = lean_ctor_get(v_s_302_, 0);
v_varMap_304_ = lean_ctor_get(v_s_302_, 1);
v_varsHistory_305_ = lean_ctor_get(v_s_302_, 2);
v_natToIntMap_306_ = lean_ctor_get(v_s_302_, 3);
v_natDef_307_ = lean_ctor_get(v_s_302_, 4);
v_dvds_308_ = lean_ctor_get(v_s_302_, 5);
v_lowers_309_ = lean_ctor_get(v_s_302_, 6);
v_uppers_310_ = lean_ctor_get(v_s_302_, 7);
v_diseqs_311_ = lean_ctor_get(v_s_302_, 8);
v_elimEqs_312_ = lean_ctor_get(v_s_302_, 9);
v_active_313_ = lean_ctor_get(v_s_302_, 10);
v_elimStack_314_ = lean_ctor_get(v_s_302_, 11);
v_occurs_315_ = lean_ctor_get(v_s_302_, 12);
v_assignment_316_ = lean_ctor_get(v_s_302_, 13);
v_nextCnstrId_317_ = lean_ctor_get(v_s_302_, 14);
v_caseSplits_318_ = lean_ctor_get_uint8(v_s_302_, sizeof(void*)*22);
v_steps_319_ = lean_ctor_get(v_s_302_, 15);
v_penalties_320_ = lean_ctor_get(v_s_302_, 16);
v_numReorderRequests_321_ = lean_ctor_get(v_s_302_, 17);
v_conflict_x3f_322_ = lean_ctor_get(v_s_302_, 18);
v_diseqSplits_323_ = lean_ctor_get(v_s_302_, 19);
v_divMod_324_ = lean_ctor_get(v_s_302_, 20);
v_usedCommRing_325_ = lean_ctor_get_uint8(v_s_302_, sizeof(void*)*22 + 1);
v_nonlinearOccs_326_ = lean_ctor_get(v_s_302_, 21);
v_isSharedCheck_334_ = !lean_is_exclusive(v_s_302_);
if (v_isSharedCheck_334_ == 0)
{
v___x_328_ = v_s_302_;
v_isShared_329_ = v_isSharedCheck_334_;
goto v_resetjp_327_;
}
else
{
lean_inc(v_nonlinearOccs_326_);
lean_inc(v_divMod_324_);
lean_inc(v_diseqSplits_323_);
lean_inc(v_conflict_x3f_322_);
lean_inc(v_numReorderRequests_321_);
lean_inc(v_penalties_320_);
lean_inc(v_steps_319_);
lean_inc(v_nextCnstrId_317_);
lean_inc(v_assignment_316_);
lean_inc(v_occurs_315_);
lean_inc(v_elimStack_314_);
lean_inc(v_active_313_);
lean_inc(v_elimEqs_312_);
lean_inc(v_diseqs_311_);
lean_inc(v_uppers_310_);
lean_inc(v_lowers_309_);
lean_inc(v_dvds_308_);
lean_inc(v_natDef_307_);
lean_inc(v_natToIntMap_306_);
lean_inc(v_varsHistory_305_);
lean_inc(v_varMap_304_);
lean_inc(v_vars_303_);
lean_dec(v_s_302_);
v___x_328_ = lean_box(0);
v_isShared_329_ = v_isSharedCheck_334_;
goto v_resetjp_327_;
}
v_resetjp_327_:
{
lean_object* v___x_330_; lean_object* v___x_332_; 
v___x_330_ = lean_nat_add(v_steps_319_, v_steps_301_);
lean_dec(v_steps_319_);
if (v_isShared_329_ == 0)
{
lean_ctor_set(v___x_328_, 15, v___x_330_);
v___x_332_ = v___x_328_;
goto v_reusejp_331_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v_vars_303_);
lean_ctor_set(v_reuseFailAlloc_333_, 1, v_varMap_304_);
lean_ctor_set(v_reuseFailAlloc_333_, 2, v_varsHistory_305_);
lean_ctor_set(v_reuseFailAlloc_333_, 3, v_natToIntMap_306_);
lean_ctor_set(v_reuseFailAlloc_333_, 4, v_natDef_307_);
lean_ctor_set(v_reuseFailAlloc_333_, 5, v_dvds_308_);
lean_ctor_set(v_reuseFailAlloc_333_, 6, v_lowers_309_);
lean_ctor_set(v_reuseFailAlloc_333_, 7, v_uppers_310_);
lean_ctor_set(v_reuseFailAlloc_333_, 8, v_diseqs_311_);
lean_ctor_set(v_reuseFailAlloc_333_, 9, v_elimEqs_312_);
lean_ctor_set(v_reuseFailAlloc_333_, 10, v_active_313_);
lean_ctor_set(v_reuseFailAlloc_333_, 11, v_elimStack_314_);
lean_ctor_set(v_reuseFailAlloc_333_, 12, v_occurs_315_);
lean_ctor_set(v_reuseFailAlloc_333_, 13, v_assignment_316_);
lean_ctor_set(v_reuseFailAlloc_333_, 14, v_nextCnstrId_317_);
lean_ctor_set(v_reuseFailAlloc_333_, 15, v___x_330_);
lean_ctor_set(v_reuseFailAlloc_333_, 16, v_penalties_320_);
lean_ctor_set(v_reuseFailAlloc_333_, 17, v_numReorderRequests_321_);
lean_ctor_set(v_reuseFailAlloc_333_, 18, v_conflict_x3f_322_);
lean_ctor_set(v_reuseFailAlloc_333_, 19, v_diseqSplits_323_);
lean_ctor_set(v_reuseFailAlloc_333_, 20, v_divMod_324_);
lean_ctor_set(v_reuseFailAlloc_333_, 21, v_nonlinearOccs_326_);
lean_ctor_set_uint8(v_reuseFailAlloc_333_, sizeof(void*)*22, v_caseSplits_318_);
lean_ctor_set_uint8(v_reuseFailAlloc_333_, sizeof(void*)*22 + 1, v_usedCommRing_325_);
v___x_332_ = v_reuseFailAlloc_333_;
goto v_reusejp_331_;
}
v_reusejp_331_:
{
return v___x_332_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_saveSteps___redArg___lam__0___boxed(lean_object* v_steps_335_, lean_object* v_s_336_){
_start:
{
lean_object* v_res_337_; 
v_res_337_ = l_Lean_Meta_Grind_Arith_Cutsat_saveSteps___redArg___lam__0(v_steps_335_, v_s_336_);
lean_dec(v_steps_335_);
return v_res_337_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_saveSteps___redArg(lean_object* v_a_338_, lean_object* v_a_339_){
_start:
{
lean_object* v___x_341_; lean_object* v_steps_342_; lean_object* v___f_343_; lean_object* v___x_344_; 
v___x_341_ = lean_st_ref_get(v_a_338_);
v_steps_342_ = lean_ctor_get(v___x_341_, 2);
lean_inc(v_steps_342_);
lean_dec(v___x_341_);
v___f_343_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_saveSteps___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_343_, 0, v_steps_342_);
v___x_344_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_344_, v___f_343_, v_a_339_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_saveSteps___redArg___boxed(lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_){
_start:
{
lean_object* v_res_350_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_saveSteps___redArg(v_a_347_, v_a_348_);
v_res_350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_350_, 0, _res.v0);
}
lean_dec(v_a_348_);
lean_dec(v_a_347_);
return v_res_350_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_saveSteps(uint8_t v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_saveSteps___redArg(v_a_352_, v_a_353_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_saveSteps___boxed(lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_){
_start:
{
uint8_t v_a_boxed_379_; lean_object* v_res_380_; 
v_a_boxed_379_ = lean_unbox(v_a_366_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_saveSteps(v_a_boxed_379_, v_a_367_, v_a_368_, v_a_369_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_, v_a_376_, v_a_377_);
v_res_380_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_380_, 0, _res.v0);
}
lean_dec(v_a_377_);
lean_dec_ref(v_a_376_);
lean_dec(v_a_375_);
lean_dec_ref(v_a_374_);
lean_dec(v_a_373_);
lean_dec_ref(v_a_372_);
lean_dec(v_a_371_);
lean_dec_ref(v_a_370_);
lean_dec(v_a_369_);
lean_dec(v_a_368_);
lean_dec(v_a_367_);
return v_res_380_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0_spec__0(lean_object* v_msgData_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_){
_start:
{
lean_object* v___x_387_; lean_object* v_env_388_; uint8_t v___x_389_; lean_object* v_env_390_; lean_object* v___x_391_; lean_object* v_toCold_392_; lean_object* v_mctx_393_; lean_object* v_lctx_394_; lean_object* v_options_395_; lean_object* v___x_396_; lean_object* v___x_397_; uint8_t v_tag_398_; 
v___x_387_ = lean_st_ref_get(v___y_385_);
v_env_388_ = lean_ctor_get(v___x_387_, 0);
lean_inc_ref(v_env_388_);
lean_dec(v___x_387_);
v___x_389_ = 0;
v_env_390_ = l_Lean_Environment_setRecordingDeps(v_env_388_, v___x_389_);
v___x_391_ = lean_st_ref_get(v___y_383_);
v_toCold_392_ = lean_ctor_get(v___y_384_, 0);
v_mctx_393_ = lean_ctor_get(v___x_391_, 0);
lean_inc_ref(v_mctx_393_);
lean_dec(v___x_391_);
v_lctx_394_ = lean_ctor_get(v___y_382_, 2);
v_options_395_ = lean_ctor_get(v_toCold_392_, 2);
lean_inc_ref(v_options_395_);
lean_inc_ref(v_lctx_394_);
v___x_396_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_396_, 0, v_env_390_);
lean_ctor_set(v___x_396_, 1, v_mctx_393_);
lean_ctor_set(v___x_396_, 2, v_lctx_394_);
lean_ctor_set(v___x_396_, 3, v_options_395_);
v___x_397_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_397_, 0, v___x_396_);
lean_ctor_set(v___x_397_, 1, v_msgData_381_);
v_tag_398_ = 0;
struct lean_results_1 _res = {v___x_397_, v_tag_398_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0_spec__0___boxed(lean_object* v_msgData_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_){
_start:
{
lean_object* v_res_405_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0_spec__0(v_msgData_399_, v___y_400_, v___y_401_, v___y_402_, v___y_403_);
v_res_405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_405_, 0, _res.v0);
}
lean_dec(v___y_403_);
lean_dec_ref(v___y_402_);
lean_dec(v___y_401_);
lean_dec_ref(v___y_400_);
return v_res_405_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___redArg(lean_object* v_cls_409_, lean_object* v_msg_410_, lean_object* v___y_411_, lean_object* v___y_412_, lean_object* v___y_413_, lean_object* v___y_414_){
_start:
{
lean_object* v_ref_416_; lean_object* v___y_417_; uint8_t v___y_418_; lean_object* v___x_419_; lean_object* v_traceState_420_; lean_object* v_env_421_; lean_object* v_nextMacroScope_422_; lean_object* v_ngen_423_; lean_object* v_auxDeclNGen_424_; lean_object* v_cache_425_; lean_object* v_recordedDeps_426_; lean_object* v_messages_427_; lean_object* v_infoState_428_; lean_object* v_snapshotTasks_429_; lean_object* v___x_431_; uint8_t v_isShared_432_; uint8_t v_isSharedCheck_457_; 
v_ref_416_ = lean_ctor_get(v___y_413_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0_spec__0(v_msg_410_, v___y_411_, v___y_412_, v___y_413_, v___y_414_);
v___y_417_ = _res.v0;
v___y_418_ = _res.v1;
}
v___x_419_ = lean_st_ref_take(v___y_414_);
v_traceState_420_ = lean_ctor_get(v___x_419_, 4);
v_env_421_ = lean_ctor_get(v___x_419_, 0);
v_nextMacroScope_422_ = lean_ctor_get(v___x_419_, 1);
v_ngen_423_ = lean_ctor_get(v___x_419_, 2);
v_auxDeclNGen_424_ = lean_ctor_get(v___x_419_, 3);
v_cache_425_ = lean_ctor_get(v___x_419_, 5);
v_recordedDeps_426_ = lean_ctor_get(v___x_419_, 6);
v_messages_427_ = lean_ctor_get(v___x_419_, 7);
v_infoState_428_ = lean_ctor_get(v___x_419_, 8);
v_snapshotTasks_429_ = lean_ctor_get(v___x_419_, 9);
v_isSharedCheck_457_ = !lean_is_exclusive(v___x_419_);
if (v_isSharedCheck_457_ == 0)
{
v___x_431_ = v___x_419_;
v_isShared_432_ = v_isSharedCheck_457_;
goto v_resetjp_430_;
}
else
{
lean_inc(v_snapshotTasks_429_);
lean_inc(v_infoState_428_);
lean_inc(v_messages_427_);
lean_inc(v_recordedDeps_426_);
lean_inc(v_cache_425_);
lean_inc(v_traceState_420_);
lean_inc(v_auxDeclNGen_424_);
lean_inc(v_ngen_423_);
lean_inc(v_nextMacroScope_422_);
lean_inc(v_env_421_);
lean_dec(v___x_419_);
v___x_431_ = lean_box(0);
v_isShared_432_ = v_isSharedCheck_457_;
goto v_resetjp_430_;
}
v_resetjp_430_:
{
uint64_t v_tid_433_; lean_object* v_traces_434_; lean_object* v___x_436_; uint8_t v_isShared_437_; uint8_t v_isSharedCheck_456_; 
v_tid_433_ = lean_ctor_get_uint64(v_traceState_420_, sizeof(void*)*1);
v_traces_434_ = lean_ctor_get(v_traceState_420_, 0);
v_isSharedCheck_456_ = !lean_is_exclusive(v_traceState_420_);
if (v_isSharedCheck_456_ == 0)
{
v___x_436_ = v_traceState_420_;
v_isShared_437_ = v_isSharedCheck_456_;
goto v_resetjp_435_;
}
else
{
lean_inc(v_traces_434_);
lean_dec(v_traceState_420_);
v___x_436_ = lean_box(0);
v_isShared_437_ = v_isSharedCheck_456_;
goto v_resetjp_435_;
}
v_resetjp_435_:
{
lean_object* v___x_438_; lean_object* v___x_439_; double v___x_440_; uint8_t v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_449_; 
v___x_438_ = lean_box(0);
v___x_439_ = lean_box(0);
v___x_440_ = lean_float_of_bits(0ULL);
v___x_441_ = 0;
v___x_442_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___redArg___closed__0));
v___x_443_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_443_, 0, v_cls_409_);
lean_ctor_set(v___x_443_, 1, v___x_439_);
lean_ctor_set(v___x_443_, 2, v___x_442_);
lean_ctor_set_float(v___x_443_, sizeof(void*)*3, v___x_440_);
lean_ctor_set_float(v___x_443_, sizeof(void*)*3 + 8, v___x_440_);
lean_ctor_set_uint8(v___x_443_, sizeof(void*)*3 + 16, v___x_441_);
v___x_444_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___redArg___closed__1));
v___x_445_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_445_, 0, v___x_443_);
lean_ctor_set(v___x_445_, 1, v___y_417_);
lean_ctor_set(v___x_445_, 2, v___x_444_);
lean_inc(v_ref_416_);
v___x_446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_446_, 0, v_ref_416_);
lean_ctor_set(v___x_446_, 1, v___x_445_);
v___x_447_ = l_Lean_PersistentArray_push___redArg(v_traces_434_, v___x_446_);
if (v_isShared_437_ == 0)
{
lean_ctor_set(v___x_436_, 0, v___x_447_);
v___x_449_ = v___x_436_;
goto v_reusejp_448_;
}
else
{
lean_object* v_reuseFailAlloc_455_; 
v_reuseFailAlloc_455_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_455_, 0, v___x_447_);
lean_ctor_set_uint64(v_reuseFailAlloc_455_, sizeof(void*)*1, v_tid_433_);
v___x_449_ = v_reuseFailAlloc_455_;
goto v_reusejp_448_;
}
v_reusejp_448_:
{
lean_object* v___x_451_; 
if (v_isShared_432_ == 0)
{
lean_ctor_set(v___x_431_, 4, v___x_449_);
v___x_451_ = v___x_431_;
goto v_reusejp_450_;
}
else
{
lean_object* v_reuseFailAlloc_454_; 
v_reuseFailAlloc_454_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_454_, 0, v_env_421_);
lean_ctor_set(v_reuseFailAlloc_454_, 1, v_nextMacroScope_422_);
lean_ctor_set(v_reuseFailAlloc_454_, 2, v_ngen_423_);
lean_ctor_set(v_reuseFailAlloc_454_, 3, v_auxDeclNGen_424_);
lean_ctor_set(v_reuseFailAlloc_454_, 4, v___x_449_);
lean_ctor_set(v_reuseFailAlloc_454_, 5, v_cache_425_);
lean_ctor_set(v_reuseFailAlloc_454_, 6, v_recordedDeps_426_);
lean_ctor_set(v_reuseFailAlloc_454_, 7, v_messages_427_);
lean_ctor_set(v_reuseFailAlloc_454_, 8, v_infoState_428_);
lean_ctor_set(v_reuseFailAlloc_454_, 9, v_snapshotTasks_429_);
v___x_451_ = v_reuseFailAlloc_454_;
goto v_reusejp_450_;
}
v_reusejp_450_:
{
lean_object* v___x_452_; uint8_t v_tag_453_; 
v___x_452_ = lean_st_ref_put(v___y_414_, v___x_451_);
v_tag_453_ = 0;
struct lean_results_1 _res = {v___x_438_, v_tag_453_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___redArg___boxed(lean_object* v_cls_458_, lean_object* v_msg_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_){
_start:
{
lean_object* v_res_465_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___redArg(v_cls_458_, v_msg_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_);
v_res_465_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_465_, 0, _res.v0);
}
lean_dec(v___y_463_);
lean_dec_ref(v___y_462_);
lean_dec(v___y_461_);
lean_dec_ref(v___y_460_);
return v_res_465_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__7(void){
_start:
{
lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
v___x_478_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__4));
v___x_479_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__6));
v___x_480_ = l_Lean_Name_append(v___x_479_, v___x_478_);
return v___x_480_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__9(void){
_start:
{
lean_object* v___x_482_; lean_object* v___x_483_; 
v___x_482_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__8));
v___x_483_ = l_Lean_stringToMessageData(v___x_482_);
return v___x_483_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_requestReorder(lean_object* v_x_484_, uint8_t v_a_485_, lean_object* v_a_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_){
_start:
{
lean_object* v___y_498_; uint8_t v___y_499_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_487_, v_a_495_);
v___y_498_ = _res.v0;
v___y_499_ = _res.v1;
}
if (v___y_499_ == 0)
{
lean_object* v___y_500_; uint8_t v___y_501_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_489_);
v___y_500_ = _res.v0;
v___y_501_ = _res.v1;
}
if (v___y_501_ == 0)
{
lean_object* v_liaReorders_502_; lean_object* v_numReorderRequests_503_; uint8_t v___x_504_; 
v_liaReorders_502_ = lean_ctor_get(v___y_500_, 12);
lean_inc(v_liaReorders_502_);
lean_dec(v___y_500_);
v_numReorderRequests_503_ = lean_ctor_get(v___y_498_, 17);
lean_inc(v_numReorderRequests_503_);
lean_dec(v___y_498_);
v___x_504_ = lean_nat_dec_le(v_liaReorders_502_, v_numReorderRequests_503_);
lean_dec(v_numReorderRequests_503_);
lean_dec(v_liaReorders_502_);
if (v___x_504_ == 0)
{
lean_object* v___y_505_; uint8_t v___y_506_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_getVar___redArg(v_x_484_, v_a_487_, v_a_495_);
v___y_505_ = _res.v0;
v___y_506_ = _res.v1;
}
if (v___y_506_ == 0)
{
lean_object* v___y_508_; lean_object* v_toCold_527_; lean_object* v_options_528_; uint8_t v_hasTrace_529_; 
v_toCold_527_ = lean_ctor_get(v_a_495_, 0);
v_options_528_ = lean_ctor_get(v_toCold_527_, 2);
v_hasTrace_529_ = lean_ctor_get_uint8(v_options_528_, sizeof(void*)*1);
if (v_hasTrace_529_ == 0)
{
v___y_508_ = v_a_486_;
goto v___jp_507_;
}
else
{
lean_object* v_inheritedTraceOptions_530_; lean_object* v___x_531_; lean_object* v___x_532_; uint8_t v___x_533_; 
v_inheritedTraceOptions_530_ = lean_ctor_get(v_toCold_527_, 11);
v___x_531_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__4));
v___x_532_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__7, &l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__7_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__7);
v___x_533_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_530_, v_options_528_, v___x_532_);
if (v___x_533_ == 0)
{
v___y_508_ = v_a_486_;
goto v___jp_507_;
}
else
{
lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___y_537_; uint8_t v___y_538_; 
v___x_534_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__9, &l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__9_once, _init_l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___closed__9);
lean_inc(v___y_505_);
v___x_535_ = l_Lean_Meta_Grind_Arith_quoteIfArithTerm(v___y_505_);
v___x_536_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_536_, 0, v___x_534_);
lean_ctor_set(v___x_536_, 1, v___x_535_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___redArg(v___x_531_, v___x_536_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
v___y_537_ = _res.v0;
v___y_538_ = _res.v1;
}
if (v___y_538_ == 0)
{
lean_dec(v___y_537_);
v___y_508_ = v_a_486_;
goto v___jp_507_;
}
else
{
uint8_t v_tag_539_; 
lean_dec(v___y_505_);
v_tag_539_ = 1;
struct lean_results_1 _res = {v___y_537_, v_tag_539_};
return _res;
}
}
}
v___jp_507_:
{
lean_object* v___x_509_; lean_object* v_cases_510_; uint8_t v_precise_511_; lean_object* v_decVars_512_; lean_object* v_steps_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_525_; 
v___x_509_ = lean_st_ref_take(v___y_508_);
v_cases_510_ = lean_ctor_get(v___x_509_, 0);
v_precise_511_ = lean_ctor_get_uint8(v___x_509_, sizeof(void*)*4);
v_decVars_512_ = lean_ctor_get(v___x_509_, 1);
v_steps_513_ = lean_ctor_get(v___x_509_, 2);
v_isSharedCheck_525_ = !lean_is_exclusive(v___x_509_);
if (v_isSharedCheck_525_ == 0)
{
lean_object* v_unused_526_; 
v_unused_526_ = lean_ctor_get(v___x_509_, 3);
lean_dec(v_unused_526_);
v___x_515_ = v___x_509_;
v_isShared_516_ = v_isSharedCheck_525_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_steps_513_);
lean_inc(v_decVars_512_);
lean_inc(v_cases_510_);
lean_dec(v___x_509_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_525_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
lean_object* v___x_517_; lean_object* v___x_519_; 
v___x_517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_517_, 0, v___y_505_);
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 3, v___x_517_);
v___x_519_ = v___x_515_;
goto v_reusejp_518_;
}
else
{
lean_object* v_reuseFailAlloc_524_; 
v_reuseFailAlloc_524_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_524_, 0, v_cases_510_);
lean_ctor_set(v_reuseFailAlloc_524_, 1, v_decVars_512_);
lean_ctor_set(v_reuseFailAlloc_524_, 2, v_steps_513_);
lean_ctor_set(v_reuseFailAlloc_524_, 3, v___x_517_);
lean_ctor_set_uint8(v_reuseFailAlloc_524_, sizeof(void*)*4, v_precise_511_);
v___x_519_ = v_reuseFailAlloc_524_;
goto v_reusejp_518_;
}
v_reusejp_518_:
{
lean_object* v___x_520_; uint8_t v___x_521_; uint8_t v_tag_522_; lean_object* v___x_523_; 
v___x_520_ = lean_st_ref_put(v___y_508_, v___x_519_);
v___x_521_ = 1;
v_tag_522_ = 0;
v___x_523_ = lean_box(v___x_521_);
struct lean_results_1 _res = {v___x_523_, v_tag_522_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_540_; 
v_tag_540_ = 1;
struct lean_results_1 _res = {v___y_505_, v_tag_540_};
return _res;
}
}
else
{
uint8_t v___x_541_; uint8_t v_tag_542_; lean_object* v___x_543_; 
v___x_541_ = 0;
v_tag_542_ = 0;
v___x_543_ = lean_box(v___x_541_);
struct lean_results_1 _res = {v___x_543_, v_tag_542_};
return _res;
}
}
else
{
uint8_t v_tag_544_; 
lean_dec(v___y_498_);
v_tag_544_ = 1;
struct lean_results_1 _res = {v___y_500_, v_tag_544_};
return _res;
}
}
else
{
uint8_t v_tag_545_; 
v_tag_545_ = 1;
struct lean_results_1 _res = {v___y_498_, v_tag_545_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_requestReorder___boxed(lean_object* v_x_546_, lean_object* v_a_547_, lean_object* v_a_548_, lean_object* v_a_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_){
_start:
{
uint8_t v_a_boxed_560_; lean_object* v_res_561_; 
v_a_boxed_560_ = lean_unbox(v_a_547_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_requestReorder(v_x_546_, v_a_boxed_560_, v_a_548_, v_a_549_, v_a_550_, v_a_551_, v_a_552_, v_a_553_, v_a_554_, v_a_555_, v_a_556_, v_a_557_, v_a_558_);
v_res_561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_561_, 0, _res.v0);
}
lean_dec(v_a_558_);
lean_dec_ref(v_a_557_);
lean_dec(v_a_556_);
lean_dec_ref(v_a_555_);
lean_dec(v_a_554_);
lean_dec_ref(v_a_553_);
lean_dec(v_a_552_);
lean_dec_ref(v_a_551_);
lean_dec(v_a_550_);
lean_dec(v_a_549_);
lean_dec(v_a_548_);
lean_dec(v_x_546_);
return v_res_561_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0(lean_object* v_cls_562_, lean_object* v_msg_563_, uint8_t v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___redArg(v_cls_562_, v_msg_563_, v___y_572_, v___y_573_, v___y_574_, v___y_575_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0___boxed(lean_object* v_cls_579_, lean_object* v_msg_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_, lean_object* v___y_586_, lean_object* v___y_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_){
_start:
{
uint8_t v___y_21894__boxed_594_; lean_object* v_res_595_; 
v___y_21894__boxed_594_ = lean_unbox(v___y_581_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_Grind_Arith_Cutsat_requestReorder_spec__0(v_cls_579_, v_msg_580_, v___y_21894__boxed_594_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_);
v_res_595_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_595_, 0, _res.v0);
}
lean_dec(v___y_592_);
lean_dec_ref(v___y_591_);
lean_dec(v___y_590_);
lean_dec_ref(v___y_589_);
lean_dec(v___y_588_);
lean_dec_ref(v___y_587_);
lean_dec(v___y_586_);
lean_dec_ref(v___y_585_);
lean_dec(v___y_584_);
lean_dec(v___y_583_);
lean_dec(v___y_582_);
return v_res_595_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2_spec__5___redArg(lean_object* v_keys_596_, lean_object* v_vals_597_, lean_object* v_k_598_, lean_object* v_miss_599_, size_t v_i_600_){
_start:
{
size_t v___x_601_; uint8_t v___x_602_; 
v___x_601_ = lean_array_size(v_keys_596_);
v___x_602_ = lean_usize_dec_lt(v_i_600_, v___x_601_);
if (v___x_602_ == 0)
{
lean_inc(v_miss_599_);
return v_miss_599_;
}
else
{
lean_object* v_key_603_; size_t v___x_604_; size_t v___x_605_; uint8_t v___x_606_; 
v_key_603_ = lean_array_uget_borrowed(v_keys_596_, v_i_600_);
v___x_604_ = lean_ptr_addr(v_k_598_);
v___x_605_ = lean_ptr_addr(v_key_603_);
v___x_606_ = lean_usize_dec_eq(v___x_604_, v___x_605_);
if (v___x_606_ == 0)
{
size_t v___x_607_; size_t v___x_608_; 
v___x_607_ = ((size_t)1ULL);
v___x_608_ = lean_usize_add(v_i_600_, v___x_607_);
v_i_600_ = v___x_608_;
goto _start;
}
else
{
lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_610_ = lean_array_uget_borrowed(v_vals_597_, v_i_600_);
lean_inc(v___x_610_);
v___x_611_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_611_, 0, v___x_610_);
return v___x_611_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_keys_612_, lean_object* v_vals_613_, lean_object* v_k_614_, lean_object* v_miss_615_, lean_object* v_i_616_){
_start:
{
size_t v_i_boxed_617_; lean_object* v_res_618_; 
v_i_boxed_617_ = lean_unbox_usize(v_i_616_);
lean_dec(v_i_616_);
v_res_618_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2_spec__5___redArg(v_keys_612_, v_vals_613_, v_k_614_, v_miss_615_, v_i_boxed_617_);
lean_dec(v_miss_615_);
lean_dec_ref(v_k_614_);
lean_dec_ref(v_vals_613_);
lean_dec_ref(v_keys_612_);
return v_res_618_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2___redArg(lean_object* v_x_619_, size_t v_x_620_, lean_object* v_x_621_){
_start:
{
if (lean_ptr_tag(v_x_619_) == 0)
{
lean_object* v_es_622_; lean_object* v___x_623_; size_t v___x_624_; size_t v___x_625_; lean_object* v_j_626_; lean_object* v___x_627_; 
v_es_622_ = lean_ctor_get(v_x_619_, 0);
v___x_623_ = lean_box(2);
v___x_624_ = ((size_t)31ULL);
v___x_625_ = lean_usize_land(v_x_620_, v___x_624_);
v_j_626_ = lean_usize_to_nat(v___x_625_);
v___x_627_ = lean_array_get_borrowed(v___x_623_, v_es_622_, v_j_626_);
lean_dec(v_j_626_);
switch(lean_obj_tag(v___x_627_))
{
case 0:
{
lean_object* v_key_628_; lean_object* v_val_629_; size_t v___x_630_; size_t v___x_631_; uint8_t v___x_632_; 
v_key_628_ = lean_ctor_get(v___x_627_, 0);
v_val_629_ = lean_ctor_get(v___x_627_, 1);
v___x_630_ = lean_ptr_addr(v_x_621_);
v___x_631_ = lean_ptr_addr(v_key_628_);
v___x_632_ = lean_usize_dec_eq(v___x_630_, v___x_631_);
if (v___x_632_ == 0)
{
lean_object* v___x_633_; 
v___x_633_ = lean_box(0);
return v___x_633_;
}
else
{
lean_object* v___x_634_; 
lean_inc(v_val_629_);
v___x_634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_634_, 0, v_val_629_);
return v___x_634_;
}
}
case 1:
{
lean_object* v_node_635_; size_t v___x_636_; size_t v___x_637_; 
v_node_635_ = lean_ctor_get(v___x_627_, 0);
v___x_636_ = ((size_t)5ULL);
v___x_637_ = lean_usize_shift_right(v_x_620_, v___x_636_);
v_x_619_ = v_node_635_;
v_x_620_ = v___x_637_;
goto _start;
}
case 2:
{
lean_object* v___x_639_; 
v___x_639_ = lean_box(0);
return v___x_639_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_640_; lean_object* v_vs_641_; lean_object* v___x_642_; size_t v_i_643_; lean_object* v___x_644_; 
v_ks_640_ = lean_ctor_get(v_x_619_, 0);
v_vs_641_ = lean_ctor_get(v_x_619_, 1);
v___x_642_ = lean_box(0);
v_i_643_ = ((size_t)0ULL);
v___x_644_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2_spec__5___redArg(v_ks_640_, v_vs_641_, v_x_621_, v___x_642_, v_i_643_);
return v___x_644_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2___redArg___boxed(lean_object* v_x_645_, lean_object* v_x_646_, lean_object* v_x_647_){
_start:
{
size_t v_x_3999__boxed_648_; lean_object* v_res_649_; 
v_x_3999__boxed_648_ = lean_unbox_usize(v_x_646_);
lean_dec(v_x_646_);
v_res_649_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2___redArg(v_x_645_, v_x_3999__boxed_648_, v_x_647_);
lean_dec_ref(v_x_647_);
lean_dec_ref(v_x_645_);
return v_res_649_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1___redArg(lean_object* v_x_650_, lean_object* v_x_651_){
_start:
{
size_t v___x_652_; size_t v___x_653_; size_t v___x_654_; uint64_t v___x_655_; size_t v___x_656_; lean_object* v___x_657_; 
v___x_652_ = lean_ptr_addr(v_x_651_);
v___x_653_ = ((size_t)3ULL);
v___x_654_ = lean_usize_shift_right(v___x_652_, v___x_653_);
v___x_655_ = lean_usize_to_uint64(v___x_654_);
v___x_656_ = lean_uint64_to_usize(v___x_655_);
v___x_657_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2___redArg(v_x_650_, v___x_656_, v_x_651_);
return v___x_657_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1___redArg___boxed(lean_object* v_x_658_, lean_object* v_x_659_){
_start:
{
lean_object* v_res_660_; 
v_res_660_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1___redArg(v_x_658_, v_x_659_);
lean_dec_ref(v_x_659_);
lean_dec_ref(v_x_658_);
return v_res_660_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_661_, lean_object* v_x_662_, lean_object* v_x_663_, lean_object* v_x_664_){
_start:
{
lean_object* v_ks_665_; lean_object* v_vs_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_692_; 
v_ks_665_ = lean_ctor_get(v_x_661_, 0);
v_vs_666_ = lean_ctor_get(v_x_661_, 1);
v_isSharedCheck_692_ = !lean_is_exclusive(v_x_661_);
if (v_isSharedCheck_692_ == 0)
{
v___x_668_ = v_x_661_;
v_isShared_669_ = v_isSharedCheck_692_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_vs_666_);
lean_inc(v_ks_665_);
lean_dec(v_x_661_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_692_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v___x_670_; uint8_t v___x_671_; 
v___x_670_ = lean_array_get_size(v_ks_665_);
v___x_671_ = lean_nat_dec_lt(v_x_662_, v___x_670_);
if (v___x_671_ == 0)
{
lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_675_; 
lean_dec(v_x_662_);
v___x_672_ = lean_array_push(v_ks_665_, v_x_663_);
v___x_673_ = lean_array_push(v_vs_666_, v_x_664_);
if (v_isShared_669_ == 0)
{
lean_ctor_set(v___x_668_, 1, v___x_673_);
lean_ctor_set(v___x_668_, 0, v___x_672_);
v___x_675_ = v___x_668_;
goto v_reusejp_674_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v___x_672_);
lean_ctor_set(v_reuseFailAlloc_676_, 1, v___x_673_);
v___x_675_ = v_reuseFailAlloc_676_;
goto v_reusejp_674_;
}
v_reusejp_674_:
{
return v___x_675_;
}
}
else
{
lean_object* v_k_x27_677_; size_t v___x_678_; size_t v___x_679_; uint8_t v___x_680_; 
v_k_x27_677_ = lean_array_fget_borrowed(v_ks_665_, v_x_662_);
v___x_678_ = lean_ptr_addr(v_x_663_);
v___x_679_ = lean_ptr_addr(v_k_x27_677_);
v___x_680_ = lean_usize_dec_eq(v___x_678_, v___x_679_);
if (v___x_680_ == 0)
{
lean_object* v___x_682_; 
if (v_isShared_669_ == 0)
{
v___x_682_ = v___x_668_;
goto v_reusejp_681_;
}
else
{
lean_object* v_reuseFailAlloc_686_; 
v_reuseFailAlloc_686_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_686_, 0, v_ks_665_);
lean_ctor_set(v_reuseFailAlloc_686_, 1, v_vs_666_);
v___x_682_ = v_reuseFailAlloc_686_;
goto v_reusejp_681_;
}
v_reusejp_681_:
{
lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_683_ = lean_unsigned_to_nat(1u);
v___x_684_ = lean_nat_add(v_x_662_, v___x_683_);
lean_dec(v_x_662_);
v_x_661_ = v___x_682_;
v_x_662_ = v___x_684_;
goto _start;
}
}
else
{
lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_690_; 
v___x_687_ = lean_array_fset(v_ks_665_, v_x_662_, v_x_663_);
v___x_688_ = lean_array_fset(v_vs_666_, v_x_662_, v_x_664_);
lean_dec(v_x_662_);
if (v_isShared_669_ == 0)
{
lean_ctor_set(v___x_668_, 1, v___x_688_);
lean_ctor_set(v___x_668_, 0, v___x_687_);
v___x_690_ = v___x_668_;
goto v_reusejp_689_;
}
else
{
lean_object* v_reuseFailAlloc_691_; 
v_reuseFailAlloc_691_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_691_, 0, v___x_687_);
lean_ctor_set(v_reuseFailAlloc_691_, 1, v___x_688_);
v___x_690_ = v_reuseFailAlloc_691_;
goto v_reusejp_689_;
}
v_reusejp_689_:
{
return v___x_690_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__1___redArg(lean_object* v_n_693_, lean_object* v_k_694_, lean_object* v_v_695_){
_start:
{
lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_696_ = lean_unsigned_to_nat(0u);
v___x_697_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__1_spec__3___redArg(v_n_693_, v___x_696_, v_k_694_, v_v_695_);
return v___x_697_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_698_; 
v___x_698_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_698_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___redArg(lean_object* v_x_699_, size_t v_x_700_, size_t v_x_701_, lean_object* v_x_702_, lean_object* v_x_703_){
_start:
{
if (lean_ptr_tag(v_x_699_) == 0)
{
lean_object* v_es_704_; size_t v___x_705_; size_t v___x_706_; lean_object* v_j_707_; lean_object* v___x_708_; uint8_t v___x_709_; 
v_es_704_ = lean_ctor_get(v_x_699_, 0);
v___x_705_ = ((size_t)31ULL);
v___x_706_ = lean_usize_land(v_x_700_, v___x_705_);
v_j_707_ = lean_usize_to_nat(v___x_706_);
v___x_708_ = lean_array_get_size(v_es_704_);
v___x_709_ = lean_nat_dec_lt(v_j_707_, v___x_708_);
if (v___x_709_ == 0)
{
lean_dec(v_j_707_);
lean_dec(v_x_703_);
lean_dec_ref(v_x_702_);
return v_x_699_;
}
else
{
lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_751_; 
lean_inc_ref(v_es_704_);
v_isSharedCheck_751_ = !lean_is_exclusive(v_x_699_);
if (v_isSharedCheck_751_ == 0)
{
lean_object* v_unused_752_; 
v_unused_752_ = lean_ctor_get(v_x_699_, 0);
lean_dec(v_unused_752_);
v___x_711_ = v_x_699_;
v_isShared_712_ = v_isSharedCheck_751_;
goto v_resetjp_710_;
}
else
{
lean_dec(v_x_699_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_751_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
lean_object* v_xs_713_; lean_object* v_v_714_; lean_object* v___x_715_; lean_object* v_xs_x27_716_; lean_object* v___y_718_; 
v_xs_713_ = lean_ensure_exclusive_array(v_es_704_);
v_v_714_ = lean_array_fget_borrowed(v_xs_713_, v_j_707_);
v___x_715_ = lean_box(0);
v_xs_x27_716_ = lean_array_fset_exclusive_no_dec(v_xs_713_, v_j_707_, v___x_715_);
switch(lean_obj_tag(v_v_714_))
{
case 0:
{
lean_object* v_key_723_; lean_object* v_val_724_; lean_object* v___x_726_; uint8_t v_isShared_727_; uint8_t v_isSharedCheck_736_; 
v_key_723_ = lean_ctor_get(v_v_714_, 0);
v_val_724_ = lean_ctor_get(v_v_714_, 1);
v_isSharedCheck_736_ = !lean_is_exclusive(v_v_714_);
if (v_isSharedCheck_736_ == 0)
{
v___x_726_ = v_v_714_;
v_isShared_727_ = v_isSharedCheck_736_;
goto v_resetjp_725_;
}
else
{
lean_inc(v_val_724_);
lean_inc(v_key_723_);
lean_dec(v_v_714_);
v___x_726_ = lean_box(0);
v_isShared_727_ = v_isSharedCheck_736_;
goto v_resetjp_725_;
}
v_resetjp_725_:
{
size_t v___x_728_; size_t v___x_729_; uint8_t v___x_730_; 
v___x_728_ = lean_ptr_addr(v_x_702_);
v___x_729_ = lean_ptr_addr(v_key_723_);
v___x_730_ = lean_usize_dec_eq(v___x_728_, v___x_729_);
if (v___x_730_ == 0)
{
lean_object* v___x_731_; lean_object* v___x_732_; 
lean_del_object(v___x_726_);
v___x_731_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_723_, v_val_724_, v_x_702_, v_x_703_);
v___x_732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_732_, 0, v___x_731_);
v___y_718_ = v___x_732_;
goto v___jp_717_;
}
else
{
lean_object* v___x_734_; 
lean_dec(v_val_724_);
lean_dec(v_key_723_);
if (v_isShared_727_ == 0)
{
lean_ctor_set(v___x_726_, 1, v_x_703_);
lean_ctor_set(v___x_726_, 0, v_x_702_);
v___x_734_ = v___x_726_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v_x_702_);
lean_ctor_set(v_reuseFailAlloc_735_, 1, v_x_703_);
v___x_734_ = v_reuseFailAlloc_735_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
v___y_718_ = v___x_734_;
goto v___jp_717_;
}
}
}
}
case 1:
{
lean_object* v_node_737_; lean_object* v___x_739_; uint8_t v_isShared_740_; uint8_t v_isSharedCheck_749_; 
v_node_737_ = lean_ctor_get(v_v_714_, 0);
v_isSharedCheck_749_ = !lean_is_exclusive(v_v_714_);
if (v_isSharedCheck_749_ == 0)
{
v___x_739_ = v_v_714_;
v_isShared_740_ = v_isSharedCheck_749_;
goto v_resetjp_738_;
}
else
{
lean_inc(v_node_737_);
lean_dec(v_v_714_);
v___x_739_ = lean_box(0);
v_isShared_740_ = v_isSharedCheck_749_;
goto v_resetjp_738_;
}
v_resetjp_738_:
{
size_t v___x_741_; size_t v___x_742_; size_t v___x_743_; size_t v___x_744_; lean_object* v___x_745_; lean_object* v___x_747_; 
v___x_741_ = ((size_t)5ULL);
v___x_742_ = lean_usize_shift_right(v_x_700_, v___x_741_);
v___x_743_ = ((size_t)1ULL);
v___x_744_ = lean_usize_add(v_x_701_, v___x_743_);
v___x_745_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___redArg(v_node_737_, v___x_742_, v___x_744_, v_x_702_, v_x_703_);
if (v_isShared_740_ == 0)
{
lean_ctor_set(v___x_739_, 0, v___x_745_);
v___x_747_ = v___x_739_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_748_; 
v_reuseFailAlloc_748_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_748_, 0, v___x_745_);
v___x_747_ = v_reuseFailAlloc_748_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
v___y_718_ = v___x_747_;
goto v___jp_717_;
}
}
}
case 2:
{
lean_object* v___x_750_; 
v___x_750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_750_, 0, v_x_702_);
lean_ctor_set(v___x_750_, 1, v_x_703_);
v___y_718_ = v___x_750_;
goto v___jp_717_;
}
default: LEAN_UNREACHABLE();
}
v___jp_717_:
{
lean_object* v___x_719_; lean_object* v___x_721_; 
v___x_719_ = lean_array_fset(v_xs_x27_716_, v_j_707_, v___y_718_);
lean_dec(v_j_707_);
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 0, v___x_719_);
v___x_721_ = v___x_711_;
goto v_reusejp_720_;
}
else
{
lean_object* v_reuseFailAlloc_722_; 
v_reuseFailAlloc_722_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_722_, 0, v___x_719_);
v___x_721_ = v_reuseFailAlloc_722_;
goto v_reusejp_720_;
}
v_reusejp_720_:
{
return v___x_721_;
}
}
}
}
}
else
{
lean_object* v_ks_753_; lean_object* v_vs_754_; lean_object* v___x_756_; uint8_t v_isShared_757_; uint8_t v_isSharedCheck_772_; 
v_ks_753_ = lean_ctor_get(v_x_699_, 0);
v_vs_754_ = lean_ctor_get(v_x_699_, 1);
v_isSharedCheck_772_ = !lean_is_exclusive(v_x_699_);
if (v_isSharedCheck_772_ == 0)
{
v___x_756_ = v_x_699_;
v_isShared_757_ = v_isSharedCheck_772_;
goto v_resetjp_755_;
}
else
{
lean_inc(v_vs_754_);
lean_inc(v_ks_753_);
lean_dec(v_x_699_);
v___x_756_ = lean_box(0);
v_isShared_757_ = v_isSharedCheck_772_;
goto v_resetjp_755_;
}
v_resetjp_755_:
{
lean_object* v___x_759_; 
if (v_isShared_757_ == 0)
{
v___x_759_ = v___x_756_;
goto v_reusejp_758_;
}
else
{
lean_object* v_reuseFailAlloc_771_; 
v_reuseFailAlloc_771_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_771_, 0, v_ks_753_);
lean_ctor_set(v_reuseFailAlloc_771_, 1, v_vs_754_);
v___x_759_ = v_reuseFailAlloc_771_;
goto v_reusejp_758_;
}
v_reusejp_758_:
{
lean_object* v_newNode_760_; size_t v___x_761_; uint8_t v___x_762_; 
v_newNode_760_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__1___redArg(v___x_759_, v_x_702_, v_x_703_);
v___x_761_ = ((size_t)7ULL);
v___x_762_ = lean_usize_dec_le(v___x_761_, v_x_701_);
if (v___x_762_ == 0)
{
lean_object* v___x_763_; lean_object* v___x_764_; uint8_t v___x_765_; 
v___x_763_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_760_);
v___x_764_ = lean_unsigned_to_nat(4u);
v___x_765_ = lean_nat_dec_lt(v___x_763_, v___x_764_);
lean_dec(v___x_763_);
if (v___x_765_ == 0)
{
lean_object* v_ks_766_; lean_object* v_vs_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; 
v_ks_766_ = lean_ctor_get(v_newNode_760_, 0);
lean_inc_ref(v_ks_766_);
v_vs_767_ = lean_ctor_get(v_newNode_760_, 1);
lean_inc_ref(v_vs_767_);
lean_dec_ref(v_newNode_760_);
v___x_768_ = lean_unsigned_to_nat(0u);
v___x_769_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___redArg___closed__0);
v___x_770_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__2___redArg(v_x_701_, v_ks_766_, v_vs_767_, v___x_768_, v___x_769_);
lean_dec_ref(v_vs_767_);
lean_dec_ref(v_ks_766_);
return v___x_770_;
}
else
{
return v_newNode_760_;
}
}
else
{
return v_newNode_760_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__2___redArg(size_t v_depth_773_, lean_object* v_keys_774_, lean_object* v_vals_775_, lean_object* v_i_776_, lean_object* v_entries_777_){
_start:
{
lean_object* v___x_778_; uint8_t v___x_779_; 
v___x_778_ = lean_array_get_size(v_keys_774_);
v___x_779_ = lean_nat_dec_lt(v_i_776_, v___x_778_);
if (v___x_779_ == 0)
{
lean_dec(v_i_776_);
return v_entries_777_;
}
else
{
lean_object* v_k_780_; lean_object* v_v_781_; size_t v___x_782_; size_t v___x_783_; size_t v___x_784_; uint64_t v___x_785_; size_t v_h_786_; size_t v___x_787_; lean_object* v___x_788_; size_t v___x_789_; size_t v___x_790_; size_t v___x_791_; size_t v_h_792_; lean_object* v___x_793_; lean_object* v___x_794_; 
v_k_780_ = lean_array_fget_borrowed(v_keys_774_, v_i_776_);
v_v_781_ = lean_array_fget_borrowed(v_vals_775_, v_i_776_);
v___x_782_ = lean_ptr_addr(v_k_780_);
v___x_783_ = ((size_t)3ULL);
v___x_784_ = lean_usize_shift_right(v___x_782_, v___x_783_);
v___x_785_ = lean_usize_to_uint64(v___x_784_);
v_h_786_ = lean_uint64_to_usize(v___x_785_);
v___x_787_ = ((size_t)5ULL);
v___x_788_ = lean_unsigned_to_nat(1u);
v___x_789_ = ((size_t)1ULL);
v___x_790_ = lean_usize_sub(v_depth_773_, v___x_789_);
v___x_791_ = lean_usize_mul(v___x_787_, v___x_790_);
v_h_792_ = lean_usize_shift_right(v_h_786_, v___x_791_);
v___x_793_ = lean_nat_add(v_i_776_, v___x_788_);
lean_dec(v_i_776_);
lean_inc(v_v_781_);
lean_inc(v_k_780_);
v___x_794_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___redArg(v_entries_777_, v_h_792_, v_depth_773_, v_k_780_, v_v_781_);
v_i_776_ = v___x_793_;
v_entries_777_ = v___x_794_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_796_, lean_object* v_keys_797_, lean_object* v_vals_798_, lean_object* v_i_799_, lean_object* v_entries_800_){
_start:
{
size_t v_depth_boxed_801_; lean_object* v_res_802_; 
v_depth_boxed_801_ = lean_unbox_usize(v_depth_796_);
lean_dec(v_depth_796_);
v_res_802_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__2___redArg(v_depth_boxed_801_, v_keys_797_, v_vals_798_, v_i_799_, v_entries_800_);
lean_dec_ref(v_vals_798_);
lean_dec_ref(v_keys_797_);
return v_res_802_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___redArg___boxed(lean_object* v_x_803_, lean_object* v_x_804_, lean_object* v_x_805_, lean_object* v_x_806_, lean_object* v_x_807_){
_start:
{
size_t v_x_4151__boxed_808_; size_t v_x_4152__boxed_809_; lean_object* v_res_810_; 
v_x_4151__boxed_808_ = lean_unbox_usize(v_x_804_);
lean_dec(v_x_804_);
v_x_4152__boxed_809_ = lean_unbox_usize(v_x_805_);
lean_dec(v_x_805_);
v_res_810_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___redArg(v_x_803_, v_x_4151__boxed_808_, v_x_4152__boxed_809_, v_x_806_, v_x_807_);
return v_res_810_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0___redArg(lean_object* v_x_811_, lean_object* v_x_812_, lean_object* v_x_813_){
_start:
{
size_t v___x_814_; size_t v___x_815_; size_t v___x_816_; uint64_t v___x_817_; size_t v___x_818_; size_t v___x_819_; lean_object* v___x_820_; 
v___x_814_ = lean_ptr_addr(v_x_812_);
v___x_815_ = ((size_t)3ULL);
v___x_816_ = lean_usize_shift_right(v___x_814_, v___x_815_);
v___x_817_ = lean_usize_to_uint64(v___x_816_);
v___x_818_ = lean_uint64_to_usize(v___x_817_);
v___x_819_ = ((size_t)1ULL);
v___x_820_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___redArg(v_x_811_, v___x_818_, v___x_819_, v_x_812_, v_x_813_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest___redArg___lam__0(lean_object* v_val_821_, lean_object* v_s_822_){
_start:
{
lean_object* v_vars_823_; lean_object* v_varMap_824_; lean_object* v_varsHistory_825_; lean_object* v_natToIntMap_826_; lean_object* v_natDef_827_; lean_object* v_dvds_828_; lean_object* v_lowers_829_; lean_object* v_uppers_830_; lean_object* v_diseqs_831_; lean_object* v_elimEqs_832_; lean_object* v_active_833_; lean_object* v_elimStack_834_; lean_object* v_occurs_835_; lean_object* v_assignment_836_; lean_object* v_nextCnstrId_837_; uint8_t v_caseSplits_838_; lean_object* v_steps_839_; lean_object* v_penalties_840_; lean_object* v_numReorderRequests_841_; lean_object* v_conflict_x3f_842_; lean_object* v_diseqSplits_843_; lean_object* v_divMod_844_; uint8_t v_usedCommRing_845_; lean_object* v_nonlinearOccs_846_; lean_object* v___x_848_; uint8_t v_isShared_849_; uint8_t v_isSharedCheck_862_; 
v_vars_823_ = lean_ctor_get(v_s_822_, 0);
v_varMap_824_ = lean_ctor_get(v_s_822_, 1);
v_varsHistory_825_ = lean_ctor_get(v_s_822_, 2);
v_natToIntMap_826_ = lean_ctor_get(v_s_822_, 3);
v_natDef_827_ = lean_ctor_get(v_s_822_, 4);
v_dvds_828_ = lean_ctor_get(v_s_822_, 5);
v_lowers_829_ = lean_ctor_get(v_s_822_, 6);
v_uppers_830_ = lean_ctor_get(v_s_822_, 7);
v_diseqs_831_ = lean_ctor_get(v_s_822_, 8);
v_elimEqs_832_ = lean_ctor_get(v_s_822_, 9);
v_active_833_ = lean_ctor_get(v_s_822_, 10);
v_elimStack_834_ = lean_ctor_get(v_s_822_, 11);
v_occurs_835_ = lean_ctor_get(v_s_822_, 12);
v_assignment_836_ = lean_ctor_get(v_s_822_, 13);
v_nextCnstrId_837_ = lean_ctor_get(v_s_822_, 14);
v_caseSplits_838_ = lean_ctor_get_uint8(v_s_822_, sizeof(void*)*22);
v_steps_839_ = lean_ctor_get(v_s_822_, 15);
v_penalties_840_ = lean_ctor_get(v_s_822_, 16);
v_numReorderRequests_841_ = lean_ctor_get(v_s_822_, 17);
v_conflict_x3f_842_ = lean_ctor_get(v_s_822_, 18);
v_diseqSplits_843_ = lean_ctor_get(v_s_822_, 19);
v_divMod_844_ = lean_ctor_get(v_s_822_, 20);
v_usedCommRing_845_ = lean_ctor_get_uint8(v_s_822_, sizeof(void*)*22 + 1);
v_nonlinearOccs_846_ = lean_ctor_get(v_s_822_, 21);
v_isSharedCheck_862_ = !lean_is_exclusive(v_s_822_);
if (v_isSharedCheck_862_ == 0)
{
v___x_848_ = v_s_822_;
v_isShared_849_ = v_isSharedCheck_862_;
goto v_resetjp_847_;
}
else
{
lean_inc(v_nonlinearOccs_846_);
lean_inc(v_divMod_844_);
lean_inc(v_diseqSplits_843_);
lean_inc(v_conflict_x3f_842_);
lean_inc(v_numReorderRequests_841_);
lean_inc(v_penalties_840_);
lean_inc(v_steps_839_);
lean_inc(v_nextCnstrId_837_);
lean_inc(v_assignment_836_);
lean_inc(v_occurs_835_);
lean_inc(v_elimStack_834_);
lean_inc(v_active_833_);
lean_inc(v_elimEqs_832_);
lean_inc(v_diseqs_831_);
lean_inc(v_uppers_830_);
lean_inc(v_lowers_829_);
lean_inc(v_dvds_828_);
lean_inc(v_natDef_827_);
lean_inc(v_natToIntMap_826_);
lean_inc(v_varsHistory_825_);
lean_inc(v_varMap_824_);
lean_inc(v_vars_823_);
lean_dec(v_s_822_);
v___x_848_ = lean_box(0);
v_isShared_849_ = v_isSharedCheck_862_;
goto v_resetjp_847_;
}
v_resetjp_847_:
{
lean_object* v___y_851_; lean_object* v___x_859_; 
v___x_859_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1___redArg(v_penalties_840_, v_val_821_);
if (!lean_is_scalar(v___x_859_))
{
lean_object* v_val_861_; 
v_val_861_ = lean_ctor_get(v___x_859_, 0);
lean_inc(v_val_861_);
lean_dec_ref_known(v___x_859_, 1);
v___y_851_ = v_val_861_;
goto v___jp_850_;
}
else
{
lean_object* v___x_860_; 
v___x_860_ = lean_unsigned_to_nat(0u);
v___y_851_ = v___x_860_;
goto v___jp_850_;
}
v___jp_850_:
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_857_; 
v___x_852_ = lean_unsigned_to_nat(1u);
v___x_853_ = lean_nat_add(v___y_851_, v___x_852_);
lean_dec(v___y_851_);
v___x_854_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0___redArg(v_penalties_840_, v_val_821_, v___x_853_);
v___x_855_ = lean_nat_add(v_numReorderRequests_841_, v___x_852_);
lean_dec(v_numReorderRequests_841_);
if (v_isShared_849_ == 0)
{
lean_ctor_set(v___x_848_, 17, v___x_855_);
lean_ctor_set(v___x_848_, 16, v___x_854_);
v___x_857_ = v___x_848_;
goto v_reusejp_856_;
}
else
{
lean_object* v_reuseFailAlloc_858_; 
v_reuseFailAlloc_858_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_858_, 0, v_vars_823_);
lean_ctor_set(v_reuseFailAlloc_858_, 1, v_varMap_824_);
lean_ctor_set(v_reuseFailAlloc_858_, 2, v_varsHistory_825_);
lean_ctor_set(v_reuseFailAlloc_858_, 3, v_natToIntMap_826_);
lean_ctor_set(v_reuseFailAlloc_858_, 4, v_natDef_827_);
lean_ctor_set(v_reuseFailAlloc_858_, 5, v_dvds_828_);
lean_ctor_set(v_reuseFailAlloc_858_, 6, v_lowers_829_);
lean_ctor_set(v_reuseFailAlloc_858_, 7, v_uppers_830_);
lean_ctor_set(v_reuseFailAlloc_858_, 8, v_diseqs_831_);
lean_ctor_set(v_reuseFailAlloc_858_, 9, v_elimEqs_832_);
lean_ctor_set(v_reuseFailAlloc_858_, 10, v_active_833_);
lean_ctor_set(v_reuseFailAlloc_858_, 11, v_elimStack_834_);
lean_ctor_set(v_reuseFailAlloc_858_, 12, v_occurs_835_);
lean_ctor_set(v_reuseFailAlloc_858_, 13, v_assignment_836_);
lean_ctor_set(v_reuseFailAlloc_858_, 14, v_nextCnstrId_837_);
lean_ctor_set(v_reuseFailAlloc_858_, 15, v_steps_839_);
lean_ctor_set(v_reuseFailAlloc_858_, 16, v___x_854_);
lean_ctor_set(v_reuseFailAlloc_858_, 17, v___x_855_);
lean_ctor_set(v_reuseFailAlloc_858_, 18, v_conflict_x3f_842_);
lean_ctor_set(v_reuseFailAlloc_858_, 19, v_diseqSplits_843_);
lean_ctor_set(v_reuseFailAlloc_858_, 20, v_divMod_844_);
lean_ctor_set(v_reuseFailAlloc_858_, 21, v_nonlinearOccs_846_);
lean_ctor_set_uint8(v_reuseFailAlloc_858_, sizeof(void*)*22, v_caseSplits_838_);
lean_ctor_set_uint8(v_reuseFailAlloc_858_, sizeof(void*)*22 + 1, v_usedCommRing_845_);
v___x_857_ = v_reuseFailAlloc_858_;
goto v_reusejp_856_;
}
v_reusejp_856_:
{
return v___x_857_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest___redArg(lean_object* v_a_863_, lean_object* v_a_864_){
_start:
{
lean_object* v___x_866_; lean_object* v_reorderRequest_x3f_867_; 
v___x_866_ = lean_st_ref_get(v_a_863_);
v_reorderRequest_x3f_867_ = lean_ctor_get(v___x_866_, 3);
lean_inc(v_reorderRequest_x3f_867_);
lean_dec(v___x_866_);
if (lean_obj_tag(v_reorderRequest_x3f_867_) == 1)
{
lean_object* v_val_868_; lean_object* v___f_869_; lean_object* v___x_870_; lean_object* v___y_871_; uint8_t v___y_872_; 
v_val_868_ = lean_ctor_get(v_reorderRequest_x3f_867_, 0);
lean_inc(v_val_868_);
lean_dec_ref_known(v_reorderRequest_x3f_867_, 1);
v___f_869_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest___redArg___lam__0), 2, 1);
lean_closure_set(v___f_869_, 0, v_val_868_);
v___x_870_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_870_, v___f_869_, v_a_864_);
v___y_871_ = _res.v0;
v___y_872_ = _res.v1;
}
if (v___y_872_ == 0)
{
uint8_t v___x_873_; uint8_t v_tag_874_; lean_object* v___x_875_; 
lean_dec(v___y_871_);
v___x_873_ = 1;
v_tag_874_ = 0;
v___x_875_ = lean_box(v___x_873_);
struct lean_results_1 _res = {v___x_875_, v_tag_874_};
return _res;
}
else
{
uint8_t v_tag_876_; 
v_tag_876_ = 1;
struct lean_results_1 _res = {v___y_871_, v_tag_876_};
return _res;
}
}
else
{
uint8_t v___x_877_; uint8_t v_tag_878_; lean_object* v___x_879_; 
lean_dec(v_reorderRequest_x3f_867_);
v___x_877_ = 0;
v_tag_878_ = 0;
v___x_879_ = lean_box(v___x_877_);
struct lean_results_1 _res = {v___x_879_, v_tag_878_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest___redArg___boxed(lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_){
_start:
{
lean_object* v_res_883_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest___redArg(v_a_880_, v_a_881_);
v_res_883_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_883_, 0, _res.v0);
}
lean_dec(v_a_881_);
lean_dec(v_a_880_);
return v_res_883_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest(uint8_t v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_, lean_object* v_a_895_){
_start:
{
return l_Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest___redArg(v_a_885_, v_a_886_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest___boxed(lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_){
_start:
{
uint8_t v_a_boxed_912_; lean_object* v_res_913_; 
v_a_boxed_912_ = lean_unbox(v_a_899_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest(v_a_boxed_912_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_, v_a_907_, v_a_908_, v_a_909_, v_a_910_);
v_res_913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_913_, 0, _res.v0);
}
lean_dec(v_a_910_);
lean_dec_ref(v_a_909_);
lean_dec(v_a_908_);
lean_dec_ref(v_a_907_);
lean_dec(v_a_906_);
lean_dec_ref(v_a_905_);
lean_dec(v_a_904_);
lean_dec_ref(v_a_903_);
lean_dec(v_a_902_);
lean_dec(v_a_901_);
lean_dec(v_a_900_);
return v_res_913_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0(lean_object* v_00_u03b2_914_, lean_object* v_x_915_, lean_object* v_x_916_, lean_object* v_x_917_){
_start:
{
lean_object* v___x_918_; 
v___x_918_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0___redArg(v_x_915_, v_x_916_, v_x_917_);
return v___x_918_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1(lean_object* v_00_u03b2_919_, lean_object* v_x_920_, lean_object* v_x_921_){
_start:
{
lean_object* v___x_922_; 
v___x_922_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1___redArg(v_x_920_, v_x_921_);
return v___x_922_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1___boxed(lean_object* v_00_u03b2_923_, lean_object* v_x_924_, lean_object* v_x_925_){
_start:
{
lean_object* v_res_926_; 
v_res_926_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1(v_00_u03b2_923_, v_x_924_, v_x_925_);
lean_dec_ref(v_x_925_);
lean_dec_ref(v_x_924_);
return v_res_926_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0(lean_object* v_00_u03b2_927_, lean_object* v_x_928_, size_t v_x_929_, size_t v_x_930_, lean_object* v_x_931_, lean_object* v_x_932_){
_start:
{
lean_object* v___x_933_; 
v___x_933_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___redArg(v_x_928_, v_x_929_, v_x_930_, v_x_931_, v_x_932_);
return v___x_933_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0___boxed(lean_object* v_00_u03b2_934_, lean_object* v_x_935_, lean_object* v_x_936_, lean_object* v_x_937_, lean_object* v_x_938_, lean_object* v_x_939_){
_start:
{
size_t v_x_4425__boxed_940_; size_t v_x_4426__boxed_941_; lean_object* v_res_942_; 
v_x_4425__boxed_940_ = lean_unbox_usize(v_x_936_);
lean_dec(v_x_936_);
v_x_4426__boxed_941_ = lean_unbox_usize(v_x_937_);
lean_dec(v_x_937_);
v_res_942_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0(v_00_u03b2_934_, v_x_935_, v_x_4425__boxed_940_, v_x_4426__boxed_941_, v_x_938_, v_x_939_);
return v_res_942_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2(lean_object* v_00_u03b2_943_, lean_object* v_x_944_, size_t v_x_945_, lean_object* v_x_946_){
_start:
{
lean_object* v___x_947_; 
v___x_947_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2___redArg(v_x_944_, v_x_945_, v_x_946_);
return v___x_947_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2___boxed(lean_object* v_00_u03b2_948_, lean_object* v_x_949_, lean_object* v_x_950_, lean_object* v_x_951_){
_start:
{
size_t v_x_4442__boxed_952_; lean_object* v_res_953_; 
v_x_4442__boxed_952_ = lean_unbox_usize(v_x_950_);
lean_dec(v_x_950_);
v_res_953_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2(v_00_u03b2_948_, v_x_949_, v_x_4442__boxed_952_, v_x_951_);
lean_dec_ref(v_x_951_);
lean_dec_ref(v_x_949_);
return v_res_953_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_954_, lean_object* v_n_955_, lean_object* v_k_956_, lean_object* v_v_957_){
_start:
{
lean_object* v___x_958_; 
v___x_958_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__1___redArg(v_n_955_, v_k_956_, v_v_957_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_959_, size_t v_depth_960_, lean_object* v_keys_961_, lean_object* v_vals_962_, lean_object* v_heq_963_, lean_object* v_i_964_, lean_object* v_entries_965_){
_start:
{
lean_object* v___x_966_; 
v___x_966_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__2___redArg(v_depth_960_, v_keys_961_, v_vals_962_, v_i_964_, v_entries_965_);
return v___x_966_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_967_, lean_object* v_depth_968_, lean_object* v_keys_969_, lean_object* v_vals_970_, lean_object* v_heq_971_, lean_object* v_i_972_, lean_object* v_entries_973_){
_start:
{
size_t v_depth_boxed_974_; lean_object* v_res_975_; 
v_depth_boxed_974_ = lean_unbox_usize(v_depth_968_);
lean_dec(v_depth_968_);
v_res_975_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__2(v_00_u03b2_967_, v_depth_boxed_974_, v_keys_969_, v_vals_970_, v_heq_971_, v_i_972_, v_entries_973_);
lean_dec_ref(v_vals_970_);
lean_dec_ref(v_keys_969_);
return v_res_975_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_976_, lean_object* v_keys_977_, lean_object* v_vals_978_, lean_object* v_heq_979_, lean_object* v_k_980_, lean_object* v_miss_981_, size_t v_i_982_){
_start:
{
lean_object* v___x_983_; 
v___x_983_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2_spec__5___redArg(v_keys_977_, v_vals_978_, v_k_980_, v_miss_981_, v_i_982_);
return v___x_983_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_984_, lean_object* v_keys_985_, lean_object* v_vals_986_, lean_object* v_heq_987_, lean_object* v_k_988_, lean_object* v_miss_989_, lean_object* v_i_990_){
_start:
{
size_t v_i_boxed_991_; lean_object* v_res_992_; 
v_i_boxed_991_ = lean_unbox_usize(v_i_990_);
lean_dec(v_i_990_);
v_res_992_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__1_spec__2_spec__5(v_00_u03b2_984_, v_keys_985_, v_vals_986_, v_heq_987_, v_k_988_, v_miss_989_, v_i_boxed_991_);
lean_dec(v_miss_989_);
lean_dec_ref(v_k_988_);
lean_dec_ref(v_vals_986_);
lean_dec_ref(v_keys_985_);
return v_res_992_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_993_, lean_object* v_x_994_, lean_object* v_x_995_, lean_object* v_x_996_, lean_object* v_x_997_){
_start:
{
lean_object* v___x_998_; 
v___x_998_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Cutsat_saveReorderRequest_spec__0_spec__0_spec__1_spec__3___redArg(v_x_994_, v_x_995_, v_x_996_, v_x_997_);
return v___x_998_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkCase___lam__0(lean_object* v_s_999_){
_start:
{
lean_object* v_vars_1000_; lean_object* v_varMap_1001_; lean_object* v_varsHistory_1002_; lean_object* v_natToIntMap_1003_; lean_object* v_natDef_1004_; lean_object* v_dvds_1005_; lean_object* v_lowers_1006_; lean_object* v_uppers_1007_; lean_object* v_diseqs_1008_; lean_object* v_elimEqs_1009_; lean_object* v_active_1010_; lean_object* v_elimStack_1011_; lean_object* v_occurs_1012_; lean_object* v_assignment_1013_; lean_object* v_nextCnstrId_1014_; lean_object* v_steps_1015_; lean_object* v_penalties_1016_; lean_object* v_numReorderRequests_1017_; lean_object* v_conflict_x3f_1018_; lean_object* v_diseqSplits_1019_; lean_object* v_divMod_1020_; uint8_t v_usedCommRing_1021_; lean_object* v_nonlinearOccs_1022_; lean_object* v___x_1024_; uint8_t v_isShared_1025_; uint8_t v_isSharedCheck_1030_; 
v_vars_1000_ = lean_ctor_get(v_s_999_, 0);
v_varMap_1001_ = lean_ctor_get(v_s_999_, 1);
v_varsHistory_1002_ = lean_ctor_get(v_s_999_, 2);
v_natToIntMap_1003_ = lean_ctor_get(v_s_999_, 3);
v_natDef_1004_ = lean_ctor_get(v_s_999_, 4);
v_dvds_1005_ = lean_ctor_get(v_s_999_, 5);
v_lowers_1006_ = lean_ctor_get(v_s_999_, 6);
v_uppers_1007_ = lean_ctor_get(v_s_999_, 7);
v_diseqs_1008_ = lean_ctor_get(v_s_999_, 8);
v_elimEqs_1009_ = lean_ctor_get(v_s_999_, 9);
v_active_1010_ = lean_ctor_get(v_s_999_, 10);
v_elimStack_1011_ = lean_ctor_get(v_s_999_, 11);
v_occurs_1012_ = lean_ctor_get(v_s_999_, 12);
v_assignment_1013_ = lean_ctor_get(v_s_999_, 13);
v_nextCnstrId_1014_ = lean_ctor_get(v_s_999_, 14);
v_steps_1015_ = lean_ctor_get(v_s_999_, 15);
v_penalties_1016_ = lean_ctor_get(v_s_999_, 16);
v_numReorderRequests_1017_ = lean_ctor_get(v_s_999_, 17);
v_conflict_x3f_1018_ = lean_ctor_get(v_s_999_, 18);
v_diseqSplits_1019_ = lean_ctor_get(v_s_999_, 19);
v_divMod_1020_ = lean_ctor_get(v_s_999_, 20);
v_usedCommRing_1021_ = lean_ctor_get_uint8(v_s_999_, sizeof(void*)*22 + 1);
v_nonlinearOccs_1022_ = lean_ctor_get(v_s_999_, 21);
v_isSharedCheck_1030_ = !lean_is_exclusive(v_s_999_);
if (v_isSharedCheck_1030_ == 0)
{
v___x_1024_ = v_s_999_;
v_isShared_1025_ = v_isSharedCheck_1030_;
goto v_resetjp_1023_;
}
else
{
lean_inc(v_nonlinearOccs_1022_);
lean_inc(v_divMod_1020_);
lean_inc(v_diseqSplits_1019_);
lean_inc(v_conflict_x3f_1018_);
lean_inc(v_numReorderRequests_1017_);
lean_inc(v_penalties_1016_);
lean_inc(v_steps_1015_);
lean_inc(v_nextCnstrId_1014_);
lean_inc(v_assignment_1013_);
lean_inc(v_occurs_1012_);
lean_inc(v_elimStack_1011_);
lean_inc(v_active_1010_);
lean_inc(v_elimEqs_1009_);
lean_inc(v_diseqs_1008_);
lean_inc(v_uppers_1007_);
lean_inc(v_lowers_1006_);
lean_inc(v_dvds_1005_);
lean_inc(v_natDef_1004_);
lean_inc(v_natToIntMap_1003_);
lean_inc(v_varsHistory_1002_);
lean_inc(v_varMap_1001_);
lean_inc(v_vars_1000_);
lean_dec(v_s_999_);
v___x_1024_ = lean_box(0);
v_isShared_1025_ = v_isSharedCheck_1030_;
goto v_resetjp_1023_;
}
v_resetjp_1023_:
{
uint8_t v___x_1026_; lean_object* v___x_1028_; 
v___x_1026_ = 1;
if (v_isShared_1025_ == 0)
{
v___x_1028_ = v___x_1024_;
goto v_reusejp_1027_;
}
else
{
lean_object* v_reuseFailAlloc_1029_; 
v_reuseFailAlloc_1029_ = lean_alloc_ctor(0, 22, 2);
lean_ctor_set(v_reuseFailAlloc_1029_, 0, v_vars_1000_);
lean_ctor_set(v_reuseFailAlloc_1029_, 1, v_varMap_1001_);
lean_ctor_set(v_reuseFailAlloc_1029_, 2, v_varsHistory_1002_);
lean_ctor_set(v_reuseFailAlloc_1029_, 3, v_natToIntMap_1003_);
lean_ctor_set(v_reuseFailAlloc_1029_, 4, v_natDef_1004_);
lean_ctor_set(v_reuseFailAlloc_1029_, 5, v_dvds_1005_);
lean_ctor_set(v_reuseFailAlloc_1029_, 6, v_lowers_1006_);
lean_ctor_set(v_reuseFailAlloc_1029_, 7, v_uppers_1007_);
lean_ctor_set(v_reuseFailAlloc_1029_, 8, v_diseqs_1008_);
lean_ctor_set(v_reuseFailAlloc_1029_, 9, v_elimEqs_1009_);
lean_ctor_set(v_reuseFailAlloc_1029_, 10, v_active_1010_);
lean_ctor_set(v_reuseFailAlloc_1029_, 11, v_elimStack_1011_);
lean_ctor_set(v_reuseFailAlloc_1029_, 12, v_occurs_1012_);
lean_ctor_set(v_reuseFailAlloc_1029_, 13, v_assignment_1013_);
lean_ctor_set(v_reuseFailAlloc_1029_, 14, v_nextCnstrId_1014_);
lean_ctor_set(v_reuseFailAlloc_1029_, 15, v_steps_1015_);
lean_ctor_set(v_reuseFailAlloc_1029_, 16, v_penalties_1016_);
lean_ctor_set(v_reuseFailAlloc_1029_, 17, v_numReorderRequests_1017_);
lean_ctor_set(v_reuseFailAlloc_1029_, 18, v_conflict_x3f_1018_);
lean_ctor_set(v_reuseFailAlloc_1029_, 19, v_diseqSplits_1019_);
lean_ctor_set(v_reuseFailAlloc_1029_, 20, v_divMod_1020_);
lean_ctor_set(v_reuseFailAlloc_1029_, 21, v_nonlinearOccs_1022_);
lean_ctor_set_uint8(v_reuseFailAlloc_1029_, sizeof(void*)*22 + 1, v_usedCommRing_1021_);
v___x_1028_ = v_reuseFailAlloc_1029_;
goto v_reusejp_1027_;
}
v_reusejp_1027_:
{
lean_ctor_set_uint8(v___x_1028_, sizeof(void*)*22, v___x_1026_);
return v___x_1028_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0_spec__0___redArg(lean_object* v___y_1031_){
_start:
{
lean_object* v___x_1033_; lean_object* v_ngen_1034_; lean_object* v_namePrefix_1035_; lean_object* v_idx_1036_; lean_object* v___x_1038_; uint8_t v_isShared_1039_; uint8_t v_isSharedCheck_1066_; 
v___x_1033_ = lean_st_ref_get(v___y_1031_);
v_ngen_1034_ = lean_ctor_get(v___x_1033_, 2);
lean_inc_ref(v_ngen_1034_);
lean_dec(v___x_1033_);
v_namePrefix_1035_ = lean_ctor_get(v_ngen_1034_, 0);
v_idx_1036_ = lean_ctor_get(v_ngen_1034_, 1);
v_isSharedCheck_1066_ = !lean_is_exclusive(v_ngen_1034_);
if (v_isSharedCheck_1066_ == 0)
{
v___x_1038_ = v_ngen_1034_;
v_isShared_1039_ = v_isSharedCheck_1066_;
goto v_resetjp_1037_;
}
else
{
lean_inc(v_idx_1036_);
lean_inc(v_namePrefix_1035_);
lean_dec(v_ngen_1034_);
v___x_1038_ = lean_box(0);
v_isShared_1039_ = v_isSharedCheck_1066_;
goto v_resetjp_1037_;
}
v_resetjp_1037_:
{
lean_object* v_r_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; lean_object* v___x_1044_; 
lean_inc(v_idx_1036_);
lean_inc(v_namePrefix_1035_);
v_r_1040_ = l_Lean_Name_num___override(v_namePrefix_1035_, v_idx_1036_);
v___x_1041_ = lean_unsigned_to_nat(1u);
v___x_1042_ = lean_nat_add(v_idx_1036_, v___x_1041_);
lean_dec(v_idx_1036_);
if (v_isShared_1039_ == 0)
{
lean_ctor_set(v___x_1038_, 1, v___x_1042_);
v___x_1044_ = v___x_1038_;
goto v_reusejp_1043_;
}
else
{
lean_object* v_reuseFailAlloc_1065_; 
v_reuseFailAlloc_1065_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1065_, 0, v_namePrefix_1035_);
lean_ctor_set(v_reuseFailAlloc_1065_, 1, v___x_1042_);
v___x_1044_ = v_reuseFailAlloc_1065_;
goto v_reusejp_1043_;
}
v_reusejp_1043_:
{
lean_object* v___x_1045_; lean_object* v_env_1046_; lean_object* v_nextMacroScope_1047_; lean_object* v_auxDeclNGen_1048_; lean_object* v_traceState_1049_; lean_object* v_cache_1050_; lean_object* v_recordedDeps_1051_; lean_object* v_messages_1052_; lean_object* v_infoState_1053_; lean_object* v_snapshotTasks_1054_; lean_object* v___x_1056_; uint8_t v_isShared_1057_; uint8_t v_isSharedCheck_1063_; 
v___x_1045_ = lean_st_ref_take(v___y_1031_);
v_env_1046_ = lean_ctor_get(v___x_1045_, 0);
v_nextMacroScope_1047_ = lean_ctor_get(v___x_1045_, 1);
v_auxDeclNGen_1048_ = lean_ctor_get(v___x_1045_, 3);
v_traceState_1049_ = lean_ctor_get(v___x_1045_, 4);
v_cache_1050_ = lean_ctor_get(v___x_1045_, 5);
v_recordedDeps_1051_ = lean_ctor_get(v___x_1045_, 6);
v_messages_1052_ = lean_ctor_get(v___x_1045_, 7);
v_infoState_1053_ = lean_ctor_get(v___x_1045_, 8);
v_snapshotTasks_1054_ = lean_ctor_get(v___x_1045_, 9);
v_isSharedCheck_1063_ = !lean_is_exclusive(v___x_1045_);
if (v_isSharedCheck_1063_ == 0)
{
lean_object* v_unused_1064_; 
v_unused_1064_ = lean_ctor_get(v___x_1045_, 2);
lean_dec(v_unused_1064_);
v___x_1056_ = v___x_1045_;
v_isShared_1057_ = v_isSharedCheck_1063_;
goto v_resetjp_1055_;
}
else
{
lean_inc(v_snapshotTasks_1054_);
lean_inc(v_infoState_1053_);
lean_inc(v_messages_1052_);
lean_inc(v_recordedDeps_1051_);
lean_inc(v_cache_1050_);
lean_inc(v_traceState_1049_);
lean_inc(v_auxDeclNGen_1048_);
lean_inc(v_nextMacroScope_1047_);
lean_inc(v_env_1046_);
lean_dec(v___x_1045_);
v___x_1056_ = lean_box(0);
v_isShared_1057_ = v_isSharedCheck_1063_;
goto v_resetjp_1055_;
}
v_resetjp_1055_:
{
lean_object* v___x_1059_; 
if (v_isShared_1057_ == 0)
{
lean_ctor_set(v___x_1056_, 2, v___x_1044_);
v___x_1059_ = v___x_1056_;
goto v_reusejp_1058_;
}
else
{
lean_object* v_reuseFailAlloc_1062_; 
v_reuseFailAlloc_1062_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1062_, 0, v_env_1046_);
lean_ctor_set(v_reuseFailAlloc_1062_, 1, v_nextMacroScope_1047_);
lean_ctor_set(v_reuseFailAlloc_1062_, 2, v___x_1044_);
lean_ctor_set(v_reuseFailAlloc_1062_, 3, v_auxDeclNGen_1048_);
lean_ctor_set(v_reuseFailAlloc_1062_, 4, v_traceState_1049_);
lean_ctor_set(v_reuseFailAlloc_1062_, 5, v_cache_1050_);
lean_ctor_set(v_reuseFailAlloc_1062_, 6, v_recordedDeps_1051_);
lean_ctor_set(v_reuseFailAlloc_1062_, 7, v_messages_1052_);
lean_ctor_set(v_reuseFailAlloc_1062_, 8, v_infoState_1053_);
lean_ctor_set(v_reuseFailAlloc_1062_, 9, v_snapshotTasks_1054_);
v___x_1059_ = v_reuseFailAlloc_1062_;
goto v_reusejp_1058_;
}
v_reusejp_1058_:
{
lean_object* v___x_1060_; uint8_t v_tag_1061_; 
v___x_1060_ = lean_st_ref_put(v___y_1031_, v___x_1059_);
v_tag_1061_ = 0;
struct lean_results_1 _res = {v_r_1040_, v_tag_1061_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0_spec__0___redArg___boxed(lean_object* v___y_1067_, lean_object* v___y_1068_){
_start:
{
lean_object* v_res_1069_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0_spec__0___redArg(v___y_1067_);
v_res_1069_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1069_, 0, _res.v0);
}
lean_dec(v___y_1067_);
return v_res_1069_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0(uint8_t v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_){
_start:
{
lean_object* v___y_1083_; uint8_t v___y_1084_; uint8_t v_tag_1085_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0_spec__0___redArg(v___y_1081_);
v___y_1083_ = _res.v0;
v___y_1084_ = _res.v1;
}
v_tag_1085_ = 0;
struct lean_results_1 _res = {v___y_1083_, v_tag_1085_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0___boxed(lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_, lean_object* v___y_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_){
_start:
{
uint8_t v___y_11028__boxed_1099_; lean_object* v_res_1100_; 
v___y_11028__boxed_1099_ = lean_unbox(v___y_1086_);
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0(v___y_11028__boxed_1099_, v___y_1087_, v___y_1088_, v___y_1089_, v___y_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_, v___y_1095_, v___y_1096_, v___y_1097_);
v_res_1100_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1100_, 0, _res.v0);
}
lean_dec(v___y_1097_);
lean_dec_ref(v___y_1096_);
lean_dec(v___y_1095_);
lean_dec_ref(v___y_1094_);
lean_dec(v___y_1093_);
lean_dec_ref(v___y_1092_);
lean_dec(v___y_1091_);
lean_dec_ref(v___y_1090_);
lean_dec(v___y_1089_);
lean_dec(v___y_1088_);
lean_dec(v___y_1087_);
return v_res_1100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_mkCase(lean_object* v_kind_1102_, uint8_t v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_, lean_object* v_a_1106_, lean_object* v_a_1107_, lean_object* v_a_1108_, lean_object* v_a_1109_, lean_object* v_a_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_){
_start:
{
lean_object* v___f_1116_; lean_object* v___y_1117_; uint8_t v___y_1118_; 
v___f_1116_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Cutsat_mkCase___closed__0));
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0(v_a_1103_, v_a_1104_, v_a_1105_, v_a_1106_, v_a_1107_, v_a_1108_, v_a_1109_, v_a_1110_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
v___y_1117_ = _res.v0;
v___y_1118_ = _res.v1;
}
if (v___y_1118_ == 0)
{
lean_object* v___y_1119_; uint8_t v___y_1120_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_get_x27___redArg(v_a_1105_, v_a_1113_);
v___y_1119_ = _res.v0;
v___y_1120_ = _res.v1;
}
if (v___y_1120_ == 0)
{
lean_object* v___x_1121_; lean_object* v_cases_1122_; uint8_t v_precise_1123_; lean_object* v_decVars_1124_; lean_object* v_steps_1125_; lean_object* v_reorderRequest_x3f_1126_; lean_object* v___x_1128_; uint8_t v_isShared_1129_; uint8_t v_isSharedCheck_1142_; 
v___x_1121_ = lean_st_ref_take(v_a_1104_);
v_cases_1122_ = lean_ctor_get(v___x_1121_, 0);
v_precise_1123_ = lean_ctor_get_uint8(v___x_1121_, sizeof(void*)*4);
v_decVars_1124_ = lean_ctor_get(v___x_1121_, 1);
v_steps_1125_ = lean_ctor_get(v___x_1121_, 2);
v_reorderRequest_x3f_1126_ = lean_ctor_get(v___x_1121_, 3);
v_isSharedCheck_1142_ = !lean_is_exclusive(v___x_1121_);
if (v_isSharedCheck_1142_ == 0)
{
v___x_1128_ = v___x_1121_;
v_isShared_1129_ = v_isSharedCheck_1142_;
goto v_resetjp_1127_;
}
else
{
lean_inc(v_reorderRequest_x3f_1126_);
lean_inc(v_steps_1125_);
lean_inc(v_decVars_1124_);
lean_inc(v_cases_1122_);
lean_dec(v___x_1121_);
v___x_1128_ = lean_box(0);
v_isShared_1129_ = v_isSharedCheck_1142_;
goto v_resetjp_1127_;
}
v_resetjp_1127_:
{
lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1134_; 
lean_inc_n(v___y_1117_, 2);
v___x_1130_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1130_, 0, v_kind_1102_);
lean_ctor_set(v___x_1130_, 1, v___y_1117_);
lean_ctor_set(v___x_1130_, 2, v___y_1119_);
v___x_1131_ = l_Lean_PersistentArray_push___redArg(v_cases_1122_, v___x_1130_);
v___x_1132_ = l_Lean_FVarIdSet_insert(v_decVars_1124_, v___y_1117_);
if (v_isShared_1129_ == 0)
{
lean_ctor_set(v___x_1128_, 1, v___x_1132_);
lean_ctor_set(v___x_1128_, 0, v___x_1131_);
v___x_1134_ = v___x_1128_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1141_; 
v_reuseFailAlloc_1141_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_1141_, 0, v___x_1131_);
lean_ctor_set(v_reuseFailAlloc_1141_, 1, v___x_1132_);
lean_ctor_set(v_reuseFailAlloc_1141_, 2, v_steps_1125_);
lean_ctor_set(v_reuseFailAlloc_1141_, 3, v_reorderRequest_x3f_1126_);
lean_ctor_set_uint8(v_reuseFailAlloc_1141_, sizeof(void*)*4, v_precise_1123_);
v___x_1134_ = v_reuseFailAlloc_1141_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___y_1137_; uint8_t v___y_1138_; 
v___x_1135_ = lean_st_ref_put(v_a_1104_, v___x_1134_);
v___x_1136_ = l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1136_, v___f_1116_, v_a_1105_);
v___y_1137_ = _res.v0;
v___y_1138_ = _res.v1;
}
if (v___y_1138_ == 0)
{
uint8_t v_tag_1139_; 
lean_dec(v___y_1137_);
v_tag_1139_ = 0;
struct lean_results_1 _res = {v___y_1117_, v_tag_1139_};
return _res;
}
else
{
uint8_t v_tag_1140_; 
lean_dec(v___y_1117_);
v_tag_1140_ = 1;
struct lean_results_1 _res = {v___y_1137_, v_tag_1140_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1143_; 
lean_dec(v___y_1117_);
lean_dec_ref(v_kind_1102_);
v_tag_1143_ = 1;
struct lean_results_1 _res = {v___y_1119_, v_tag_1143_};
return _res;
}
}
else
{
lean_dec_ref(v_kind_1102_);
struct lean_results_1 _res = {v___y_1117_, v___y_1118_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Cutsat_mkCase___boxed(lean_object* v_kind_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_){
_start:
{
uint8_t v_a_boxed_1158_; lean_object* v_res_1159_; 
v_a_boxed_1158_ = lean_unbox(v_a_1145_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_mkCase(v_kind_1144_, v_a_boxed_1158_, v_a_1146_, v_a_1147_, v_a_1148_, v_a_1149_, v_a_1150_, v_a_1151_, v_a_1152_, v_a_1153_, v_a_1154_, v_a_1155_, v_a_1156_);
v_res_1159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1159_, 0, _res.v0);
}
lean_dec(v_a_1156_);
lean_dec_ref(v_a_1155_);
lean_dec(v_a_1154_);
lean_dec_ref(v_a_1153_);
lean_dec(v_a_1152_);
lean_dec_ref(v_a_1151_);
lean_dec(v_a_1150_);
lean_dec_ref(v_a_1149_);
lean_dec(v_a_1148_);
lean_dec(v_a_1147_);
lean_dec(v_a_1146_);
return v_res_1159_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0_spec__0(uint8_t v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_, lean_object* v___y_1166_, lean_object* v___y_1167_, lean_object* v___y_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0_spec__0___redArg(v___y_1171_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0_spec__0___boxed(lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_){
_start:
{
uint8_t v___y_11136__boxed_1188_; lean_object* v_res_1189_; 
v___y_11136__boxed_1188_ = lean_unbox(v___y_1175_);
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00Lean_Meta_Grind_Arith_Cutsat_mkCase_spec__0_spec__0(v___y_11136__boxed_1188_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_);
v_res_1189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1189_, 0, _res.v0);
}
lean_dec(v___y_1186_);
lean_dec_ref(v___y_1185_);
lean_dec(v___y_1184_);
lean_dec_ref(v___y_1183_);
lean_dec(v___y_1182_);
lean_dec_ref(v___y_1181_);
lean_dec(v___y_1180_);
lean_dec_ref(v___y_1179_);
lean_dec(v___y_1178_);
lean_dec(v___y_1177_);
lean_dec(v___y_1176_);
return v_res_1189_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_SearchM(uint8_t builtin) {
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
l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default = _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind_default);
l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind = _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCaseKind);
l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase_default = _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase_default();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase_default);
l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase = _init_l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_Cutsat_instInhabitedCase);
l_Lean_Meta_Grind_Arith_Cutsat_Search_instInhabitedKind_default = _init_l_Lean_Meta_Grind_Arith_Cutsat_Search_instInhabitedKind_default();
l_Lean_Meta_Grind_Arith_Cutsat_Search_instInhabitedKind = _init_l_Lean_Meta_Grind_Arith_Cutsat_Search_instInhabitedKind();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_SearchM(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_SearchM(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_SearchM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_SearchM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_SearchM(builtin);
}
#ifdef __cplusplus
}
#endif
