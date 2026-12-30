// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Linear.Util
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Linear.LinearM import Lean.Meta.Tactic.Grind.Arith.Util import Init.Data.Int.Gcd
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
lean_object* l_Rat_ofInt(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_instInhabitedRat;
lean_object* l_Lean_PersistentArray_get_x21___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Rat_mul(lean_object*, lean_object*);
lean_object* l_Rat_add(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_outOfBounds___redArg(lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Linear_linearExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t l_Rat_instDecidableLe(lean_object*, lean_object*);
uint8_t l_Lean_Bool_toLBool(uint8_t);
uint8_t l_Rat_blt(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* l_Int_gcd(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_shrink(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isInconsistent___redArg(lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_instDecidableEqRat_decEq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_throwNotRing___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getZero(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getZero___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOne___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_isCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isCommRing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_isOrderedCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedCommRing___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_isLinearOrder(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isLinearOrder___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "expression in two different structure in linarith module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_setTermStructId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 82, .m_capacity = 82, .m_length = 81, .m_data = "`grind linarith` internal error, structure does not implement `NoNatZeroDivisors`"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "`grind linarith` internal error, structure does not support LE"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLEInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLEInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 63, .m_capacity = 63, .m_length = 62, .m_data = "`grind linarith` internal error, structure does not support LT"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLTInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLTInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 78, .m_capacity = 78, .m_length = 77, .m_data = "`grind linarith` internal error, structure does not have a lawful LT instance"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 61, .m_capacity = 61, .m_length = 60, .m_data = "`grind linarith` internal error, structure is not a preorder"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "`grind linarith` internal error, structure is not an ordered module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "`grind linarith` internal error, structure is not an ordered int module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 65, .m_capacity = 65, .m_length = 64, .m_data = "`grind linarith` internal error, structure is not a linear order"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "`grind linarith` internal error, structure is not a ring"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getRingInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getRingInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "`grind linarith` internal error, structure is not a commutative ring"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getCommRingInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "`grind linarith` internal error, structure is not an ordered ring"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go_spec__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_Linarith_Poly_eval_x3f_spec__0(lean_object*);
static lean_once_cell_t l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_Linarith_Poly_eval_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_eval_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Nat_cast___at___00Lean_Grind_Linarith_Poly_eval_x3f_spec__0_spec__0(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_inconsistent(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_inconsistent___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_eliminated(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_eliminated___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getOccursOf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOccursOf___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_addOcc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Grind_Linarith_Poly_updateOccs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "`grind linarith` internal error, unexpected constant polynomial"};
static const lean_object* l_Lean_Grind_Linarith_Poly_updateOccs___closed__0 = (const lean_object*)&l_Lean_Grind_Linarith_Poly_updateOccs___closed__0_value;
static lean_once_cell_t l_Lean_Grind_Linarith_Poly_updateOccs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Grind_Linarith_Poly_updateOccs___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_Linarith_Poly_updateOccs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_updateOccs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_Linarith_Poly_findVarToSubst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_findVarToSubst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffsAux(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffsAux___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffs(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_div(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_div___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_pickVarToElim_x3f(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getZero(lean_object* v_a_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_){
_start:
{
lean_object* v___y_13_; uint8_t v___y_14_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1_, v_a_2_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_);
v___y_13_ = _res.v0;
v___y_14_ = _res.v1;
}
if (v___y_14_ == 0)
{
lean_object* v_zero_15_; uint8_t v_tag_16_; 
v_zero_15_ = lean_ctor_get(v___y_13_, 17);
lean_inc_ref(v_zero_15_);
lean_dec(v___y_13_);
v_tag_16_ = 0;
struct lean_results_1 _res = {v_zero_15_, v_tag_16_};
return _res;
}
else
{
uint8_t v_tag_17_; 
v_tag_17_ = 1;
struct lean_results_1 _res = {v___y_13_, v_tag_17_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getZero___boxed(lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_){
_start:
{
lean_object* v_res_30_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getZero(v_a_18_, v_a_19_, v_a_20_, v_a_21_, v_a_22_, v_a_23_, v_a_24_, v_a_25_, v_a_26_, v_a_27_, v_a_28_);
v_res_30_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_30_, 0, _res.v0);
}
lean_dec(v_a_28_);
lean_dec_ref(v_a_27_);
lean_dec(v_a_26_);
lean_dec_ref(v_a_25_);
lean_dec(v_a_24_);
lean_dec_ref(v_a_23_);
lean_dec(v_a_22_);
lean_dec_ref(v_a_21_);
lean_dec(v_a_20_);
lean_dec(v_a_19_);
lean_dec(v_a_18_);
return v_res_30_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getOne(lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
lean_object* v___y_43_; uint8_t v___y_44_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_31_, v_a_32_, v_a_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_);
v___y_43_ = _res.v0;
v___y_44_ = _res.v1;
}
if (v___y_44_ == 0)
{
lean_object* v_one_x3f_45_; 
v_one_x3f_45_ = lean_ctor_get(v___y_43_, 19);
lean_inc(v_one_x3f_45_);
lean_dec(v___y_43_);
if (lean_obj_tag(v_one_x3f_45_) == 1)
{
lean_object* v_val_46_; uint8_t v_tag_47_; 
v_val_46_ = lean_ctor_get(v_one_x3f_45_, 0);
lean_inc(v_val_46_);
lean_dec_ref_known(v_one_x3f_45_, 1);
v_tag_47_ = 0;
struct lean_results_1 _res = {v_val_46_, v_tag_47_};
return _res;
}
else
{
lean_dec(v_one_x3f_45_);
return l_Lean_Meta_Grind_Arith_Linear_throwNotRing___redArg(v_a_38_, v_a_39_, v_a_40_, v_a_41_);
}
}
else
{
uint8_t v_tag_50_; 
v_tag_50_ = 1;
struct lean_results_1 _res = {v___y_43_, v_tag_50_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOne___boxed(lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_){
_start:
{
lean_object* v_res_63_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getOne(v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_);
v_res_63_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_63_, 0, _res.v0);
}
lean_dec(v_a_61_);
lean_dec_ref(v_a_60_);
lean_dec(v_a_59_);
lean_dec_ref(v_a_58_);
lean_dec(v_a_57_);
lean_dec_ref(v_a_56_);
lean_dec(v_a_55_);
lean_dec_ref(v_a_54_);
lean_dec(v_a_53_);
lean_dec(v_a_52_);
lean_dec(v_a_51_);
return v_res_63_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_isCommRing(lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_){
_start:
{
lean_object* v___y_76_; uint8_t v___y_77_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_64_, v_a_65_, v_a_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_, v_a_71_, v_a_72_, v_a_73_, v_a_74_);
v___y_76_ = _res.v0;
v___y_77_ = _res.v1;
}
if (v___y_77_ == 0)
{
lean_object* v_ringId_x3f_78_; 
v_ringId_x3f_78_ = lean_ctor_get(v___y_76_, 1);
lean_inc(v_ringId_x3f_78_);
lean_dec(v___y_76_);
if (!lean_is_scalar(v_ringId_x3f_78_))
{
uint8_t v___x_82_; uint8_t v_tag_83_; lean_object* v___x_84_; 
lean_dec_ref_known(v_ringId_x3f_78_, 1);
v___x_82_ = 1;
v_tag_83_ = 0;
v___x_84_ = lean_box(v___x_82_);
struct lean_results_1 _res = {v___x_84_, v_tag_83_};
return _res;
}
else
{
uint8_t v___x_79_; uint8_t v_tag_80_; lean_object* v___x_81_; 
v___x_79_ = 0;
v_tag_80_ = 0;
v___x_81_ = lean_box(v___x_79_);
struct lean_results_1 _res = {v___x_81_, v_tag_80_};
return _res;
}
}
else
{
uint8_t v_tag_85_; 
v_tag_85_ = 1;
struct lean_results_1 _res = {v___y_76_, v_tag_85_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isCommRing___boxed(lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_){
_start:
{
lean_object* v_res_98_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_isCommRing(v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_, v_a_95_, v_a_96_);
v_res_98_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_98_, 0, _res.v0);
}
lean_dec(v_a_96_);
lean_dec_ref(v_a_95_);
lean_dec(v_a_94_);
lean_dec_ref(v_a_93_);
lean_dec(v_a_92_);
lean_dec_ref(v_a_91_);
lean_dec(v_a_90_);
lean_dec_ref(v_a_89_);
lean_dec(v_a_88_);
lean_dec(v_a_87_);
lean_dec(v_a_86_);
return v_res_98_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_isOrderedCommRing(lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
lean_object* v___y_111_; uint8_t v___y_112_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_isCommRing(v_a_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, v_a_109_);
v___y_111_ = _res.v0;
v___y_112_ = _res.v1;
}
if (v___y_112_ == 0)
{
lean_object* v___y_113_; uint8_t v___y_114_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, v_a_109_);
v___y_113_ = _res.v0;
v___y_114_ = _res.v1;
}
if (v___y_114_ == 0)
{
uint8_t v___x_115_; 
v___x_115_ = lean_unbox(v___y_111_);
if (v___x_115_ == 0)
{
uint8_t v_tag_116_; 
lean_dec(v___y_113_);
v_tag_116_ = 0;
struct lean_results_1 _res = {v___y_111_, v_tag_116_};
return _res;
}
else
{
lean_object* v_orderedRingInst_x3f_117_; 
v_orderedRingInst_x3f_117_ = lean_ctor_get(v___y_113_, 14);
lean_inc(v_orderedRingInst_x3f_117_);
lean_dec(v___y_113_);
if (!lean_is_scalar(v_orderedRingInst_x3f_117_))
{
uint8_t v_tag_121_; 
lean_dec_ref_known(v_orderedRingInst_x3f_117_, 1);
v_tag_121_ = 0;
struct lean_results_1 _res = {v___y_111_, v_tag_121_};
return _res;
}
else
{
uint8_t v___x_118_; uint8_t v_tag_119_; lean_object* v___x_120_; 
lean_dec(v___y_111_);
v___x_118_ = 0;
v_tag_119_ = 0;
v___x_120_ = lean_box(v___x_118_);
struct lean_results_1 _res = {v___x_120_, v_tag_119_};
return _res;
}
}
}
else
{
uint8_t v_tag_122_; 
lean_dec(v___y_111_);
v_tag_122_ = 1;
struct lean_results_1 _res = {v___y_113_, v_tag_122_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_111_, v___y_112_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedCommRing___boxed(lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_){
_start:
{
lean_object* v_res_135_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_isOrderedCommRing(v_a_123_, v_a_124_, v_a_125_, v_a_126_, v_a_127_, v_a_128_, v_a_129_, v_a_130_, v_a_131_, v_a_132_, v_a_133_);
v_res_135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_135_, 0, _res.v0);
}
lean_dec(v_a_133_);
lean_dec_ref(v_a_132_);
lean_dec(v_a_131_);
lean_dec_ref(v_a_130_);
lean_dec(v_a_129_);
lean_dec_ref(v_a_128_);
lean_dec(v_a_127_);
lean_dec_ref(v_a_126_);
lean_dec(v_a_125_);
lean_dec(v_a_124_);
lean_dec(v_a_123_);
return v_res_135_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_isLinearOrder(lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_){
_start:
{
lean_object* v___y_148_; uint8_t v___y_149_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_136_, v_a_137_, v_a_138_, v_a_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_, v_a_146_);
v___y_148_ = _res.v0;
v___y_149_ = _res.v1;
}
if (v___y_149_ == 0)
{
lean_object* v_isLinearInst_x3f_150_; 
v_isLinearInst_x3f_150_ = lean_ctor_get(v___y_148_, 10);
lean_inc(v_isLinearInst_x3f_150_);
lean_dec(v___y_148_);
if (!lean_is_scalar(v_isLinearInst_x3f_150_))
{
uint8_t v___x_154_; uint8_t v_tag_155_; lean_object* v___x_156_; 
lean_dec_ref_known(v_isLinearInst_x3f_150_, 1);
v___x_154_ = 1;
v_tag_155_ = 0;
v___x_156_ = lean_box(v___x_154_);
struct lean_results_1 _res = {v___x_156_, v_tag_155_};
return _res;
}
else
{
uint8_t v___x_151_; uint8_t v_tag_152_; lean_object* v___x_153_; 
v___x_151_ = 0;
v_tag_152_ = 0;
v___x_153_ = lean_box(v___x_151_);
struct lean_results_1 _res = {v___x_153_, v_tag_152_};
return _res;
}
}
else
{
uint8_t v_tag_157_; 
v_tag_157_ = 1;
struct lean_results_1 _res = {v___y_148_, v_tag_157_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isLinearOrder___boxed(lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_){
_start:
{
lean_object* v_res_170_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_isLinearOrder(v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_, v_a_167_, v_a_168_);
v_res_170_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_170_, 0, _res.v0);
}
lean_dec(v_a_168_);
lean_dec_ref(v_a_167_);
lean_dec(v_a_166_);
lean_dec_ref(v_a_165_);
lean_dec(v_a_164_);
lean_dec_ref(v_a_163_);
lean_dec(v_a_162_);
lean_dec_ref(v_a_161_);
lean_dec(v_a_160_);
lean_dec(v_a_159_);
lean_dec(v_a_158_);
return v_res_170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT(lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_){
_start:
{
lean_object* v___y_183_; uint8_t v___y_184_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_171_, v_a_172_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_, v_a_180_, v_a_181_);
v___y_183_ = _res.v0;
v___y_184_ = _res.v1;
}
if (v___y_184_ == 0)
{
lean_object* v_lawfulOrderLTInst_x3f_185_; 
v_lawfulOrderLTInst_x3f_185_ = lean_ctor_get(v___y_183_, 7);
lean_inc(v_lawfulOrderLTInst_x3f_185_);
lean_dec(v___y_183_);
if (!lean_is_scalar(v_lawfulOrderLTInst_x3f_185_))
{
uint8_t v___x_189_; uint8_t v_tag_190_; lean_object* v___x_191_; 
lean_dec_ref_known(v_lawfulOrderLTInst_x3f_185_, 1);
v___x_189_ = 1;
v_tag_190_ = 0;
v___x_191_ = lean_box(v___x_189_);
struct lean_results_1 _res = {v___x_191_, v_tag_190_};
return _res;
}
else
{
uint8_t v___x_186_; uint8_t v_tag_187_; lean_object* v___x_188_; 
v___x_186_ = 0;
v_tag_187_ = 0;
v___x_188_ = lean_box(v___x_186_);
struct lean_results_1 _res = {v___x_188_, v_tag_187_};
return _res;
}
}
else
{
uint8_t v_tag_192_; 
v_tag_192_ = 1;
struct lean_results_1 _res = {v___y_183_, v_tag_192_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT___boxed(lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_){
_start:
{
lean_object* v_res_205_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_hasLawfulLT(v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_, v_a_202_, v_a_203_);
v_res_205_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_205_, 0, _res.v0);
}
lean_dec(v_a_203_);
lean_dec_ref(v_a_202_);
lean_dec(v_a_201_);
lean_dec_ref(v_a_200_);
lean_dec(v_a_199_);
lean_dec_ref(v_a_198_);
lean_dec(v_a_197_);
lean_dec_ref(v_a_196_);
lean_dec(v_a_195_);
lean_dec(v_a_194_);
lean_dec(v_a_193_);
return v_res_205_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors(lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_){
_start:
{
lean_object* v___y_218_; uint8_t v___y_219_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_, v_a_215_, v_a_216_);
v___y_218_ = _res.v0;
v___y_219_ = _res.v1;
}
if (v___y_219_ == 0)
{
lean_object* v_noNatDivInst_x3f_220_; 
v_noNatDivInst_x3f_220_ = lean_ctor_get(v___y_218_, 11);
lean_inc(v_noNatDivInst_x3f_220_);
lean_dec(v___y_218_);
if (!lean_is_scalar(v_noNatDivInst_x3f_220_))
{
uint8_t v___x_224_; uint8_t v_tag_225_; lean_object* v___x_226_; 
lean_dec_ref_known(v_noNatDivInst_x3f_220_, 1);
v___x_224_ = 1;
v_tag_225_ = 0;
v___x_226_ = lean_box(v___x_224_);
struct lean_results_1 _res = {v___x_226_, v_tag_225_};
return _res;
}
else
{
uint8_t v___x_221_; uint8_t v_tag_222_; lean_object* v___x_223_; 
v___x_221_ = 0;
v_tag_222_ = 0;
v___x_223_ = lean_box(v___x_221_);
struct lean_results_1 _res = {v___x_223_, v_tag_222_};
return _res;
}
}
else
{
uint8_t v_tag_227_; 
v_tag_227_ = 1;
struct lean_results_1 _res = {v___y_218_, v_tag_227_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors___boxed(lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_){
_start:
{
lean_object* v_res_240_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_hasNoNatZeroDivisors(v_a_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_, v_a_237_, v_a_238_);
v_res_240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_240_, 0, _res.v0);
}
lean_dec(v_a_238_);
lean_dec_ref(v_a_237_);
lean_dec(v_a_236_);
lean_dec_ref(v_a_235_);
lean_dec(v_a_234_);
lean_dec_ref(v_a_233_);
lean_dec(v_a_232_);
lean_dec_ref(v_a_231_);
lean_dec(v_a_230_);
lean_dec(v_a_229_);
lean_dec(v_a_228_);
return v_res_240_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_241_, lean_object* v_vals_242_, lean_object* v_k_243_, lean_object* v_miss_244_, size_t v_i_245_){
_start:
{
size_t v___x_246_; uint8_t v___x_247_; 
v___x_246_ = lean_array_size(v_keys_241_);
v___x_247_ = lean_usize_dec_lt(v_i_245_, v___x_246_);
if (v___x_247_ == 0)
{
lean_inc(v_miss_244_);
return v_miss_244_;
}
else
{
lean_object* v_key_248_; size_t v___x_249_; size_t v___x_250_; uint8_t v___x_251_; 
v_key_248_ = lean_array_uget_borrowed(v_keys_241_, v_i_245_);
v___x_249_ = lean_ptr_addr(v_k_243_);
v___x_250_ = lean_ptr_addr(v_key_248_);
v___x_251_ = lean_usize_dec_eq(v___x_249_, v___x_250_);
if (v___x_251_ == 0)
{
size_t v___x_252_; size_t v___x_253_; 
v___x_252_ = ((size_t)1ULL);
v___x_253_ = lean_usize_add(v_i_245_, v___x_252_);
v_i_245_ = v___x_253_;
goto _start;
}
else
{
lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_255_ = lean_array_uget_borrowed(v_vals_242_, v_i_245_);
lean_inc(v___x_255_);
v___x_256_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_256_, 0, v___x_255_);
return v___x_256_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_257_, lean_object* v_vals_258_, lean_object* v_k_259_, lean_object* v_miss_260_, lean_object* v_i_261_){
_start:
{
size_t v_i_boxed_262_; lean_object* v_res_263_; 
v_i_boxed_262_ = lean_unbox_usize(v_i_261_);
lean_dec(v_i_261_);
v_res_263_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_257_, v_vals_258_, v_k_259_, v_miss_260_, v_i_boxed_262_);
lean_dec(v_miss_260_);
lean_dec_ref(v_k_259_);
lean_dec_ref(v_vals_258_);
lean_dec_ref(v_keys_257_);
return v_res_263_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg(lean_object* v_x_264_, size_t v_x_265_, lean_object* v_x_266_){
_start:
{
if (lean_ptr_tag(v_x_264_) == 0)
{
lean_object* v_es_267_; lean_object* v___x_268_; size_t v___x_269_; size_t v___x_270_; lean_object* v_j_271_; lean_object* v___x_272_; 
v_es_267_ = lean_ctor_get(v_x_264_, 0);
v___x_268_ = lean_box(2);
v___x_269_ = ((size_t)31ULL);
v___x_270_ = lean_usize_land(v_x_265_, v___x_269_);
v_j_271_ = lean_usize_to_nat(v___x_270_);
v___x_272_ = lean_array_get_borrowed(v___x_268_, v_es_267_, v_j_271_);
lean_dec(v_j_271_);
switch(lean_obj_tag(v___x_272_))
{
case 0:
{
lean_object* v_key_273_; lean_object* v_val_274_; size_t v___x_275_; size_t v___x_276_; uint8_t v___x_277_; 
v_key_273_ = lean_ctor_get(v___x_272_, 0);
v_val_274_ = lean_ctor_get(v___x_272_, 1);
v___x_275_ = lean_ptr_addr(v_x_266_);
v___x_276_ = lean_ptr_addr(v_key_273_);
v___x_277_ = lean_usize_dec_eq(v___x_275_, v___x_276_);
if (v___x_277_ == 0)
{
lean_object* v___x_278_; 
v___x_278_ = lean_box(0);
return v___x_278_;
}
else
{
lean_object* v___x_279_; 
lean_inc(v_val_274_);
v___x_279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_279_, 0, v_val_274_);
return v___x_279_;
}
}
case 1:
{
lean_object* v_node_280_; size_t v___x_281_; size_t v___x_282_; 
v_node_280_ = lean_ctor_get(v___x_272_, 0);
v___x_281_ = ((size_t)5ULL);
v___x_282_ = lean_usize_shift_right(v_x_265_, v___x_281_);
v_x_264_ = v_node_280_;
v_x_265_ = v___x_282_;
goto _start;
}
case 2:
{
lean_object* v___x_284_; 
v___x_284_ = lean_box(0);
return v___x_284_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_285_; lean_object* v_vs_286_; lean_object* v___x_287_; size_t v_i_288_; lean_object* v___x_289_; 
v_ks_285_ = lean_ctor_get(v_x_264_, 0);
v_vs_286_ = lean_ctor_get(v_x_264_, 1);
v___x_287_ = lean_box(0);
v_i_288_ = ((size_t)0ULL);
v___x_289_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg(v_ks_285_, v_vs_286_, v_x_266_, v___x_287_, v_i_288_);
return v___x_289_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_290_, lean_object* v_x_291_, lean_object* v_x_292_){
_start:
{
size_t v_x_672__boxed_293_; lean_object* v_res_294_; 
v_x_672__boxed_293_ = lean_unbox_usize(v_x_291_);
lean_dec(v_x_291_);
v_res_294_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg(v_x_290_, v_x_672__boxed_293_, v_x_292_);
lean_dec_ref(v_x_292_);
lean_dec_ref(v_x_290_);
return v_res_294_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg(lean_object* v_x_295_, lean_object* v_x_296_){
_start:
{
size_t v___x_297_; size_t v___x_298_; size_t v___x_299_; uint64_t v___x_300_; size_t v___x_301_; lean_object* v___x_302_; 
v___x_297_ = lean_ptr_addr(v_x_296_);
v___x_298_ = ((size_t)3ULL);
v___x_299_ = lean_usize_shift_right(v___x_297_, v___x_298_);
v___x_300_ = lean_usize_to_uint64(v___x_299_);
v___x_301_ = lean_uint64_to_usize(v___x_300_);
v___x_302_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg(v_x_295_, v___x_301_, v_x_296_);
return v___x_302_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg___boxed(lean_object* v_x_303_, lean_object* v_x_304_){
_start:
{
lean_object* v_res_305_; 
v_res_305_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg(v_x_303_, v_x_304_);
lean_dec_ref(v_x_304_);
lean_dec_ref(v_x_303_);
return v_res_305_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(lean_object* v_e_306_, lean_object* v_a_307_, lean_object* v_a_308_){
_start:
{
lean_object* v___y_310_; uint8_t v___y_311_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(v_a_307_, v_a_308_);
v___y_310_ = _res.v0;
v___y_311_ = _res.v1;
}
if (v___y_311_ == 0)
{
lean_object* v_exprToStructId_312_; lean_object* v___x_313_; uint8_t v_tag_314_; 
v_exprToStructId_312_ = lean_ctor_get(v___y_310_, 2);
lean_inc_ref(v_exprToStructId_312_);
lean_dec(v___y_310_);
v___x_313_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg(v_exprToStructId_312_, v_e_306_);
lean_dec_ref(v_exprToStructId_312_);
v_tag_314_ = 0;
struct lean_results_1 _res = {v___x_313_, v_tag_314_};
return _res;
}
else
{
uint8_t v_tag_315_; 
v_tag_315_ = 1;
struct lean_results_1 _res = {v___y_310_, v_tag_315_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg___boxed(lean_object* v_e_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_){
_start:
{
lean_object* v_res_320_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(v_e_316_, v_a_317_, v_a_318_);
v_res_320_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_320_, 0, _res.v0);
}
lean_dec_ref(v_a_318_);
lean_dec(v_a_317_);
lean_dec_ref(v_e_316_);
return v_res_320_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f(lean_object* v_e_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_){
_start:
{
return l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(v_e_321_, v_a_322_, v_a_330_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___boxed(lean_object* v_e_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_){
_start:
{
lean_object* v_res_347_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f(v_e_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_, v_a_340_, v_a_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_);
v_res_347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_347_, 0, _res.v0);
}
lean_dec(v_a_345_);
lean_dec_ref(v_a_344_);
lean_dec(v_a_343_);
lean_dec_ref(v_a_342_);
lean_dec(v_a_341_);
lean_dec_ref(v_a_340_);
lean_dec(v_a_339_);
lean_dec_ref(v_a_338_);
lean_dec(v_a_337_);
lean_dec(v_a_336_);
lean_dec_ref(v_e_335_);
return v_res_347_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0(lean_object* v_00_u03b2_348_, lean_object* v_x_349_, lean_object* v_x_350_){
_start:
{
lean_object* v___x_351_; 
v___x_351_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___redArg(v_x_349_, v_x_350_);
return v___x_351_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0___boxed(lean_object* v_00_u03b2_352_, lean_object* v_x_353_, lean_object* v_x_354_){
_start:
{
lean_object* v_res_355_; 
v_res_355_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0(v_00_u03b2_352_, v_x_353_, v_x_354_);
lean_dec_ref(v_x_354_);
lean_dec_ref(v_x_353_);
return v_res_355_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0(lean_object* v_00_u03b2_356_, lean_object* v_x_357_, size_t v_x_358_, lean_object* v_x_359_){
_start:
{
lean_object* v___x_360_; 
v___x_360_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___redArg(v_x_357_, v_x_358_, v_x_359_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_361_, lean_object* v_x_362_, lean_object* v_x_363_, lean_object* v_x_364_){
_start:
{
size_t v_x_775__boxed_365_; lean_object* v_res_366_; 
v_x_775__boxed_365_ = lean_unbox_usize(v_x_363_);
lean_dec(v_x_363_);
v_res_366_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0(v_00_u03b2_361_, v_x_362_, v_x_775__boxed_365_, v_x_364_);
lean_dec_ref(v_x_364_);
lean_dec_ref(v_x_362_);
return v_res_366_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_367_, lean_object* v_keys_368_, lean_object* v_vals_369_, lean_object* v_heq_370_, lean_object* v_k_371_, lean_object* v_miss_372_, size_t v_i_373_){
_start:
{
lean_object* v___x_374_; 
v___x_374_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_368_, v_vals_369_, v_k_371_, v_miss_372_, v_i_373_);
return v___x_374_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_375_, lean_object* v_keys_376_, lean_object* v_vals_377_, lean_object* v_heq_378_, lean_object* v_k_379_, lean_object* v_miss_380_, lean_object* v_i_381_){
_start:
{
size_t v_i_boxed_382_; lean_object* v_res_383_; 
v_i_boxed_382_ = lean_unbox_usize(v_i_381_);
lean_dec(v_i_381_);
v_res_383_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f_spec__0_spec__0_spec__1(v_00_u03b2_375_, v_keys_376_, v_vals_377_, v_heq_378_, v_k_379_, v_miss_380_, v_i_boxed_382_);
lean_dec(v_miss_380_);
lean_dec_ref(v_k_379_);
lean_dec_ref(v_vals_377_);
lean_dec_ref(v_keys_376_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_384_, lean_object* v_x_385_, lean_object* v_x_386_, lean_object* v_x_387_){
_start:
{
lean_object* v_ks_388_; lean_object* v_vs_389_; lean_object* v___x_391_; uint8_t v_isShared_392_; uint8_t v_isSharedCheck_415_; 
v_ks_388_ = lean_ctor_get(v_x_384_, 0);
v_vs_389_ = lean_ctor_get(v_x_384_, 1);
v_isSharedCheck_415_ = !lean_is_exclusive(v_x_384_);
if (v_isSharedCheck_415_ == 0)
{
v___x_391_ = v_x_384_;
v_isShared_392_ = v_isSharedCheck_415_;
goto v_resetjp_390_;
}
else
{
lean_inc(v_vs_389_);
lean_inc(v_ks_388_);
lean_dec(v_x_384_);
v___x_391_ = lean_box(0);
v_isShared_392_ = v_isSharedCheck_415_;
goto v_resetjp_390_;
}
v_resetjp_390_:
{
lean_object* v___x_393_; uint8_t v___x_394_; 
v___x_393_ = lean_array_get_size(v_ks_388_);
v___x_394_ = lean_nat_dec_lt(v_x_385_, v___x_393_);
if (v___x_394_ == 0)
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_398_; 
lean_dec(v_x_385_);
v___x_395_ = lean_array_push(v_ks_388_, v_x_386_);
v___x_396_ = lean_array_push(v_vs_389_, v_x_387_);
if (v_isShared_392_ == 0)
{
lean_ctor_set(v___x_391_, 1, v___x_396_);
lean_ctor_set(v___x_391_, 0, v___x_395_);
v___x_398_ = v___x_391_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_399_; 
v_reuseFailAlloc_399_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_399_, 0, v___x_395_);
lean_ctor_set(v_reuseFailAlloc_399_, 1, v___x_396_);
v___x_398_ = v_reuseFailAlloc_399_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
return v___x_398_;
}
}
else
{
lean_object* v_k_x27_400_; size_t v___x_401_; size_t v___x_402_; uint8_t v___x_403_; 
v_k_x27_400_ = lean_array_fget_borrowed(v_ks_388_, v_x_385_);
v___x_401_ = lean_ptr_addr(v_x_386_);
v___x_402_ = lean_ptr_addr(v_k_x27_400_);
v___x_403_ = lean_usize_dec_eq(v___x_401_, v___x_402_);
if (v___x_403_ == 0)
{
lean_object* v___x_405_; 
if (v_isShared_392_ == 0)
{
v___x_405_ = v___x_391_;
goto v_reusejp_404_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v_ks_388_);
lean_ctor_set(v_reuseFailAlloc_409_, 1, v_vs_389_);
v___x_405_ = v_reuseFailAlloc_409_;
goto v_reusejp_404_;
}
v_reusejp_404_:
{
lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_406_ = lean_unsigned_to_nat(1u);
v___x_407_ = lean_nat_add(v_x_385_, v___x_406_);
lean_dec(v_x_385_);
v_x_384_ = v___x_405_;
v_x_385_ = v___x_407_;
goto _start;
}
}
else
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_413_; 
v___x_410_ = lean_array_fset(v_ks_388_, v_x_385_, v_x_386_);
v___x_411_ = lean_array_fset(v_vs_389_, v_x_385_, v_x_387_);
lean_dec(v_x_385_);
if (v_isShared_392_ == 0)
{
lean_ctor_set(v___x_391_, 1, v___x_411_);
lean_ctor_set(v___x_391_, 0, v___x_410_);
v___x_413_ = v___x_391_;
goto v_reusejp_412_;
}
else
{
lean_object* v_reuseFailAlloc_414_; 
v_reuseFailAlloc_414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_414_, 0, v___x_410_);
lean_ctor_set(v_reuseFailAlloc_414_, 1, v___x_411_);
v___x_413_ = v_reuseFailAlloc_414_;
goto v_reusejp_412_;
}
v_reusejp_412_:
{
return v___x_413_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1___redArg(lean_object* v_n_416_, lean_object* v_k_417_, lean_object* v_v_418_){
_start:
{
lean_object* v___x_419_; lean_object* v___x_420_; 
v___x_419_ = lean_unsigned_to_nat(0u);
v___x_420_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2___redArg(v_n_416_, v___x_419_, v_k_417_, v_v_418_);
return v___x_420_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_421_; 
v___x_421_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_421_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(lean_object* v_x_422_, size_t v_x_423_, size_t v_x_424_, lean_object* v_x_425_, lean_object* v_x_426_){
_start:
{
if (lean_ptr_tag(v_x_422_) == 0)
{
lean_object* v_es_427_; size_t v___x_428_; size_t v___x_429_; lean_object* v_j_430_; lean_object* v___x_431_; uint8_t v___x_432_; 
v_es_427_ = lean_ctor_get(v_x_422_, 0);
v___x_428_ = ((size_t)31ULL);
v___x_429_ = lean_usize_land(v_x_423_, v___x_428_);
v_j_430_ = lean_usize_to_nat(v___x_429_);
v___x_431_ = lean_array_get_size(v_es_427_);
v___x_432_ = lean_nat_dec_lt(v_j_430_, v___x_431_);
if (v___x_432_ == 0)
{
lean_dec(v_j_430_);
lean_dec(v_x_426_);
lean_dec_ref(v_x_425_);
return v_x_422_;
}
else
{
lean_object* v___x_434_; uint8_t v_isShared_435_; uint8_t v_isSharedCheck_474_; 
lean_inc_ref(v_es_427_);
v_isSharedCheck_474_ = !lean_is_exclusive(v_x_422_);
if (v_isSharedCheck_474_ == 0)
{
lean_object* v_unused_475_; 
v_unused_475_ = lean_ctor_get(v_x_422_, 0);
lean_dec(v_unused_475_);
v___x_434_ = v_x_422_;
v_isShared_435_ = v_isSharedCheck_474_;
goto v_resetjp_433_;
}
else
{
lean_dec(v_x_422_);
v___x_434_ = lean_box(0);
v_isShared_435_ = v_isSharedCheck_474_;
goto v_resetjp_433_;
}
v_resetjp_433_:
{
lean_object* v_xs_436_; lean_object* v_v_437_; lean_object* v___x_438_; lean_object* v_xs_x27_439_; lean_object* v___y_441_; 
v_xs_436_ = lean_ensure_exclusive_array(v_es_427_);
v_v_437_ = lean_array_fget_borrowed(v_xs_436_, v_j_430_);
v___x_438_ = lean_box(0);
v_xs_x27_439_ = lean_array_fset_exclusive_no_dec(v_xs_436_, v_j_430_, v___x_438_);
switch(lean_obj_tag(v_v_437_))
{
case 0:
{
lean_object* v_key_446_; lean_object* v_val_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_459_; 
v_key_446_ = lean_ctor_get(v_v_437_, 0);
v_val_447_ = lean_ctor_get(v_v_437_, 1);
v_isSharedCheck_459_ = !lean_is_exclusive(v_v_437_);
if (v_isSharedCheck_459_ == 0)
{
v___x_449_ = v_v_437_;
v_isShared_450_ = v_isSharedCheck_459_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_val_447_);
lean_inc(v_key_446_);
lean_dec(v_v_437_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_459_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
size_t v___x_451_; size_t v___x_452_; uint8_t v___x_453_; 
v___x_451_ = lean_ptr_addr(v_x_425_);
v___x_452_ = lean_ptr_addr(v_key_446_);
v___x_453_ = lean_usize_dec_eq(v___x_451_, v___x_452_);
if (v___x_453_ == 0)
{
lean_object* v___x_454_; lean_object* v___x_455_; 
lean_del_object(v___x_449_);
v___x_454_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_446_, v_val_447_, v_x_425_, v_x_426_);
v___x_455_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_455_, 0, v___x_454_);
v___y_441_ = v___x_455_;
goto v___jp_440_;
}
else
{
lean_object* v___x_457_; 
lean_dec(v_val_447_);
lean_dec(v_key_446_);
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 1, v_x_426_);
lean_ctor_set(v___x_449_, 0, v_x_425_);
v___x_457_ = v___x_449_;
goto v_reusejp_456_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v_x_425_);
lean_ctor_set(v_reuseFailAlloc_458_, 1, v_x_426_);
v___x_457_ = v_reuseFailAlloc_458_;
goto v_reusejp_456_;
}
v_reusejp_456_:
{
v___y_441_ = v___x_457_;
goto v___jp_440_;
}
}
}
}
case 1:
{
lean_object* v_node_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_472_; 
v_node_460_ = lean_ctor_get(v_v_437_, 0);
v_isSharedCheck_472_ = !lean_is_exclusive(v_v_437_);
if (v_isSharedCheck_472_ == 0)
{
v___x_462_ = v_v_437_;
v_isShared_463_ = v_isSharedCheck_472_;
goto v_resetjp_461_;
}
else
{
lean_inc(v_node_460_);
lean_dec(v_v_437_);
v___x_462_ = lean_box(0);
v_isShared_463_ = v_isSharedCheck_472_;
goto v_resetjp_461_;
}
v_resetjp_461_:
{
size_t v___x_464_; size_t v___x_465_; size_t v___x_466_; size_t v___x_467_; lean_object* v___x_468_; lean_object* v___x_470_; 
v___x_464_ = ((size_t)5ULL);
v___x_465_ = lean_usize_shift_right(v_x_423_, v___x_464_);
v___x_466_ = ((size_t)1ULL);
v___x_467_ = lean_usize_add(v_x_424_, v___x_466_);
v___x_468_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(v_node_460_, v___x_465_, v___x_467_, v_x_425_, v_x_426_);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 0, v___x_468_);
v___x_470_ = v___x_462_;
goto v_reusejp_469_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v___x_468_);
v___x_470_ = v_reuseFailAlloc_471_;
goto v_reusejp_469_;
}
v_reusejp_469_:
{
v___y_441_ = v___x_470_;
goto v___jp_440_;
}
}
}
case 2:
{
lean_object* v___x_473_; 
v___x_473_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_473_, 0, v_x_425_);
lean_ctor_set(v___x_473_, 1, v_x_426_);
v___y_441_ = v___x_473_;
goto v___jp_440_;
}
default: LEAN_UNREACHABLE();
}
v___jp_440_:
{
lean_object* v___x_442_; lean_object* v___x_444_; 
v___x_442_ = lean_array_fset(v_xs_x27_439_, v_j_430_, v___y_441_);
lean_dec(v_j_430_);
if (v_isShared_435_ == 0)
{
lean_ctor_set(v___x_434_, 0, v___x_442_);
v___x_444_ = v___x_434_;
goto v_reusejp_443_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v___x_442_);
v___x_444_ = v_reuseFailAlloc_445_;
goto v_reusejp_443_;
}
v_reusejp_443_:
{
return v___x_444_;
}
}
}
}
}
else
{
lean_object* v_ks_476_; lean_object* v_vs_477_; lean_object* v___x_479_; uint8_t v_isShared_480_; uint8_t v_isSharedCheck_495_; 
v_ks_476_ = lean_ctor_get(v_x_422_, 0);
v_vs_477_ = lean_ctor_get(v_x_422_, 1);
v_isSharedCheck_495_ = !lean_is_exclusive(v_x_422_);
if (v_isSharedCheck_495_ == 0)
{
v___x_479_ = v_x_422_;
v_isShared_480_ = v_isSharedCheck_495_;
goto v_resetjp_478_;
}
else
{
lean_inc(v_vs_477_);
lean_inc(v_ks_476_);
lean_dec(v_x_422_);
v___x_479_ = lean_box(0);
v_isShared_480_ = v_isSharedCheck_495_;
goto v_resetjp_478_;
}
v_resetjp_478_:
{
lean_object* v___x_482_; 
if (v_isShared_480_ == 0)
{
v___x_482_ = v___x_479_;
goto v_reusejp_481_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v_ks_476_);
lean_ctor_set(v_reuseFailAlloc_494_, 1, v_vs_477_);
v___x_482_ = v_reuseFailAlloc_494_;
goto v_reusejp_481_;
}
v_reusejp_481_:
{
lean_object* v_newNode_483_; size_t v___x_484_; uint8_t v___x_485_; 
v_newNode_483_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1___redArg(v___x_482_, v_x_425_, v_x_426_);
v___x_484_ = ((size_t)7ULL);
v___x_485_ = lean_usize_dec_le(v___x_484_, v_x_424_);
if (v___x_485_ == 0)
{
lean_object* v___x_486_; lean_object* v___x_487_; uint8_t v___x_488_; 
v___x_486_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_483_);
v___x_487_ = lean_unsigned_to_nat(4u);
v___x_488_ = lean_nat_dec_lt(v___x_486_, v___x_487_);
lean_dec(v___x_486_);
if (v___x_488_ == 0)
{
lean_object* v_ks_489_; lean_object* v_vs_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; 
v_ks_489_ = lean_ctor_get(v_newNode_483_, 0);
lean_inc_ref(v_ks_489_);
v_vs_490_ = lean_ctor_get(v_newNode_483_, 1);
lean_inc_ref(v_vs_490_);
lean_dec_ref(v_newNode_483_);
v___x_491_ = lean_unsigned_to_nat(0u);
v___x_492_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___closed__0);
v___x_493_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg(v_x_424_, v_ks_489_, v_vs_490_, v___x_491_, v___x_492_);
lean_dec_ref(v_vs_490_);
lean_dec_ref(v_ks_489_);
return v___x_493_;
}
else
{
return v_newNode_483_;
}
}
else
{
return v_newNode_483_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg(size_t v_depth_496_, lean_object* v_keys_497_, lean_object* v_vals_498_, lean_object* v_i_499_, lean_object* v_entries_500_){
_start:
{
lean_object* v___x_501_; uint8_t v___x_502_; 
v___x_501_ = lean_array_get_size(v_keys_497_);
v___x_502_ = lean_nat_dec_lt(v_i_499_, v___x_501_);
if (v___x_502_ == 0)
{
lean_dec(v_i_499_);
return v_entries_500_;
}
else
{
lean_object* v_k_503_; lean_object* v_v_504_; size_t v___x_505_; size_t v___x_506_; size_t v___x_507_; uint64_t v___x_508_; size_t v_h_509_; size_t v___x_510_; lean_object* v___x_511_; size_t v___x_512_; size_t v___x_513_; size_t v___x_514_; size_t v_h_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
v_k_503_ = lean_array_fget_borrowed(v_keys_497_, v_i_499_);
v_v_504_ = lean_array_fget_borrowed(v_vals_498_, v_i_499_);
v___x_505_ = lean_ptr_addr(v_k_503_);
v___x_506_ = ((size_t)3ULL);
v___x_507_ = lean_usize_shift_right(v___x_505_, v___x_506_);
v___x_508_ = lean_usize_to_uint64(v___x_507_);
v_h_509_ = lean_uint64_to_usize(v___x_508_);
v___x_510_ = ((size_t)5ULL);
v___x_511_ = lean_unsigned_to_nat(1u);
v___x_512_ = ((size_t)1ULL);
v___x_513_ = lean_usize_sub(v_depth_496_, v___x_512_);
v___x_514_ = lean_usize_mul(v___x_510_, v___x_513_);
v_h_515_ = lean_usize_shift_right(v_h_509_, v___x_514_);
v___x_516_ = lean_nat_add(v_i_499_, v___x_511_);
lean_dec(v_i_499_);
lean_inc(v_v_504_);
lean_inc(v_k_503_);
v___x_517_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(v_entries_500_, v_h_515_, v_depth_496_, v_k_503_, v_v_504_);
v_i_499_ = v___x_516_;
v_entries_500_ = v___x_517_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_519_, lean_object* v_keys_520_, lean_object* v_vals_521_, lean_object* v_i_522_, lean_object* v_entries_523_){
_start:
{
size_t v_depth_boxed_524_; lean_object* v_res_525_; 
v_depth_boxed_524_ = lean_unbox_usize(v_depth_519_);
lean_dec(v_depth_519_);
v_res_525_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg(v_depth_boxed_524_, v_keys_520_, v_vals_521_, v_i_522_, v_entries_523_);
lean_dec_ref(v_vals_521_);
lean_dec_ref(v_keys_520_);
return v_res_525_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg___boxed(lean_object* v_x_526_, lean_object* v_x_527_, lean_object* v_x_528_, lean_object* v_x_529_, lean_object* v_x_530_){
_start:
{
size_t v_x_6080__boxed_531_; size_t v_x_6081__boxed_532_; lean_object* v_res_533_; 
v_x_6080__boxed_531_ = lean_unbox_usize(v_x_527_);
lean_dec(v_x_527_);
v_x_6081__boxed_532_ = lean_unbox_usize(v_x_528_);
lean_dec(v_x_528_);
v_res_533_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(v_x_526_, v_x_6080__boxed_531_, v_x_6081__boxed_532_, v_x_529_, v_x_530_);
return v_res_533_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0___redArg(lean_object* v_x_534_, lean_object* v_x_535_, lean_object* v_x_536_){
_start:
{
size_t v___x_537_; size_t v___x_538_; size_t v___x_539_; uint64_t v___x_540_; size_t v___x_541_; size_t v___x_542_; lean_object* v___x_543_; 
v___x_537_ = lean_ptr_addr(v_x_535_);
v___x_538_ = ((size_t)3ULL);
v___x_539_ = lean_usize_shift_right(v___x_537_, v___x_538_);
v___x_540_ = lean_usize_to_uint64(v___x_539_);
v___x_541_ = lean_uint64_to_usize(v___x_540_);
v___x_542_ = ((size_t)1ULL);
v___x_543_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(v_x_534_, v___x_541_, v___x_542_, v_x_535_, v_x_536_);
return v___x_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0(lean_object* v_e_544_, lean_object* v_a_545_, lean_object* v_s_546_){
_start:
{
lean_object* v_structs_547_; lean_object* v_typeIdOf_548_; lean_object* v_exprToStructId_549_; lean_object* v_exprToStructIdEntries_550_; lean_object* v_forbiddenNatModules_551_; lean_object* v_natStructs_552_; lean_object* v_natTypeIdOf_553_; lean_object* v_exprToNatStructId_554_; lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_564_; 
v_structs_547_ = lean_ctor_get(v_s_546_, 0);
v_typeIdOf_548_ = lean_ctor_get(v_s_546_, 1);
v_exprToStructId_549_ = lean_ctor_get(v_s_546_, 2);
v_exprToStructIdEntries_550_ = lean_ctor_get(v_s_546_, 3);
v_forbiddenNatModules_551_ = lean_ctor_get(v_s_546_, 4);
v_natStructs_552_ = lean_ctor_get(v_s_546_, 5);
v_natTypeIdOf_553_ = lean_ctor_get(v_s_546_, 6);
v_exprToNatStructId_554_ = lean_ctor_get(v_s_546_, 7);
v_isSharedCheck_564_ = !lean_is_exclusive(v_s_546_);
if (v_isSharedCheck_564_ == 0)
{
v___x_556_ = v_s_546_;
v_isShared_557_ = v_isSharedCheck_564_;
goto v_resetjp_555_;
}
else
{
lean_inc(v_exprToNatStructId_554_);
lean_inc(v_natTypeIdOf_553_);
lean_inc(v_natStructs_552_);
lean_inc(v_forbiddenNatModules_551_);
lean_inc(v_exprToStructIdEntries_550_);
lean_inc(v_exprToStructId_549_);
lean_inc(v_typeIdOf_548_);
lean_inc(v_structs_547_);
lean_dec(v_s_546_);
v___x_556_ = lean_box(0);
v_isShared_557_ = v_isSharedCheck_564_;
goto v_resetjp_555_;
}
v_resetjp_555_:
{
lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_562_; 
lean_inc_n(v_a_545_, 2);
lean_inc_ref(v_e_544_);
v___x_558_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0___redArg(v_exprToStructId_549_, v_e_544_, v_a_545_);
v___x_559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_559_, 0, v_e_544_);
lean_ctor_set(v___x_559_, 1, v_a_545_);
v___x_560_ = l_Lean_PersistentArray_push___redArg(v_exprToStructIdEntries_550_, v___x_559_);
if (v_isShared_557_ == 0)
{
lean_ctor_set(v___x_556_, 3, v___x_560_);
lean_ctor_set(v___x_556_, 2, v___x_558_);
v___x_562_ = v___x_556_;
goto v_reusejp_561_;
}
else
{
lean_object* v_reuseFailAlloc_563_; 
v_reuseFailAlloc_563_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_563_, 0, v_structs_547_);
lean_ctor_set(v_reuseFailAlloc_563_, 1, v_typeIdOf_548_);
lean_ctor_set(v_reuseFailAlloc_563_, 2, v___x_558_);
lean_ctor_set(v_reuseFailAlloc_563_, 3, v___x_560_);
lean_ctor_set(v_reuseFailAlloc_563_, 4, v_forbiddenNatModules_551_);
lean_ctor_set(v_reuseFailAlloc_563_, 5, v_natStructs_552_);
lean_ctor_set(v_reuseFailAlloc_563_, 6, v_natTypeIdOf_553_);
lean_ctor_set(v_reuseFailAlloc_563_, 7, v_exprToNatStructId_554_);
v___x_562_ = v_reuseFailAlloc_563_;
goto v_reusejp_561_;
}
v_reusejp_561_:
{
return v___x_562_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0___boxed(lean_object* v_e_565_, lean_object* v_a_566_, lean_object* v_s_567_){
_start:
{
lean_object* v_res_568_; 
v_res_568_ = l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0(v_e_565_, v_a_566_, v_s_567_);
lean_dec(v_a_566_);
return v_res_568_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1(void){
_start:
{
lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_570_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__0));
v___x_571_ = l_Lean_stringToMessageData(v___x_570_);
return v___x_571_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg(lean_object* v_e_572_, lean_object* v_a_573_, lean_object* v_a_574_, lean_object* v_a_575_, lean_object* v_a_576_, lean_object* v_a_577_, lean_object* v_a_578_, lean_object* v_a_579_, lean_object* v_a_580_){
_start:
{
lean_object* v___f_585_; lean_object* v___y_586_; uint8_t v___y_587_; 
lean_inc(v_a_573_);
lean_inc_ref(v_e_572_);
v___f_585_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_585_, 0, v_e_572_);
lean_closure_set(v___f_585_, 1, v_a_573_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getTermStructId_x3f___redArg(v_e_572_, v_a_574_, v_a_579_);
v___y_586_ = _res.v0;
v___y_587_ = _res.v1;
}
if (v___y_587_ == 0)
{
if (lean_obj_tag(v___y_586_) == 1)
{
lean_object* v_val_588_; uint8_t v___x_589_; 
lean_dec_ref(v___f_585_);
v_val_588_ = lean_ctor_get(v___y_586_, 0);
lean_inc(v_val_588_);
lean_dec_ref_known(v___y_586_, 1);
v___x_589_ = lean_nat_dec_eq(v_val_588_, v_a_573_);
lean_dec(v_val_588_);
if (v___x_589_ == 0)
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___y_593_; uint8_t v___y_594_; 
v___x_590_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___closed__1);
v___x_591_ = l_Lean_indentExpr(v_e_572_);
v___x_592_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_592_, 0, v___x_590_);
lean_ctor_set(v___x_592_, 1, v___x_591_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_575_);
v___y_593_ = _res.v0;
v___y_594_ = _res.v1;
}
if (v___y_594_ == 0)
{
uint8_t v_verbose_595_; 
v_verbose_595_ = lean_ctor_get_uint8(v___y_593_, 0);
lean_dec(v___y_593_);
if (v_verbose_595_ == 0)
{
lean_dec_ref_known(v___x_592_, 2);
goto v___jp_582_;
}
else
{
lean_object* v___y_596_; uint8_t v___y_597_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_592_, v_a_575_, v_a_576_, v_a_577_, v_a_578_, v_a_579_, v_a_580_);
v___y_596_ = _res.v0;
v___y_597_ = _res.v1;
}
if (v___y_597_ == 0)
{
lean_dec(v___y_596_);
goto v___jp_582_;
}
else
{
struct lean_results_1 _res = {v___y_596_, v___y_597_};
return _res;
}
}
}
else
{
uint8_t v_tag_598_; 
lean_dec_ref_known(v___x_592_, 2);
v_tag_598_ = 1;
struct lean_results_1 _res = {v___y_593_, v_tag_598_};
return _res;
}
}
else
{
lean_dec_ref(v_e_572_);
goto v___jp_582_;
}
}
else
{
lean_object* v___x_599_; 
lean_dec(v___y_586_);
lean_dec_ref(v_e_572_);
v___x_599_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_599_, v___f_585_, v_a_574_);
}
}
else
{
uint8_t v_tag_602_; 
lean_dec_ref(v___f_585_);
lean_dec_ref(v_e_572_);
v_tag_602_ = 1;
struct lean_results_1 _res = {v___y_586_, v_tag_602_};
return _res;
}
v___jp_582_:
{
lean_object* v___x_583_; uint8_t v_tag_584_; 
v___x_583_ = lean_box(0);
v_tag_584_ = 0;
struct lean_results_1 _res = {v___x_583_, v_tag_584_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg___boxed(lean_object* v_e_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_, lean_object* v_a_608_, lean_object* v_a_609_, lean_object* v_a_610_, lean_object* v_a_611_, lean_object* v_a_612_){
_start:
{
lean_object* v_res_613_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg(v_e_603_, v_a_604_, v_a_605_, v_a_606_, v_a_607_, v_a_608_, v_a_609_, v_a_610_, v_a_611_);
v_res_613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_613_, 0, _res.v0);
}
lean_dec(v_a_611_);
lean_dec_ref(v_a_610_);
lean_dec(v_a_609_);
lean_dec_ref(v_a_608_);
lean_dec(v_a_607_);
lean_dec_ref(v_a_606_);
lean_dec(v_a_605_);
lean_dec(v_a_604_);
return v_res_613_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_setTermStructId(lean_object* v_e_614_, lean_object* v_a_615_, lean_object* v_a_616_, lean_object* v_a_617_, lean_object* v_a_618_, lean_object* v_a_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_){
_start:
{
return l_Lean_Meta_Grind_Arith_Linear_setTermStructId___redArg(v_e_614_, v_a_615_, v_a_616_, v_a_620_, v_a_621_, v_a_622_, v_a_623_, v_a_624_, v_a_625_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermStructId___boxed(lean_object* v_e_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_, lean_object* v_a_637_, lean_object* v_a_638_, lean_object* v_a_639_, lean_object* v_a_640_, lean_object* v_a_641_){
_start:
{
lean_object* v_res_642_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_setTermStructId(v_e_629_, v_a_630_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_, v_a_637_, v_a_638_, v_a_639_, v_a_640_);
v_res_642_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_642_, 0, _res.v0);
}
lean_dec(v_a_640_);
lean_dec_ref(v_a_639_);
lean_dec(v_a_638_);
lean_dec_ref(v_a_637_);
lean_dec(v_a_636_);
lean_dec_ref(v_a_635_);
lean_dec(v_a_634_);
lean_dec_ref(v_a_633_);
lean_dec(v_a_632_);
lean_dec(v_a_631_);
lean_dec(v_a_630_);
return v_res_642_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0(lean_object* v_00_u03b2_643_, lean_object* v_x_644_, lean_object* v_x_645_, lean_object* v_x_646_){
_start:
{
lean_object* v___x_647_; 
v___x_647_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0___redArg(v_x_644_, v_x_645_, v_x_646_);
return v___x_647_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0(lean_object* v_00_u03b2_648_, lean_object* v_x_649_, size_t v_x_650_, size_t v_x_651_, lean_object* v_x_652_, lean_object* v_x_653_){
_start:
{
lean_object* v___x_654_; 
v___x_654_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___redArg(v_x_649_, v_x_650_, v_x_651_, v_x_652_, v_x_653_);
return v___x_654_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0___boxed(lean_object* v_00_u03b2_655_, lean_object* v_x_656_, lean_object* v_x_657_, lean_object* v_x_658_, lean_object* v_x_659_, lean_object* v_x_660_){
_start:
{
size_t v_x_6361__boxed_661_; size_t v_x_6362__boxed_662_; lean_object* v_res_663_; 
v_x_6361__boxed_661_ = lean_unbox_usize(v_x_657_);
lean_dec(v_x_657_);
v_x_6362__boxed_662_ = lean_unbox_usize(v_x_658_);
lean_dec(v_x_658_);
v_res_663_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0(v_00_u03b2_655_, v_x_656_, v_x_6361__boxed_661_, v_x_6362__boxed_662_, v_x_659_, v_x_660_);
return v_res_663_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_664_, lean_object* v_n_665_, lean_object* v_k_666_, lean_object* v_v_667_){
_start:
{
lean_object* v___x_668_; 
v___x_668_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1___redArg(v_n_665_, v_k_666_, v_v_667_);
return v___x_668_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_669_, size_t v_depth_670_, lean_object* v_keys_671_, lean_object* v_vals_672_, lean_object* v_heq_673_, lean_object* v_i_674_, lean_object* v_entries_675_){
_start:
{
lean_object* v___x_676_; 
v___x_676_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___redArg(v_depth_670_, v_keys_671_, v_vals_672_, v_i_674_, v_entries_675_);
return v___x_676_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_677_, lean_object* v_depth_678_, lean_object* v_keys_679_, lean_object* v_vals_680_, lean_object* v_heq_681_, lean_object* v_i_682_, lean_object* v_entries_683_){
_start:
{
size_t v_depth_boxed_684_; lean_object* v_res_685_; 
v_depth_boxed_684_ = lean_unbox_usize(v_depth_678_);
lean_dec(v_depth_678_);
v_res_685_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__2(v_00_u03b2_677_, v_depth_boxed_684_, v_keys_679_, v_vals_680_, v_heq_681_, v_i_682_, v_entries_683_);
lean_dec_ref(v_vals_680_);
lean_dec_ref(v_keys_679_);
return v_res_685_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_686_, lean_object* v_x_687_, lean_object* v_x_688_, lean_object* v_x_689_, lean_object* v_x_690_){
_start:
{
lean_object* v___x_691_; 
v___x_691_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermStructId_spec__0_spec__0_spec__1_spec__2___redArg(v_x_687_, v_x_688_, v_x_689_, v_x_690_);
return v___x_691_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0(lean_object* v_msgData_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_, lean_object* v___y_696_){
_start:
{
lean_object* v___x_698_; lean_object* v_env_699_; uint8_t v___x_700_; lean_object* v_env_701_; lean_object* v___x_702_; lean_object* v_toCold_703_; lean_object* v_mctx_704_; lean_object* v_lctx_705_; lean_object* v_options_706_; lean_object* v___x_707_; lean_object* v___x_708_; uint8_t v_tag_709_; 
v___x_698_ = lean_st_ref_get(v___y_696_);
v_env_699_ = lean_ctor_get(v___x_698_, 0);
lean_inc_ref(v_env_699_);
lean_dec(v___x_698_);
v___x_700_ = 0;
v_env_701_ = l_Lean_Environment_setRecordingDeps(v_env_699_, v___x_700_);
v___x_702_ = lean_st_ref_get(v___y_694_);
v_toCold_703_ = lean_ctor_get(v___y_695_, 0);
v_mctx_704_ = lean_ctor_get(v___x_702_, 0);
lean_inc_ref(v_mctx_704_);
lean_dec(v___x_702_);
v_lctx_705_ = lean_ctor_get(v___y_693_, 2);
v_options_706_ = lean_ctor_get(v_toCold_703_, 2);
lean_inc_ref(v_options_706_);
lean_inc_ref(v_lctx_705_);
v___x_707_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_707_, 0, v_env_701_);
lean_ctor_set(v___x_707_, 1, v_mctx_704_);
lean_ctor_set(v___x_707_, 2, v_lctx_705_);
lean_ctor_set(v___x_707_, 3, v_options_706_);
v___x_708_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_708_, 0, v___x_707_);
lean_ctor_set(v___x_708_, 1, v_msgData_692_);
v_tag_709_ = 0;
struct lean_results_1 _res = {v___x_708_, v_tag_709_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0___boxed(lean_object* v_msgData_710_, lean_object* v___y_711_, lean_object* v___y_712_, lean_object* v___y_713_, lean_object* v___y_714_, lean_object* v___y_715_){
_start:
{
lean_object* v_res_716_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0(v_msgData_710_, v___y_711_, v___y_712_, v___y_713_, v___y_714_);
v_res_716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_716_, 0, _res.v0);
}
lean_dec(v___y_714_);
lean_dec_ref(v___y_713_);
lean_dec(v___y_712_);
lean_dec_ref(v___y_711_);
return v_res_716_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(lean_object* v_msg_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_){
_start:
{
lean_object* v_ref_723_; lean_object* v___y_724_; uint8_t v___y_725_; lean_object* v___x_726_; uint8_t v_tag_727_; 
v_ref_723_ = lean_ctor_get(v___y_720_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0_spec__0(v_msg_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_);
v___y_724_ = _res.v0;
v___y_725_ = _res.v1;
}
lean_inc(v_ref_723_);
v___x_726_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_726_, 0, v_ref_723_);
lean_ctor_set(v___x_726_, 1, v___y_724_);
v_tag_727_ = 1;
struct lean_results_1 _res = {v___x_726_, v_tag_727_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg___boxed(lean_object* v_msg_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_){
_start:
{
lean_object* v_res_734_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v_msg_728_, v___y_729_, v___y_730_, v___y_731_, v___y_732_);
v_res_734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_734_, 0, _res.v0);
}
lean_dec(v___y_732_);
lean_dec_ref(v___y_731_);
lean_dec(v___y_730_);
lean_dec_ref(v___y_729_);
return v_res_734_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1(void){
_start:
{
lean_object* v___x_736_; lean_object* v___x_737_; 
v___x_736_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__0));
v___x_737_ = l_Lean_stringToMessageData(v___x_736_);
return v___x_737_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst(lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_, lean_object* v_a_742_, lean_object* v_a_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_){
_start:
{
lean_object* v___y_750_; uint8_t v___y_751_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_738_, v_a_739_, v_a_740_, v_a_741_, v_a_742_, v_a_743_, v_a_744_, v_a_745_, v_a_746_, v_a_747_, v_a_748_);
v___y_750_ = _res.v0;
v___y_751_ = _res.v1;
}
if (v___y_751_ == 0)
{
lean_object* v_noNatDivInst_x3f_752_; 
v_noNatDivInst_x3f_752_ = lean_ctor_get(v___y_750_, 11);
lean_inc(v_noNatDivInst_x3f_752_);
lean_dec(v___y_750_);
if (lean_obj_tag(v_noNatDivInst_x3f_752_) == 1)
{
lean_object* v_val_753_; uint8_t v_tag_754_; 
v_val_753_ = lean_ctor_get(v_noNatDivInst_x3f_752_, 0);
lean_inc(v_val_753_);
lean_dec_ref_known(v_noNatDivInst_x3f_752_, 1);
v_tag_754_ = 0;
struct lean_results_1 _res = {v_val_753_, v_tag_754_};
return _res;
}
else
{
lean_object* v___x_755_; 
lean_dec(v_noNatDivInst_x3f_752_);
v___x_755_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_755_, v_a_745_, v_a_746_, v_a_747_, v_a_748_);
}
}
else
{
uint8_t v_tag_758_; 
v_tag_758_ = 1;
struct lean_results_1 _res = {v___y_750_, v_tag_758_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst___boxed(lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_){
_start:
{
lean_object* v_res_771_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNoNatDivInst(v_a_759_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_);
v_res_771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_771_, 0, _res.v0);
}
lean_dec(v_a_769_);
lean_dec_ref(v_a_768_);
lean_dec(v_a_767_);
lean_dec_ref(v_a_766_);
lean_dec(v_a_765_);
lean_dec_ref(v_a_764_);
lean_dec(v_a_763_);
lean_dec_ref(v_a_762_);
lean_dec(v_a_761_);
lean_dec(v_a_760_);
lean_dec(v_a_759_);
return v_res_771_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0(lean_object* v_00_u03b1_772_, lean_object* v_msg_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v_msg_773_, v___y_781_, v___y_782_, v___y_783_, v___y_784_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___boxed(lean_object* v_00_u03b1_788_, lean_object* v_msg_789_, lean_object* v___y_790_, lean_object* v___y_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_, lean_object* v___y_799_, lean_object* v___y_800_, lean_object* v___y_801_){
_start:
{
lean_object* v_res_802_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0(v_00_u03b1_788_, v_msg_789_, v___y_790_, v___y_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_, v___y_798_, v___y_799_, v___y_800_);
v_res_802_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_802_, 0, _res.v0);
}
lean_dec(v___y_800_);
lean_dec_ref(v___y_799_);
lean_dec(v___y_798_);
lean_dec_ref(v___y_797_);
lean_dec(v___y_796_);
lean_dec_ref(v___y_795_);
lean_dec(v___y_794_);
lean_dec_ref(v___y_793_);
lean_dec(v___y_792_);
lean_dec(v___y_791_);
lean_dec(v___y_790_);
return v_res_802_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1(void){
_start:
{
lean_object* v___x_804_; lean_object* v___x_805_; 
v___x_804_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__0));
v___x_805_ = l_Lean_stringToMessageData(v___x_804_);
return v___x_805_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLEInst(lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_, lean_object* v_a_809_, lean_object* v_a_810_, lean_object* v_a_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_){
_start:
{
lean_object* v___y_818_; uint8_t v___y_819_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_806_, v_a_807_, v_a_808_, v_a_809_, v_a_810_, v_a_811_, v_a_812_, v_a_813_, v_a_814_, v_a_815_, v_a_816_);
v___y_818_ = _res.v0;
v___y_819_ = _res.v1;
}
if (v___y_819_ == 0)
{
lean_object* v_leInst_x3f_820_; 
v_leInst_x3f_820_ = lean_ctor_get(v___y_818_, 5);
lean_inc(v_leInst_x3f_820_);
lean_dec(v___y_818_);
if (lean_obj_tag(v_leInst_x3f_820_) == 1)
{
lean_object* v_val_821_; uint8_t v_tag_822_; 
v_val_821_ = lean_ctor_get(v_leInst_x3f_820_, 0);
lean_inc(v_val_821_);
lean_dec_ref_known(v_leInst_x3f_820_, 1);
v_tag_822_ = 0;
struct lean_results_1 _res = {v_val_821_, v_tag_822_};
return _res;
}
else
{
lean_object* v___x_823_; 
lean_dec(v_leInst_x3f_820_);
v___x_823_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLEInst___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_823_, v_a_813_, v_a_814_, v_a_815_, v_a_816_);
}
}
else
{
uint8_t v_tag_826_; 
v_tag_826_ = 1;
struct lean_results_1 _res = {v___y_818_, v_tag_826_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLEInst___boxed(lean_object* v_a_827_, lean_object* v_a_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_){
_start:
{
lean_object* v_res_839_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLEInst(v_a_827_, v_a_828_, v_a_829_, v_a_830_, v_a_831_, v_a_832_, v_a_833_, v_a_834_, v_a_835_, v_a_836_, v_a_837_);
v_res_839_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_839_, 0, _res.v0);
}
lean_dec(v_a_837_);
lean_dec_ref(v_a_836_);
lean_dec(v_a_835_);
lean_dec_ref(v_a_834_);
lean_dec(v_a_833_);
lean_dec_ref(v_a_832_);
lean_dec(v_a_831_);
lean_dec_ref(v_a_830_);
lean_dec(v_a_829_);
lean_dec(v_a_828_);
lean_dec(v_a_827_);
return v_res_839_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1(void){
_start:
{
lean_object* v___x_841_; lean_object* v___x_842_; 
v___x_841_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__0));
v___x_842_ = l_Lean_stringToMessageData(v___x_841_);
return v___x_842_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLTInst(lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_){
_start:
{
lean_object* v___y_855_; uint8_t v___y_856_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_);
v___y_855_ = _res.v0;
v___y_856_ = _res.v1;
}
if (v___y_856_ == 0)
{
lean_object* v_ltInst_x3f_857_; 
v_ltInst_x3f_857_ = lean_ctor_get(v___y_855_, 6);
lean_inc(v_ltInst_x3f_857_);
lean_dec(v___y_855_);
if (lean_obj_tag(v_ltInst_x3f_857_) == 1)
{
lean_object* v_val_858_; uint8_t v_tag_859_; 
v_val_858_ = lean_ctor_get(v_ltInst_x3f_857_, 0);
lean_inc(v_val_858_);
lean_dec_ref_known(v_ltInst_x3f_857_, 1);
v_tag_859_ = 0;
struct lean_results_1 _res = {v_val_858_, v_tag_859_};
return _res;
}
else
{
lean_object* v___x_860_; 
lean_dec(v_ltInst_x3f_857_);
v___x_860_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLTInst___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_860_, v_a_850_, v_a_851_, v_a_852_, v_a_853_);
}
}
else
{
uint8_t v_tag_863_; 
v_tag_863_ = 1;
struct lean_results_1 _res = {v___y_855_, v_tag_863_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLTInst___boxed(lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_, lean_object* v_a_875_){
_start:
{
lean_object* v_res_876_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLTInst(v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_, v_a_869_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_);
v_res_876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_876_, 0, _res.v0);
}
lean_dec(v_a_874_);
lean_dec_ref(v_a_873_);
lean_dec(v_a_872_);
lean_dec_ref(v_a_871_);
lean_dec(v_a_870_);
lean_dec_ref(v_a_869_);
lean_dec(v_a_868_);
lean_dec_ref(v_a_867_);
lean_dec(v_a_866_);
lean_dec(v_a_865_);
lean_dec(v_a_864_);
return v_res_876_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1(void){
_start:
{
lean_object* v___x_878_; lean_object* v___x_879_; 
v___x_878_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__0));
v___x_879_ = l_Lean_stringToMessageData(v___x_878_);
return v___x_879_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst(lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_){
_start:
{
lean_object* v___y_892_; uint8_t v___y_893_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_880_, v_a_881_, v_a_882_, v_a_883_, v_a_884_, v_a_885_, v_a_886_, v_a_887_, v_a_888_, v_a_889_, v_a_890_);
v___y_892_ = _res.v0;
v___y_893_ = _res.v1;
}
if (v___y_893_ == 0)
{
lean_object* v_lawfulOrderLTInst_x3f_894_; 
v_lawfulOrderLTInst_x3f_894_ = lean_ctor_get(v___y_892_, 7);
lean_inc(v_lawfulOrderLTInst_x3f_894_);
lean_dec(v___y_892_);
if (lean_obj_tag(v_lawfulOrderLTInst_x3f_894_) == 1)
{
lean_object* v_val_895_; uint8_t v_tag_896_; 
v_val_895_ = lean_ctor_get(v_lawfulOrderLTInst_x3f_894_, 0);
lean_inc(v_val_895_);
lean_dec_ref_known(v_lawfulOrderLTInst_x3f_894_, 1);
v_tag_896_ = 0;
struct lean_results_1 _res = {v_val_895_, v_tag_896_};
return _res;
}
else
{
lean_object* v___x_897_; 
lean_dec(v_lawfulOrderLTInst_x3f_894_);
v___x_897_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_897_, v_a_887_, v_a_888_, v_a_889_, v_a_890_);
}
}
else
{
uint8_t v_tag_900_; 
v_tag_900_ = 1;
struct lean_results_1 _res = {v___y_892_, v_tag_900_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst___boxed(lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_){
_start:
{
lean_object* v_res_913_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getLawfulOrderLTInst(v_a_901_, v_a_902_, v_a_903_, v_a_904_, v_a_905_, v_a_906_, v_a_907_, v_a_908_, v_a_909_, v_a_910_, v_a_911_);
v_res_913_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_913_, 0, _res.v0);
}
lean_dec(v_a_911_);
lean_dec_ref(v_a_910_);
lean_dec(v_a_909_);
lean_dec_ref(v_a_908_);
lean_dec(v_a_907_);
lean_dec_ref(v_a_906_);
lean_dec(v_a_905_);
lean_dec_ref(v_a_904_);
lean_dec(v_a_903_);
lean_dec(v_a_902_);
lean_dec(v_a_901_);
return v_res_913_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1(void){
_start:
{
lean_object* v___x_915_; lean_object* v___x_916_; 
v___x_915_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__0));
v___x_916_ = l_Lean_stringToMessageData(v___x_915_);
return v___x_916_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst(lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_, lean_object* v_a_923_, lean_object* v_a_924_, lean_object* v_a_925_, lean_object* v_a_926_, lean_object* v_a_927_){
_start:
{
lean_object* v___y_929_; uint8_t v___y_930_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_, v_a_922_, v_a_923_, v_a_924_, v_a_925_, v_a_926_, v_a_927_);
v___y_929_ = _res.v0;
v___y_930_ = _res.v1;
}
if (v___y_930_ == 0)
{
lean_object* v_isPreorderInst_x3f_931_; 
v_isPreorderInst_x3f_931_ = lean_ctor_get(v___y_929_, 8);
lean_inc(v_isPreorderInst_x3f_931_);
lean_dec(v___y_929_);
if (lean_obj_tag(v_isPreorderInst_x3f_931_) == 1)
{
lean_object* v_val_932_; uint8_t v_tag_933_; 
v_val_932_ = lean_ctor_get(v_isPreorderInst_x3f_931_, 0);
lean_inc(v_val_932_);
lean_dec_ref_known(v_isPreorderInst_x3f_931_, 1);
v_tag_933_ = 0;
struct lean_results_1 _res = {v_val_932_, v_tag_933_};
return _res;
}
else
{
lean_object* v___x_934_; 
lean_dec(v_isPreorderInst_x3f_931_);
v___x_934_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_934_, v_a_924_, v_a_925_, v_a_926_, v_a_927_);
}
}
else
{
uint8_t v_tag_937_; 
v_tag_937_ = 1;
struct lean_results_1 _res = {v___y_929_, v_tag_937_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst___boxed(lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_, lean_object* v_a_948_, lean_object* v_a_949_){
_start:
{
lean_object* v_res_950_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getIsPreorderInst(v_a_938_, v_a_939_, v_a_940_, v_a_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_, v_a_947_, v_a_948_);
v_res_950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_950_, 0, _res.v0);
}
lean_dec(v_a_948_);
lean_dec_ref(v_a_947_);
lean_dec(v_a_946_);
lean_dec_ref(v_a_945_);
lean_dec(v_a_944_);
lean_dec_ref(v_a_943_);
lean_dec(v_a_942_);
lean_dec_ref(v_a_941_);
lean_dec(v_a_940_);
lean_dec(v_a_939_);
lean_dec(v_a_938_);
return v_res_950_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1(void){
_start:
{
lean_object* v___x_952_; lean_object* v___x_953_; 
v___x_952_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__0));
v___x_953_ = l_Lean_stringToMessageData(v___x_952_);
return v___x_953_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst(lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_, lean_object* v_a_963_, lean_object* v_a_964_){
_start:
{
lean_object* v___y_966_; uint8_t v___y_967_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_954_, v_a_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_, v_a_960_, v_a_961_, v_a_962_, v_a_963_, v_a_964_);
v___y_966_ = _res.v0;
v___y_967_ = _res.v1;
}
if (v___y_967_ == 0)
{
lean_object* v_orderedAddInst_x3f_968_; 
v_orderedAddInst_x3f_968_ = lean_ctor_get(v___y_966_, 9);
lean_inc(v_orderedAddInst_x3f_968_);
lean_dec(v___y_966_);
if (lean_obj_tag(v_orderedAddInst_x3f_968_) == 1)
{
lean_object* v_val_969_; uint8_t v_tag_970_; 
v_val_969_ = lean_ctor_get(v_orderedAddInst_x3f_968_, 0);
lean_inc(v_val_969_);
lean_dec_ref_known(v_orderedAddInst_x3f_968_, 1);
v_tag_970_ = 0;
struct lean_results_1 _res = {v_val_969_, v_tag_970_};
return _res;
}
else
{
lean_object* v___x_971_; 
lean_dec(v_orderedAddInst_x3f_968_);
v___x_971_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_971_, v_a_961_, v_a_962_, v_a_963_, v_a_964_);
}
}
else
{
uint8_t v_tag_974_; 
v_tag_974_ = 1;
struct lean_results_1 _res = {v___y_966_, v_tag_974_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___boxed(lean_object* v_a_975_, lean_object* v_a_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_, lean_object* v_a_981_, lean_object* v_a_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_, lean_object* v_a_986_){
_start:
{
lean_object* v_res_987_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst(v_a_975_, v_a_976_, v_a_977_, v_a_978_, v_a_979_, v_a_980_, v_a_981_, v_a_982_, v_a_983_, v_a_984_, v_a_985_);
v_res_987_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_987_, 0, _res.v0);
}
lean_dec(v_a_985_);
lean_dec_ref(v_a_984_);
lean_dec(v_a_983_);
lean_dec_ref(v_a_982_);
lean_dec(v_a_981_);
lean_dec_ref(v_a_980_);
lean_dec(v_a_979_);
lean_dec_ref(v_a_978_);
lean_dec(v_a_977_);
lean_dec(v_a_976_);
lean_dec(v_a_975_);
return v_res_987_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd(lean_object* v_a_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_, lean_object* v_a_995_, lean_object* v_a_996_, lean_object* v_a_997_, lean_object* v_a_998_){
_start:
{
lean_object* v___y_1000_; uint8_t v___y_1001_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_988_, v_a_989_, v_a_990_, v_a_991_, v_a_992_, v_a_993_, v_a_994_, v_a_995_, v_a_996_, v_a_997_, v_a_998_);
v___y_1000_ = _res.v0;
v___y_1001_ = _res.v1;
}
if (v___y_1001_ == 0)
{
lean_object* v_orderedAddInst_x3f_1002_; 
v_orderedAddInst_x3f_1002_ = lean_ctor_get(v___y_1000_, 9);
lean_inc(v_orderedAddInst_x3f_1002_);
lean_dec(v___y_1000_);
if (!lean_is_scalar(v_orderedAddInst_x3f_1002_))
{
uint8_t v___x_1006_; uint8_t v_tag_1007_; lean_object* v___x_1008_; 
lean_dec_ref_known(v_orderedAddInst_x3f_1002_, 1);
v___x_1006_ = 1;
v_tag_1007_ = 0;
v___x_1008_ = lean_box(v___x_1006_);
struct lean_results_1 _res = {v___x_1008_, v_tag_1007_};
return _res;
}
else
{
uint8_t v___x_1003_; uint8_t v_tag_1004_; lean_object* v___x_1005_; 
v___x_1003_ = 0;
v_tag_1004_ = 0;
v___x_1005_ = lean_box(v___x_1003_);
struct lean_results_1 _res = {v___x_1005_, v_tag_1004_};
return _res;
}
}
else
{
uint8_t v_tag_1009_; 
v_tag_1009_ = 1;
struct lean_results_1 _res = {v___y_1000_, v_tag_1009_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd___boxed(lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_, lean_object* v_a_1013_, lean_object* v_a_1014_, lean_object* v_a_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_, lean_object* v_a_1021_){
_start:
{
lean_object* v_res_1022_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_isOrderedAdd(v_a_1010_, v_a_1011_, v_a_1012_, v_a_1013_, v_a_1014_, v_a_1015_, v_a_1016_, v_a_1017_, v_a_1018_, v_a_1019_, v_a_1020_);
v_res_1022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1022_, 0, _res.v0);
}
lean_dec(v_a_1020_);
lean_dec_ref(v_a_1019_);
lean_dec(v_a_1018_);
lean_dec_ref(v_a_1017_);
lean_dec(v_a_1016_);
lean_dec_ref(v_a_1015_);
lean_dec(v_a_1014_);
lean_dec_ref(v_a_1013_);
lean_dec(v_a_1012_);
lean_dec(v_a_1011_);
lean_dec(v_a_1010_);
return v_res_1022_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg___lam__0(lean_object* v_toPure_1023_, lean_object* v_inst_1024_, lean_object* v_inst_1025_, lean_object* v_____do__lift_1026_){
_start:
{
lean_object* v_ltFn_x3f_1027_; 
v_ltFn_x3f_1027_ = lean_ctor_get(v_____do__lift_1026_, 21);
lean_inc(v_ltFn_x3f_1027_);
lean_dec_ref(v_____do__lift_1026_);
if (lean_obj_tag(v_ltFn_x3f_1027_) == 1)
{
lean_object* v_val_1028_; lean_object* v___x_1029_; 
lean_dec_ref(v_inst_1025_);
lean_dec_ref(v_inst_1024_);
v_val_1028_ = lean_ctor_get(v_ltFn_x3f_1027_, 0);
lean_inc(v_val_1028_);
lean_dec_ref_known(v_ltFn_x3f_1027_, 1);
v___x_1029_ = lean_apply_2(v_toPure_1023_, lean_box(0), v_val_1028_);
return v___x_1029_;
}
else
{
lean_object* v___x_1030_; lean_object* v___x_1031_; 
lean_dec(v_ltFn_x3f_1027_);
lean_dec(v_toPure_1023_);
v___x_1030_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getOrderedAddInst___closed__1);
v___x_1031_ = l_Lean_throwError___redArg(v_inst_1024_, v_inst_1025_, v___x_1030_);
return v___x_1031_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg(lean_object* v_inst_1032_, lean_object* v_inst_1033_, lean_object* v_inst_1034_){
_start:
{
lean_object* v_toApplicative_1035_; lean_object* v_toBind_1036_; lean_object* v_toPure_1037_; lean_object* v___f_1038_; lean_object* v___x_1039_; 
v_toApplicative_1035_ = lean_ctor_get(v_inst_1032_, 0);
v_toBind_1036_ = lean_ctor_get(v_inst_1032_, 1);
lean_inc(v_toBind_1036_);
v_toPure_1037_ = lean_ctor_get(v_toApplicative_1035_, 1);
lean_inc(v_toPure_1037_);
v___f_1038_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1038_, 0, v_toPure_1037_);
lean_closure_set(v___f_1038_, 1, v_inst_1032_);
lean_closure_set(v___f_1038_, 2, v_inst_1033_);
v___x_1039_ = lean_apply_4(v_toBind_1036_, lean_box(0), lean_box(0), v_inst_1034_, v___f_1038_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLtFn(lean_object* v_m_1040_, lean_object* v_inst_1041_, lean_object* v_inst_1042_, lean_object* v_inst_1043_){
_start:
{
lean_object* v___x_1044_; 
v___x_1044_ = l_Lean_Meta_Grind_Arith_Linear_getLtFn___redArg(v_inst_1041_, v_inst_1042_, v_inst_1043_);
return v___x_1044_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_1046_; lean_object* v___x_1047_; 
v___x_1046_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__0));
v___x_1047_ = l_Lean_stringToMessageData(v___x_1046_);
return v___x_1047_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0(lean_object* v_toPure_1048_, lean_object* v_inst_1049_, lean_object* v_inst_1050_, lean_object* v_____do__lift_1051_){
_start:
{
lean_object* v_leFn_x3f_1052_; 
v_leFn_x3f_1052_ = lean_ctor_get(v_____do__lift_1051_, 20);
lean_inc(v_leFn_x3f_1052_);
lean_dec_ref(v_____do__lift_1051_);
if (lean_obj_tag(v_leFn_x3f_1052_) == 1)
{
lean_object* v_val_1053_; lean_object* v___x_1054_; 
lean_dec_ref(v_inst_1050_);
lean_dec_ref(v_inst_1049_);
v_val_1053_ = lean_ctor_get(v_leFn_x3f_1052_, 0);
lean_inc(v_val_1053_);
lean_dec_ref_known(v_leFn_x3f_1052_, 1);
v___x_1054_ = lean_apply_2(v_toPure_1048_, lean_box(0), v_val_1053_);
return v___x_1054_;
}
else
{
lean_object* v___x_1055_; lean_object* v___x_1056_; 
lean_dec(v_leFn_x3f_1052_);
lean_dec(v_toPure_1048_);
v___x_1055_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0___closed__1);
v___x_1056_ = l_Lean_throwError___redArg(v_inst_1049_, v_inst_1050_, v___x_1055_);
return v___x_1056_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg(lean_object* v_inst_1057_, lean_object* v_inst_1058_, lean_object* v_inst_1059_){
_start:
{
lean_object* v_toApplicative_1060_; lean_object* v_toBind_1061_; lean_object* v_toPure_1062_; lean_object* v___f_1063_; lean_object* v___x_1064_; 
v_toApplicative_1060_ = lean_ctor_get(v_inst_1057_, 0);
v_toBind_1061_ = lean_ctor_get(v_inst_1057_, 1);
lean_inc(v_toBind_1061_);
v_toPure_1062_ = lean_ctor_get(v_toApplicative_1060_, 1);
lean_inc(v_toPure_1062_);
v___f_1063_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg___lam__0), 4, 3);
lean_closure_set(v___f_1063_, 0, v_toPure_1062_);
lean_closure_set(v___f_1063_, 1, v_inst_1057_);
lean_closure_set(v___f_1063_, 2, v_inst_1058_);
v___x_1064_ = lean_apply_4(v_toBind_1061_, lean_box(0), lean_box(0), v_inst_1059_, v___f_1063_);
return v___x_1064_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getLeFn(lean_object* v_m_1065_, lean_object* v_inst_1066_, lean_object* v_inst_1067_, lean_object* v_inst_1068_){
_start:
{
lean_object* v___x_1069_; 
v___x_1069_ = l_Lean_Meta_Grind_Arith_Linear_getLeFn___redArg(v_inst_1066_, v_inst_1067_, v_inst_1068_);
return v___x_1069_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1(void){
_start:
{
lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1071_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__0));
v___x_1072_ = l_Lean_stringToMessageData(v___x_1071_);
return v___x_1072_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst(lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_){
_start:
{
lean_object* v___y_1085_; uint8_t v___y_1086_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1073_, v_a_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_);
v___y_1085_ = _res.v0;
v___y_1086_ = _res.v1;
}
if (v___y_1086_ == 0)
{
lean_object* v_isLinearInst_x3f_1087_; 
v_isLinearInst_x3f_1087_ = lean_ctor_get(v___y_1085_, 10);
lean_inc(v_isLinearInst_x3f_1087_);
lean_dec(v___y_1085_);
if (lean_obj_tag(v_isLinearInst_x3f_1087_) == 1)
{
lean_object* v_val_1088_; uint8_t v_tag_1089_; 
v_val_1088_ = lean_ctor_get(v_isLinearInst_x3f_1087_, 0);
lean_inc(v_val_1088_);
lean_dec_ref_known(v_isLinearInst_x3f_1087_, 1);
v_tag_1089_ = 0;
struct lean_results_1 _res = {v_val_1088_, v_tag_1089_};
return _res;
}
else
{
lean_object* v___x_1090_; 
lean_dec(v_isLinearInst_x3f_1087_);
v___x_1090_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1090_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_);
}
}
else
{
uint8_t v_tag_1093_; 
v_tag_1093_ = 1;
struct lean_results_1 _res = {v___y_1085_, v_tag_1093_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst___boxed(lean_object* v_a_1094_, lean_object* v_a_1095_, lean_object* v_a_1096_, lean_object* v_a_1097_, lean_object* v_a_1098_, lean_object* v_a_1099_, lean_object* v_a_1100_, lean_object* v_a_1101_, lean_object* v_a_1102_, lean_object* v_a_1103_, lean_object* v_a_1104_, lean_object* v_a_1105_){
_start:
{
lean_object* v_res_1106_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getIsLinearOrderInst(v_a_1094_, v_a_1095_, v_a_1096_, v_a_1097_, v_a_1098_, v_a_1099_, v_a_1100_, v_a_1101_, v_a_1102_, v_a_1103_, v_a_1104_);
v_res_1106_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1106_, 0, _res.v0);
}
lean_dec(v_a_1104_);
lean_dec_ref(v_a_1103_);
lean_dec(v_a_1102_);
lean_dec_ref(v_a_1101_);
lean_dec(v_a_1100_);
lean_dec_ref(v_a_1099_);
lean_dec(v_a_1098_);
lean_dec_ref(v_a_1097_);
lean_dec(v_a_1096_);
lean_dec(v_a_1095_);
lean_dec(v_a_1094_);
return v_res_1106_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1(void){
_start:
{
lean_object* v___x_1108_; lean_object* v___x_1109_; 
v___x_1108_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__0));
v___x_1109_ = l_Lean_stringToMessageData(v___x_1108_);
return v___x_1109_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getRingInst(lean_object* v_a_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_, lean_object* v_a_1118_, lean_object* v_a_1119_, lean_object* v_a_1120_){
_start:
{
lean_object* v___y_1122_; uint8_t v___y_1123_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1110_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_, v_a_1117_, v_a_1118_, v_a_1119_, v_a_1120_);
v___y_1122_ = _res.v0;
v___y_1123_ = _res.v1;
}
if (v___y_1123_ == 0)
{
lean_object* v_ringInst_x3f_1124_; 
v_ringInst_x3f_1124_ = lean_ctor_get(v___y_1122_, 12);
lean_inc(v_ringInst_x3f_1124_);
lean_dec(v___y_1122_);
if (lean_obj_tag(v_ringInst_x3f_1124_) == 1)
{
lean_object* v_val_1125_; uint8_t v_tag_1126_; 
v_val_1125_ = lean_ctor_get(v_ringInst_x3f_1124_, 0);
lean_inc(v_val_1125_);
lean_dec_ref_known(v_ringInst_x3f_1124_, 1);
v_tag_1126_ = 0;
struct lean_results_1 _res = {v_val_1125_, v_tag_1126_};
return _res;
}
else
{
lean_object* v___x_1127_; 
lean_dec(v_ringInst_x3f_1124_);
v___x_1127_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getRingInst___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1127_, v_a_1117_, v_a_1118_, v_a_1119_, v_a_1120_);
}
}
else
{
uint8_t v_tag_1130_; 
v_tag_1130_ = 1;
struct lean_results_1 _res = {v___y_1122_, v_tag_1130_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getRingInst___boxed(lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_, lean_object* v_a_1138_, lean_object* v_a_1139_, lean_object* v_a_1140_, lean_object* v_a_1141_, lean_object* v_a_1142_){
_start:
{
lean_object* v_res_1143_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getRingInst(v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_, v_a_1135_, v_a_1136_, v_a_1137_, v_a_1138_, v_a_1139_, v_a_1140_, v_a_1141_);
v_res_1143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1143_, 0, _res.v0);
}
lean_dec(v_a_1141_);
lean_dec_ref(v_a_1140_);
lean_dec(v_a_1139_);
lean_dec_ref(v_a_1138_);
lean_dec(v_a_1137_);
lean_dec_ref(v_a_1136_);
lean_dec(v_a_1135_);
lean_dec_ref(v_a_1134_);
lean_dec(v_a_1133_);
lean_dec(v_a_1132_);
lean_dec(v_a_1131_);
return v_res_1143_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1(void){
_start:
{
lean_object* v___x_1145_; lean_object* v___x_1146_; 
v___x_1145_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__0));
v___x_1146_ = l_Lean_stringToMessageData(v___x_1145_);
return v___x_1146_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getCommRingInst(lean_object* v_a_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_){
_start:
{
lean_object* v___y_1159_; uint8_t v___y_1160_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1147_, v_a_1148_, v_a_1149_, v_a_1150_, v_a_1151_, v_a_1152_, v_a_1153_, v_a_1154_, v_a_1155_, v_a_1156_, v_a_1157_);
v___y_1159_ = _res.v0;
v___y_1160_ = _res.v1;
}
if (v___y_1160_ == 0)
{
lean_object* v_commRingInst_x3f_1161_; 
v_commRingInst_x3f_1161_ = lean_ctor_get(v___y_1159_, 13);
lean_inc(v_commRingInst_x3f_1161_);
lean_dec(v___y_1159_);
if (lean_obj_tag(v_commRingInst_x3f_1161_) == 1)
{
lean_object* v_val_1162_; uint8_t v_tag_1163_; 
v_val_1162_ = lean_ctor_get(v_commRingInst_x3f_1161_, 0);
lean_inc(v_val_1162_);
lean_dec_ref_known(v_commRingInst_x3f_1161_, 1);
v_tag_1163_ = 0;
struct lean_results_1 _res = {v_val_1162_, v_tag_1163_};
return _res;
}
else
{
lean_object* v___x_1164_; 
lean_dec(v_commRingInst_x3f_1161_);
v___x_1164_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1164_, v_a_1154_, v_a_1155_, v_a_1156_, v_a_1157_);
}
}
else
{
uint8_t v_tag_1167_; 
v_tag_1167_ = 1;
struct lean_results_1 _res = {v___y_1159_, v_tag_1167_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getCommRingInst___boxed(lean_object* v_a_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_, lean_object* v_a_1176_, lean_object* v_a_1177_, lean_object* v_a_1178_, lean_object* v_a_1179_){
_start:
{
lean_object* v_res_1180_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getCommRingInst(v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_, v_a_1172_, v_a_1173_, v_a_1174_, v_a_1175_, v_a_1176_, v_a_1177_, v_a_1178_);
v_res_1180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1180_, 0, _res.v0);
}
lean_dec(v_a_1178_);
lean_dec_ref(v_a_1177_);
lean_dec(v_a_1176_);
lean_dec_ref(v_a_1175_);
lean_dec(v_a_1174_);
lean_dec_ref(v_a_1173_);
lean_dec(v_a_1172_);
lean_dec_ref(v_a_1171_);
lean_dec(v_a_1170_);
lean_dec(v_a_1169_);
lean_dec(v_a_1168_);
return v_res_1180_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1(void){
_start:
{
lean_object* v___x_1182_; lean_object* v___x_1183_; 
v___x_1182_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__0));
v___x_1183_ = l_Lean_stringToMessageData(v___x_1182_);
return v___x_1183_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst(lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_){
_start:
{
lean_object* v___y_1196_; uint8_t v___y_1197_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_);
v___y_1196_ = _res.v0;
v___y_1197_ = _res.v1;
}
if (v___y_1197_ == 0)
{
lean_object* v_orderedRingInst_x3f_1198_; 
v_orderedRingInst_x3f_1198_ = lean_ctor_get(v___y_1196_, 14);
lean_inc(v_orderedRingInst_x3f_1198_);
lean_dec(v___y_1196_);
if (lean_obj_tag(v_orderedRingInst_x3f_1198_) == 1)
{
lean_object* v_val_1199_; uint8_t v_tag_1200_; 
v_val_1199_ = lean_ctor_get(v_orderedRingInst_x3f_1198_, 0);
lean_inc(v_val_1199_);
lean_dec_ref_known(v_orderedRingInst_x3f_1198_, 1);
v_tag_1200_ = 0;
struct lean_results_1 _res = {v_val_1199_, v_tag_1200_};
return _res;
}
else
{
lean_object* v___x_1201_; 
lean_dec(v_orderedRingInst_x3f_1198_);
v___x_1201_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_1201_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_);
}
}
else
{
uint8_t v_tag_1204_; 
v_tag_1204_ = 1;
struct lean_results_1 _res = {v___y_1196_, v_tag_1204_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst___boxed(lean_object* v_a_1205_, lean_object* v_a_1206_, lean_object* v_a_1207_, lean_object* v_a_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_){
_start:
{
lean_object* v_res_1217_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getOrderedRingInst(v_a_1205_, v_a_1206_, v_a_1207_, v_a_1208_, v_a_1209_, v_a_1210_, v_a_1211_, v_a_1212_, v_a_1213_, v_a_1214_, v_a_1215_);
v_res_1217_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1217_, 0, _res.v0);
}
lean_dec(v_a_1215_);
lean_dec_ref(v_a_1214_);
lean_dec(v_a_1213_);
lean_dec_ref(v_a_1212_);
lean_dec(v_a_1211_);
lean_dec_ref(v_a_1210_);
lean_dec(v_a_1209_);
lean_dec_ref(v_a_1208_);
lean_dec(v_a_1207_);
lean_dec(v_a_1206_);
lean_dec(v_a_1205_);
return v_res_1217_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go_spec__0(lean_object* v_a_1218_){
_start:
{
lean_object* v___x_1219_; 
v___x_1219_ = l_Rat_ofInt(v_a_1218_);
return v___x_1219_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go(lean_object* v_a_1220_, lean_object* v_v_1221_, lean_object* v_a_1222_){
_start:
{
if (!lean_is_scalar(v_a_1222_))
{
lean_object* v_k_1224_; lean_object* v_v_1225_; lean_object* v_p_1226_; lean_object* v_size_1227_; uint8_t v___x_1228_; 
v_k_1224_ = lean_ctor_get(v_a_1222_, 0);
lean_inc(v_k_1224_);
v_v_1225_ = lean_ctor_get(v_a_1222_, 1);
lean_inc(v_v_1225_);
v_p_1226_ = lean_ctor_get(v_a_1222_, 2);
lean_inc(v_p_1226_);
lean_dec_ref_known(v_a_1222_, 3);
v_size_1227_ = lean_ctor_get(v_a_1220_, 2);
v___x_1228_ = lean_nat_dec_lt(v_v_1225_, v_size_1227_);
if (v___x_1228_ == 0)
{
lean_object* v___x_1229_; 
lean_dec(v_p_1226_);
lean_dec(v_v_1225_);
lean_dec(v_k_1224_);
lean_dec_ref(v_v_1221_);
v___x_1229_ = lean_box(0);
return v___x_1229_;
}
else
{
lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; 
v___x_1230_ = l_instInhabitedRat;
v___x_1231_ = l_Rat_ofInt(v_k_1224_);
v___x_1232_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1230_, v_a_1220_, v_v_1225_);
lean_dec(v_v_1225_);
v___x_1233_ = l_Rat_mul(v___x_1231_, v___x_1232_);
lean_dec_ref(v___x_1231_);
v___x_1234_ = l_Rat_add(v_v_1221_, v___x_1233_);
v_v_1221_ = v___x_1234_;
v_a_1222_ = v_p_1226_;
goto _start;
}
}
else
{
lean_object* v___x_1223_; 
v___x_1223_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1223_, 0, v_v_1221_);
return v___x_1223_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go___boxed(lean_object* v_a_1236_, lean_object* v_v_1237_, lean_object* v_a_1238_){
_start:
{
lean_object* v_res_1239_; 
v_res_1239_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go(v_a_1236_, v_v_1237_, v_a_1238_);
lean_dec_ref(v_a_1236_);
return v_res_1239_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Lean_Grind_Linarith_Poly_eval_x3f_spec__0(lean_object* v_a_1240_){
_start:
{
lean_object* v___x_1241_; lean_object* v___x_1242_; 
v___x_1241_ = lean_nat_to_int(v_a_1240_);
v___x_1242_ = l_Rat_ofInt(v___x_1241_);
return v___x_1242_;
}
}
static lean_object* _init_l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0(void){
_start:
{
lean_object* v___x_1243_; lean_object* v___x_1244_; 
v___x_1243_ = lean_unsigned_to_nat(0u);
v___x_1244_ = l_Nat_cast___at___00Lean_Grind_Linarith_Poly_eval_x3f_spec__0(v___x_1243_);
return v___x_1244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_Linarith_Poly_eval_x3f(lean_object* v_p_1245_, lean_object* v_a_1246_, lean_object* v_a_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_){
_start:
{
lean_object* v___y_1258_; uint8_t v___y_1259_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1246_, v_a_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_, v_a_1256_);
v___y_1258_ = _res.v0;
v___y_1259_ = _res.v1;
}
if (v___y_1259_ == 0)
{
lean_object* v_assignment_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; uint8_t v_tag_1263_; 
v_assignment_1260_ = lean_ctor_get(v___y_1258_, 35);
lean_inc_ref(v_assignment_1260_);
lean_dec(v___y_1258_);
v___x_1261_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0, &l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0_once, _init_l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0);
v___x_1262_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_eval_x3f_go(v_assignment_1260_, v___x_1261_, v_p_1245_);
lean_dec_ref(v_assignment_1260_);
v_tag_1263_ = 0;
struct lean_results_1 _res = {v___x_1262_, v_tag_1263_};
return _res;
}
else
{
uint8_t v_tag_1264_; 
lean_dec(v_p_1245_);
v_tag_1264_ = 1;
struct lean_results_1 _res = {v___y_1258_, v_tag_1264_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_eval_x3f___boxed(lean_object* v_p_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_, lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_){
_start:
{
lean_object* v_res_1278_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1265_, v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_, v_a_1270_, v_a_1271_, v_a_1272_, v_a_1273_, v_a_1274_, v_a_1275_, v_a_1276_);
v_res_1278_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1278_, 0, _res.v0);
}
lean_dec(v_a_1276_);
lean_dec_ref(v_a_1275_);
lean_dec(v_a_1274_);
lean_dec_ref(v_a_1273_);
lean_dec(v_a_1272_);
lean_dec_ref(v_a_1271_);
lean_dec(v_a_1270_);
lean_dec_ref(v_a_1269_);
lean_dec(v_a_1268_);
lean_dec(v_a_1267_);
lean_dec(v_a_1266_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Nat_cast___at___00Lean_Grind_Linarith_Poly_eval_x3f_spec__0_spec__0(lean_object* v_a_1279_){
_start:
{
lean_object* v___x_1280_; 
v___x_1280_ = lean_nat_to_int(v_a_1279_);
return v___x_1280_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied(lean_object* v_c_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_){
_start:
{
lean_object* v_p_1294_; uint8_t v_strict_1295_; lean_object* v___y_1296_; uint8_t v___y_1297_; 
v_p_1294_ = lean_ctor_get(v_c_1281_, 0);
lean_inc(v_p_1294_);
v_strict_1295_ = lean_ctor_get_uint8(v_c_1281_, sizeof(void*)*2);
lean_dec_ref(v_c_1281_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1294_, v_a_1282_, v_a_1283_, v_a_1284_, v_a_1285_, v_a_1286_, v_a_1287_, v_a_1288_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_);
v___y_1296_ = _res.v0;
v___y_1297_ = _res.v1;
}
if (v___y_1297_ == 0)
{
if (lean_obj_tag(v___y_1296_) == 1)
{
if (v_strict_1295_ == 0)
{
lean_object* v_val_1298_; lean_object* v___x_1299_; uint8_t v___x_1300_; uint8_t v___x_1301_; uint8_t v_tag_1302_; lean_object* v___x_1303_; 
v_val_1298_ = lean_ctor_get(v___y_1296_, 0);
lean_inc(v_val_1298_);
lean_dec_ref_known(v___y_1296_, 1);
v___x_1299_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0, &l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0_once, _init_l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0);
v___x_1300_ = l_Rat_instDecidableLe(v_val_1298_, v___x_1299_);
v___x_1301_ = l_Lean_Bool_toLBool(v___x_1300_);
v_tag_1302_ = 0;
v___x_1303_ = lean_box(v___x_1301_);
struct lean_results_1 _res = {v___x_1303_, v_tag_1302_};
return _res;
}
else
{
lean_object* v_val_1304_; lean_object* v___x_1305_; uint8_t v___x_1306_; uint8_t v___x_1307_; uint8_t v_tag_1308_; lean_object* v___x_1309_; 
v_val_1304_ = lean_ctor_get(v___y_1296_, 0);
lean_inc(v_val_1304_);
lean_dec_ref_known(v___y_1296_, 1);
v___x_1305_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0, &l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0_once, _init_l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0);
v___x_1306_ = l_Rat_blt(v_val_1304_, v___x_1305_);
v___x_1307_ = l_Lean_Bool_toLBool(v___x_1306_);
v_tag_1308_ = 0;
v___x_1309_ = lean_box(v___x_1307_);
struct lean_results_1 _res = {v___x_1309_, v_tag_1308_};
return _res;
}
}
else
{
uint8_t v___x_1310_; uint8_t v_tag_1311_; lean_object* v___x_1312_; 
lean_dec(v___y_1296_);
v___x_1310_ = 2;
v_tag_1311_ = 0;
v___x_1312_ = lean_box(v___x_1310_);
struct lean_results_1 _res = {v___x_1312_, v_tag_1311_};
return _res;
}
}
else
{
uint8_t v_tag_1313_; 
v_tag_1313_ = 1;
struct lean_results_1 _res = {v___y_1296_, v_tag_1313_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied___boxed(lean_object* v_c_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_, lean_object* v_a_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_, lean_object* v_a_1325_, lean_object* v_a_1326_){
_start:
{
lean_object* v_res_1327_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_IneqCnstr_satisfied(v_c_1314_, v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_, v_a_1320_, v_a_1321_, v_a_1322_, v_a_1323_, v_a_1324_, v_a_1325_);
v_res_1327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1327_, 0, _res.v0);
}
lean_dec(v_a_1325_);
lean_dec_ref(v_a_1324_);
lean_dec(v_a_1323_);
lean_dec_ref(v_a_1322_);
lean_dec(v_a_1321_);
lean_dec_ref(v_a_1320_);
lean_dec(v_a_1319_);
lean_dec_ref(v_a_1318_);
lean_dec(v_a_1317_);
lean_dec(v_a_1316_);
lean_dec(v_a_1315_);
return v_res_1327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied(lean_object* v_c_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_){
_start:
{
lean_object* v_p_1341_; lean_object* v___y_1342_; uint8_t v___y_1343_; 
v_p_1341_ = lean_ctor_get(v_c_1328_, 0);
lean_inc(v_p_1341_);
lean_dec_ref(v_c_1328_);
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_eval_x3f(v_p_1341_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_, v_a_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_);
v___y_1342_ = _res.v0;
v___y_1343_ = _res.v1;
}
if (v___y_1343_ == 0)
{
uint8_t v___y_1345_; 
if (lean_obj_tag(v___y_1342_) == 1)
{
lean_object* v_val_1349_; lean_object* v___x_1350_; uint8_t v___x_1351_; 
v_val_1349_ = lean_ctor_get(v___y_1342_, 0);
lean_inc(v_val_1349_);
lean_dec_ref_known(v___y_1342_, 1);
v___x_1350_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0, &l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0_once, _init_l_Lean_Grind_Linarith_Poly_eval_x3f___closed__0);
v___x_1351_ = l_instDecidableEqRat_decEq(v_val_1349_, v___x_1350_);
lean_dec(v_val_1349_);
if (v___x_1351_ == 0)
{
uint8_t v___x_1352_; 
v___x_1352_ = 1;
v___y_1345_ = v___x_1352_;
goto v___jp_1344_;
}
else
{
uint8_t v___x_1353_; 
v___x_1353_ = 0;
v___y_1345_ = v___x_1353_;
goto v___jp_1344_;
}
}
else
{
uint8_t v___x_1354_; uint8_t v_tag_1355_; lean_object* v___x_1356_; 
lean_dec(v___y_1342_);
v___x_1354_ = 2;
v_tag_1355_ = 0;
v___x_1356_ = lean_box(v___x_1354_);
struct lean_results_1 _res = {v___x_1356_, v_tag_1355_};
return _res;
}
v___jp_1344_:
{
uint8_t v___x_1346_; uint8_t v_tag_1347_; lean_object* v___x_1348_; 
v___x_1346_ = l_Lean_Bool_toLBool(v___y_1345_);
v_tag_1347_ = 0;
v___x_1348_ = lean_box(v___x_1346_);
struct lean_results_1 _res = {v___x_1348_, v_tag_1347_};
return _res;
}
}
else
{
uint8_t v_tag_1357_; 
v_tag_1357_ = 1;
struct lean_results_1 _res = {v___y_1342_, v_tag_1357_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied___boxed(lean_object* v_c_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_){
_start:
{
lean_object* v_res_1371_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_DiseqCnstr_satisfied(v_c_1358_, v_a_1359_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_);
v_res_1371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1371_, 0, _res.v0);
}
lean_dec(v_a_1369_);
lean_dec_ref(v_a_1368_);
lean_dec(v_a_1367_);
lean_dec_ref(v_a_1366_);
lean_dec(v_a_1365_);
lean_dec_ref(v_a_1364_);
lean_dec(v_a_1363_);
lean_dec_ref(v_a_1362_);
lean_dec(v_a_1361_);
lean_dec(v_a_1360_);
lean_dec(v_a_1359_);
return v_res_1371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0(lean_object* v_a_1372_, lean_object* v_x_1373_, lean_object* v_s_1374_){
_start:
{
lean_object* v_structs_1375_; lean_object* v_typeIdOf_1376_; lean_object* v_exprToStructId_1377_; lean_object* v_exprToStructIdEntries_1378_; lean_object* v_forbiddenNatModules_1379_; lean_object* v_natStructs_1380_; lean_object* v_natTypeIdOf_1381_; lean_object* v_exprToNatStructId_1382_; lean_object* v___x_1383_; uint8_t v___x_1384_; 
v_structs_1375_ = lean_ctor_get(v_s_1374_, 0);
v_typeIdOf_1376_ = lean_ctor_get(v_s_1374_, 1);
v_exprToStructId_1377_ = lean_ctor_get(v_s_1374_, 2);
v_exprToStructIdEntries_1378_ = lean_ctor_get(v_s_1374_, 3);
v_forbiddenNatModules_1379_ = lean_ctor_get(v_s_1374_, 4);
v_natStructs_1380_ = lean_ctor_get(v_s_1374_, 5);
v_natTypeIdOf_1381_ = lean_ctor_get(v_s_1374_, 6);
v_exprToNatStructId_1382_ = lean_ctor_get(v_s_1374_, 7);
v___x_1383_ = lean_array_get_size(v_structs_1375_);
v___x_1384_ = lean_nat_dec_lt(v_a_1372_, v___x_1383_);
if (v___x_1384_ == 0)
{
return v_s_1374_;
}
else
{
lean_object* v___x_1386_; uint8_t v_isShared_1387_; uint8_t v_isSharedCheck_1446_; 
lean_inc_ref(v_exprToNatStructId_1382_);
lean_inc_ref(v_natTypeIdOf_1381_);
lean_inc_ref(v_natStructs_1380_);
lean_inc_ref(v_forbiddenNatModules_1379_);
lean_inc_ref(v_exprToStructIdEntries_1378_);
lean_inc_ref(v_exprToStructId_1377_);
lean_inc_ref(v_typeIdOf_1376_);
lean_inc_ref(v_structs_1375_);
v_isSharedCheck_1446_ = !lean_is_exclusive(v_s_1374_);
if (v_isSharedCheck_1446_ == 0)
{
lean_object* v_unused_1447_; lean_object* v_unused_1448_; lean_object* v_unused_1449_; lean_object* v_unused_1450_; lean_object* v_unused_1451_; lean_object* v_unused_1452_; lean_object* v_unused_1453_; lean_object* v_unused_1454_; 
v_unused_1447_ = lean_ctor_get(v_s_1374_, 7);
lean_dec(v_unused_1447_);
v_unused_1448_ = lean_ctor_get(v_s_1374_, 6);
lean_dec(v_unused_1448_);
v_unused_1449_ = lean_ctor_get(v_s_1374_, 5);
lean_dec(v_unused_1449_);
v_unused_1450_ = lean_ctor_get(v_s_1374_, 4);
lean_dec(v_unused_1450_);
v_unused_1451_ = lean_ctor_get(v_s_1374_, 3);
lean_dec(v_unused_1451_);
v_unused_1452_ = lean_ctor_get(v_s_1374_, 2);
lean_dec(v_unused_1452_);
v_unused_1453_ = lean_ctor_get(v_s_1374_, 1);
lean_dec(v_unused_1453_);
v_unused_1454_ = lean_ctor_get(v_s_1374_, 0);
lean_dec(v_unused_1454_);
v___x_1386_ = v_s_1374_;
v_isShared_1387_ = v_isSharedCheck_1446_;
goto v_resetjp_1385_;
}
else
{
lean_dec(v_s_1374_);
v___x_1386_ = lean_box(0);
v_isShared_1387_ = v_isSharedCheck_1446_;
goto v_resetjp_1385_;
}
v_resetjp_1385_:
{
lean_object* v_v_1388_; lean_object* v_id_1389_; lean_object* v_ringId_x3f_1390_; lean_object* v_type_1391_; lean_object* v_u_1392_; lean_object* v_intModuleInst_1393_; lean_object* v_leInst_x3f_1394_; lean_object* v_ltInst_x3f_1395_; lean_object* v_lawfulOrderLTInst_x3f_1396_; lean_object* v_isPreorderInst_x3f_1397_; lean_object* v_orderedAddInst_x3f_1398_; lean_object* v_isLinearInst_x3f_1399_; lean_object* v_noNatDivInst_x3f_1400_; lean_object* v_ringInst_x3f_1401_; lean_object* v_commRingInst_x3f_1402_; lean_object* v_orderedRingInst_x3f_1403_; lean_object* v_fieldInst_x3f_1404_; lean_object* v_charInst_x3f_1405_; lean_object* v_zero_1406_; lean_object* v_ofNatZero_1407_; lean_object* v_one_x3f_1408_; lean_object* v_leFn_x3f_1409_; lean_object* v_ltFn_x3f_1410_; lean_object* v_addFn_1411_; lean_object* v_zsmulFn_1412_; lean_object* v_nsmulFn_1413_; lean_object* v_zsmulFn_x3f_1414_; lean_object* v_nsmulFn_x3f_1415_; lean_object* v_homomulFn_x3f_1416_; lean_object* v_subFn_1417_; lean_object* v_negFn_1418_; lean_object* v_vars_1419_; lean_object* v_varMap_1420_; lean_object* v_lowers_1421_; lean_object* v_uppers_1422_; lean_object* v_diseqs_1423_; lean_object* v_assignment_1424_; uint8_t v_caseSplits_1425_; lean_object* v_conflict_x3f_1426_; lean_object* v_diseqSplits_1427_; lean_object* v_elimEqs_1428_; lean_object* v_elimStack_1429_; lean_object* v_occurs_1430_; lean_object* v_ignored_1431_; lean_object* v___x_1433_; uint8_t v_isShared_1434_; uint8_t v_isSharedCheck_1445_; 
v_v_1388_ = lean_array_fget(v_structs_1375_, v_a_1372_);
v_id_1389_ = lean_ctor_get(v_v_1388_, 0);
v_ringId_x3f_1390_ = lean_ctor_get(v_v_1388_, 1);
v_type_1391_ = lean_ctor_get(v_v_1388_, 2);
v_u_1392_ = lean_ctor_get(v_v_1388_, 3);
v_intModuleInst_1393_ = lean_ctor_get(v_v_1388_, 4);
v_leInst_x3f_1394_ = lean_ctor_get(v_v_1388_, 5);
v_ltInst_x3f_1395_ = lean_ctor_get(v_v_1388_, 6);
v_lawfulOrderLTInst_x3f_1396_ = lean_ctor_get(v_v_1388_, 7);
v_isPreorderInst_x3f_1397_ = lean_ctor_get(v_v_1388_, 8);
v_orderedAddInst_x3f_1398_ = lean_ctor_get(v_v_1388_, 9);
v_isLinearInst_x3f_1399_ = lean_ctor_get(v_v_1388_, 10);
v_noNatDivInst_x3f_1400_ = lean_ctor_get(v_v_1388_, 11);
v_ringInst_x3f_1401_ = lean_ctor_get(v_v_1388_, 12);
v_commRingInst_x3f_1402_ = lean_ctor_get(v_v_1388_, 13);
v_orderedRingInst_x3f_1403_ = lean_ctor_get(v_v_1388_, 14);
v_fieldInst_x3f_1404_ = lean_ctor_get(v_v_1388_, 15);
v_charInst_x3f_1405_ = lean_ctor_get(v_v_1388_, 16);
v_zero_1406_ = lean_ctor_get(v_v_1388_, 17);
v_ofNatZero_1407_ = lean_ctor_get(v_v_1388_, 18);
v_one_x3f_1408_ = lean_ctor_get(v_v_1388_, 19);
v_leFn_x3f_1409_ = lean_ctor_get(v_v_1388_, 20);
v_ltFn_x3f_1410_ = lean_ctor_get(v_v_1388_, 21);
v_addFn_1411_ = lean_ctor_get(v_v_1388_, 22);
v_zsmulFn_1412_ = lean_ctor_get(v_v_1388_, 23);
v_nsmulFn_1413_ = lean_ctor_get(v_v_1388_, 24);
v_zsmulFn_x3f_1414_ = lean_ctor_get(v_v_1388_, 25);
v_nsmulFn_x3f_1415_ = lean_ctor_get(v_v_1388_, 26);
v_homomulFn_x3f_1416_ = lean_ctor_get(v_v_1388_, 27);
v_subFn_1417_ = lean_ctor_get(v_v_1388_, 28);
v_negFn_1418_ = lean_ctor_get(v_v_1388_, 29);
v_vars_1419_ = lean_ctor_get(v_v_1388_, 30);
v_varMap_1420_ = lean_ctor_get(v_v_1388_, 31);
v_lowers_1421_ = lean_ctor_get(v_v_1388_, 32);
v_uppers_1422_ = lean_ctor_get(v_v_1388_, 33);
v_diseqs_1423_ = lean_ctor_get(v_v_1388_, 34);
v_assignment_1424_ = lean_ctor_get(v_v_1388_, 35);
v_caseSplits_1425_ = lean_ctor_get_uint8(v_v_1388_, sizeof(void*)*42);
v_conflict_x3f_1426_ = lean_ctor_get(v_v_1388_, 36);
v_diseqSplits_1427_ = lean_ctor_get(v_v_1388_, 37);
v_elimEqs_1428_ = lean_ctor_get(v_v_1388_, 38);
v_elimStack_1429_ = lean_ctor_get(v_v_1388_, 39);
v_occurs_1430_ = lean_ctor_get(v_v_1388_, 40);
v_ignored_1431_ = lean_ctor_get(v_v_1388_, 41);
v_isSharedCheck_1445_ = !lean_is_exclusive(v_v_1388_);
if (v_isSharedCheck_1445_ == 0)
{
v___x_1433_ = v_v_1388_;
v_isShared_1434_ = v_isSharedCheck_1445_;
goto v_resetjp_1432_;
}
else
{
lean_inc(v_ignored_1431_);
lean_inc(v_occurs_1430_);
lean_inc(v_elimStack_1429_);
lean_inc(v_elimEqs_1428_);
lean_inc(v_diseqSplits_1427_);
lean_inc(v_conflict_x3f_1426_);
lean_inc(v_assignment_1424_);
lean_inc(v_diseqs_1423_);
lean_inc(v_uppers_1422_);
lean_inc(v_lowers_1421_);
lean_inc(v_varMap_1420_);
lean_inc(v_vars_1419_);
lean_inc(v_negFn_1418_);
lean_inc(v_subFn_1417_);
lean_inc(v_homomulFn_x3f_1416_);
lean_inc(v_nsmulFn_x3f_1415_);
lean_inc(v_zsmulFn_x3f_1414_);
lean_inc(v_nsmulFn_1413_);
lean_inc(v_zsmulFn_1412_);
lean_inc(v_addFn_1411_);
lean_inc(v_ltFn_x3f_1410_);
lean_inc(v_leFn_x3f_1409_);
lean_inc(v_one_x3f_1408_);
lean_inc(v_ofNatZero_1407_);
lean_inc(v_zero_1406_);
lean_inc(v_charInst_x3f_1405_);
lean_inc(v_fieldInst_x3f_1404_);
lean_inc(v_orderedRingInst_x3f_1403_);
lean_inc(v_commRingInst_x3f_1402_);
lean_inc(v_ringInst_x3f_1401_);
lean_inc(v_noNatDivInst_x3f_1400_);
lean_inc(v_isLinearInst_x3f_1399_);
lean_inc(v_orderedAddInst_x3f_1398_);
lean_inc(v_isPreorderInst_x3f_1397_);
lean_inc(v_lawfulOrderLTInst_x3f_1396_);
lean_inc(v_ltInst_x3f_1395_);
lean_inc(v_leInst_x3f_1394_);
lean_inc(v_intModuleInst_1393_);
lean_inc(v_u_1392_);
lean_inc(v_type_1391_);
lean_inc(v_ringId_x3f_1390_);
lean_inc(v_id_1389_);
lean_dec(v_v_1388_);
v___x_1433_ = lean_box(0);
v_isShared_1434_ = v_isSharedCheck_1445_;
goto v_resetjp_1432_;
}
v_resetjp_1432_:
{
lean_object* v___x_1435_; lean_object* v_xs_x27_1436_; lean_object* v___x_1437_; lean_object* v___x_1439_; 
v___x_1435_ = lean_box(0);
v_xs_x27_1436_ = lean_array_fset(v_structs_1375_, v_a_1372_, v___x_1435_);
v___x_1437_ = l_Lean_Meta_Grind_Arith_shrink(v_assignment_1424_, v_x_1373_);
if (v_isShared_1434_ == 0)
{
lean_ctor_set(v___x_1433_, 35, v___x_1437_);
v___x_1439_ = v___x_1433_;
goto v_reusejp_1438_;
}
else
{
lean_object* v_reuseFailAlloc_1444_; 
v_reuseFailAlloc_1444_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_1444_, 0, v_id_1389_);
lean_ctor_set(v_reuseFailAlloc_1444_, 1, v_ringId_x3f_1390_);
lean_ctor_set(v_reuseFailAlloc_1444_, 2, v_type_1391_);
lean_ctor_set(v_reuseFailAlloc_1444_, 3, v_u_1392_);
lean_ctor_set(v_reuseFailAlloc_1444_, 4, v_intModuleInst_1393_);
lean_ctor_set(v_reuseFailAlloc_1444_, 5, v_leInst_x3f_1394_);
lean_ctor_set(v_reuseFailAlloc_1444_, 6, v_ltInst_x3f_1395_);
lean_ctor_set(v_reuseFailAlloc_1444_, 7, v_lawfulOrderLTInst_x3f_1396_);
lean_ctor_set(v_reuseFailAlloc_1444_, 8, v_isPreorderInst_x3f_1397_);
lean_ctor_set(v_reuseFailAlloc_1444_, 9, v_orderedAddInst_x3f_1398_);
lean_ctor_set(v_reuseFailAlloc_1444_, 10, v_isLinearInst_x3f_1399_);
lean_ctor_set(v_reuseFailAlloc_1444_, 11, v_noNatDivInst_x3f_1400_);
lean_ctor_set(v_reuseFailAlloc_1444_, 12, v_ringInst_x3f_1401_);
lean_ctor_set(v_reuseFailAlloc_1444_, 13, v_commRingInst_x3f_1402_);
lean_ctor_set(v_reuseFailAlloc_1444_, 14, v_orderedRingInst_x3f_1403_);
lean_ctor_set(v_reuseFailAlloc_1444_, 15, v_fieldInst_x3f_1404_);
lean_ctor_set(v_reuseFailAlloc_1444_, 16, v_charInst_x3f_1405_);
lean_ctor_set(v_reuseFailAlloc_1444_, 17, v_zero_1406_);
lean_ctor_set(v_reuseFailAlloc_1444_, 18, v_ofNatZero_1407_);
lean_ctor_set(v_reuseFailAlloc_1444_, 19, v_one_x3f_1408_);
lean_ctor_set(v_reuseFailAlloc_1444_, 20, v_leFn_x3f_1409_);
lean_ctor_set(v_reuseFailAlloc_1444_, 21, v_ltFn_x3f_1410_);
lean_ctor_set(v_reuseFailAlloc_1444_, 22, v_addFn_1411_);
lean_ctor_set(v_reuseFailAlloc_1444_, 23, v_zsmulFn_1412_);
lean_ctor_set(v_reuseFailAlloc_1444_, 24, v_nsmulFn_1413_);
lean_ctor_set(v_reuseFailAlloc_1444_, 25, v_zsmulFn_x3f_1414_);
lean_ctor_set(v_reuseFailAlloc_1444_, 26, v_nsmulFn_x3f_1415_);
lean_ctor_set(v_reuseFailAlloc_1444_, 27, v_homomulFn_x3f_1416_);
lean_ctor_set(v_reuseFailAlloc_1444_, 28, v_subFn_1417_);
lean_ctor_set(v_reuseFailAlloc_1444_, 29, v_negFn_1418_);
lean_ctor_set(v_reuseFailAlloc_1444_, 30, v_vars_1419_);
lean_ctor_set(v_reuseFailAlloc_1444_, 31, v_varMap_1420_);
lean_ctor_set(v_reuseFailAlloc_1444_, 32, v_lowers_1421_);
lean_ctor_set(v_reuseFailAlloc_1444_, 33, v_uppers_1422_);
lean_ctor_set(v_reuseFailAlloc_1444_, 34, v_diseqs_1423_);
lean_ctor_set(v_reuseFailAlloc_1444_, 35, v___x_1437_);
lean_ctor_set(v_reuseFailAlloc_1444_, 36, v_conflict_x3f_1426_);
lean_ctor_set(v_reuseFailAlloc_1444_, 37, v_diseqSplits_1427_);
lean_ctor_set(v_reuseFailAlloc_1444_, 38, v_elimEqs_1428_);
lean_ctor_set(v_reuseFailAlloc_1444_, 39, v_elimStack_1429_);
lean_ctor_set(v_reuseFailAlloc_1444_, 40, v_occurs_1430_);
lean_ctor_set(v_reuseFailAlloc_1444_, 41, v_ignored_1431_);
lean_ctor_set_uint8(v_reuseFailAlloc_1444_, sizeof(void*)*42, v_caseSplits_1425_);
v___x_1439_ = v_reuseFailAlloc_1444_;
goto v_reusejp_1438_;
}
v_reusejp_1438_:
{
lean_object* v___x_1440_; lean_object* v___x_1442_; 
v___x_1440_ = lean_array_fset(v_xs_x27_1436_, v_a_1372_, v___x_1439_);
if (v_isShared_1387_ == 0)
{
lean_ctor_set(v___x_1386_, 0, v___x_1440_);
v___x_1442_ = v___x_1386_;
goto v_reusejp_1441_;
}
else
{
lean_object* v_reuseFailAlloc_1443_; 
v_reuseFailAlloc_1443_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1443_, 0, v___x_1440_);
lean_ctor_set(v_reuseFailAlloc_1443_, 1, v_typeIdOf_1376_);
lean_ctor_set(v_reuseFailAlloc_1443_, 2, v_exprToStructId_1377_);
lean_ctor_set(v_reuseFailAlloc_1443_, 3, v_exprToStructIdEntries_1378_);
lean_ctor_set(v_reuseFailAlloc_1443_, 4, v_forbiddenNatModules_1379_);
lean_ctor_set(v_reuseFailAlloc_1443_, 5, v_natStructs_1380_);
lean_ctor_set(v_reuseFailAlloc_1443_, 6, v_natTypeIdOf_1381_);
lean_ctor_set(v_reuseFailAlloc_1443_, 7, v_exprToNatStructId_1382_);
v___x_1442_ = v_reuseFailAlloc_1443_;
goto v_reusejp_1441_;
}
v_reusejp_1441_:
{
return v___x_1442_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0___boxed(lean_object* v_a_1455_, lean_object* v_x_1456_, lean_object* v_s_1457_){
_start:
{
lean_object* v_res_1458_; 
v_res_1458_ = l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0(v_a_1455_, v_x_1456_, v_s_1457_);
lean_dec(v_x_1456_);
lean_dec(v_a_1455_);
return v_res_1458_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(lean_object* v_x_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_){
_start:
{
lean_object* v___f_1463_; lean_object* v___x_1464_; 
lean_inc(v_a_1460_);
v___f_1463_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1463_, 0, v_a_1460_);
lean_closure_set(v___f_1463_, 1, v_x_1459_);
v___x_1464_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1464_, v___f_1463_, v_a_1461_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg___boxed(lean_object* v_x_1467_, lean_object* v_a_1468_, lean_object* v_a_1469_, lean_object* v_a_1470_){
_start:
{
lean_object* v_res_1471_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(v_x_1467_, v_a_1468_, v_a_1469_);
v_res_1471_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1471_, 0, _res.v0);
}
lean_dec(v_a_1469_);
lean_dec(v_a_1468_);
return v_res_1471_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom(lean_object* v_x_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_, lean_object* v_a_1475_, lean_object* v_a_1476_, lean_object* v_a_1477_, lean_object* v_a_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_){
_start:
{
return l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___redArg(v_x_1472_, v_a_1473_, v_a_1474_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom___boxed(lean_object* v_x_1487_, lean_object* v_a_1488_, lean_object* v_a_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_){
_start:
{
lean_object* v_res_1500_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_resetAssignmentFrom(v_x_1487_, v_a_1488_, v_a_1489_, v_a_1490_, v_a_1491_, v_a_1492_, v_a_1493_, v_a_1494_, v_a_1495_, v_a_1496_, v_a_1497_, v_a_1498_);
v_res_1500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1500_, 0, _res.v0);
}
lean_dec(v_a_1498_);
lean_dec_ref(v_a_1497_);
lean_dec(v_a_1496_);
lean_dec_ref(v_a_1495_);
lean_dec(v_a_1494_);
lean_dec_ref(v_a_1493_);
lean_dec(v_a_1492_);
lean_dec_ref(v_a_1491_);
lean_dec(v_a_1490_);
lean_dec(v_a_1489_);
lean_dec(v_a_1488_);
return v_res_1500_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getVar(lean_object* v_x_1501_, lean_object* v_a_1502_, lean_object* v_a_1503_, lean_object* v_a_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_){
_start:
{
lean_object* v___x_1514_; lean_object* v___y_1515_; uint8_t v___y_1516_; 
v___x_1514_ = l_Lean_instInhabitedExpr;
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1502_, v_a_1503_, v_a_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_, v_a_1509_, v_a_1510_, v_a_1511_, v_a_1512_);
v___y_1515_ = _res.v0;
v___y_1516_ = _res.v1;
}
if (v___y_1516_ == 0)
{
lean_object* v_vars_1517_; lean_object* v_size_1518_; uint8_t v___x_1519_; 
v_vars_1517_ = lean_ctor_get(v___y_1515_, 30);
lean_inc_ref(v_vars_1517_);
lean_dec(v___y_1515_);
v_size_1518_ = lean_ctor_get(v_vars_1517_, 2);
v___x_1519_ = lean_nat_dec_lt(v_x_1501_, v_size_1518_);
if (v___x_1519_ == 0)
{
lean_object* v___x_1520_; uint8_t v_tag_1521_; 
lean_dec_ref(v_vars_1517_);
v___x_1520_ = l_outOfBounds___redArg(v___x_1514_);
v_tag_1521_ = 0;
struct lean_results_1 _res = {v___x_1520_, v_tag_1521_};
return _res;
}
else
{
lean_object* v___x_1522_; uint8_t v_tag_1523_; 
v___x_1522_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1514_, v_vars_1517_, v_x_1501_);
lean_dec_ref(v_vars_1517_);
v_tag_1523_ = 0;
struct lean_results_1 _res = {v___x_1522_, v_tag_1523_};
return _res;
}
}
else
{
uint8_t v_tag_1524_; 
v_tag_1524_ = 1;
struct lean_results_1 _res = {v___y_1515_, v_tag_1524_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getVar___boxed(lean_object* v_x_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_, lean_object* v_a_1535_, lean_object* v_a_1536_, lean_object* v_a_1537_){
_start:
{
lean_object* v_res_1538_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getVar(v_x_1525_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_, v_a_1532_, v_a_1533_, v_a_1534_, v_a_1535_, v_a_1536_);
v_res_1538_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1538_, 0, _res.v0);
}
lean_dec(v_a_1536_);
lean_dec_ref(v_a_1535_);
lean_dec(v_a_1534_);
lean_dec_ref(v_a_1533_);
lean_dec(v_a_1532_);
lean_dec_ref(v_a_1531_);
lean_dec(v_a_1530_);
lean_dec_ref(v_a_1529_);
lean_dec(v_a_1528_);
lean_dec(v_a_1527_);
lean_dec(v_a_1526_);
lean_dec(v_x_1525_);
return v_res_1538_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_inconsistent(lean_object* v_a_1539_, lean_object* v_a_1540_, lean_object* v_a_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_, lean_object* v_a_1549_){
_start:
{
lean_object* v___y_1551_; uint8_t v___y_1552_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_1540_);
v___y_1551_ = _res.v0;
v___y_1552_ = _res.v1;
}
if (v___y_1552_ == 0)
{
uint8_t v___x_1553_; 
v___x_1553_ = lean_unbox(v___y_1551_);
if (v___x_1553_ == 0)
{
lean_object* v___y_1554_; uint8_t v___y_1555_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1539_, v_a_1540_, v_a_1541_, v_a_1542_, v_a_1543_, v_a_1544_, v_a_1545_, v_a_1546_, v_a_1547_, v_a_1548_, v_a_1549_);
v___y_1554_ = _res.v0;
v___y_1555_ = _res.v1;
}
if (v___y_1555_ == 0)
{
lean_object* v_conflict_x3f_1556_; 
v_conflict_x3f_1556_ = lean_ctor_get(v___y_1554_, 36);
lean_inc(v_conflict_x3f_1556_);
lean_dec(v___y_1554_);
if (!lean_is_scalar(v_conflict_x3f_1556_))
{
uint8_t v___x_1558_; uint8_t v_tag_1559_; lean_object* v___x_1560_; 
lean_dec_ref_known(v_conflict_x3f_1556_, 1);
lean_dec(v___y_1551_);
v___x_1558_ = 1;
v_tag_1559_ = 0;
v___x_1560_ = lean_box(v___x_1558_);
struct lean_results_1 _res = {v___x_1560_, v_tag_1559_};
return _res;
}
else
{
uint8_t v_tag_1557_; 
v_tag_1557_ = 0;
struct lean_results_1 _res = {v___y_1551_, v_tag_1557_};
return _res;
}
}
else
{
uint8_t v_tag_1561_; 
lean_dec(v___y_1551_);
v_tag_1561_ = 1;
struct lean_results_1 _res = {v___y_1554_, v_tag_1561_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1551_, v___y_1552_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1551_, v___y_1552_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_inconsistent___boxed(lean_object* v_a_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_, lean_object* v_a_1565_, lean_object* v_a_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_, lean_object* v_a_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_){
_start:
{
lean_object* v_res_1574_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_inconsistent(v_a_1562_, v_a_1563_, v_a_1564_, v_a_1565_, v_a_1566_, v_a_1567_, v_a_1568_, v_a_1569_, v_a_1570_, v_a_1571_, v_a_1572_);
v_res_1574_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1574_, 0, _res.v0);
}
lean_dec(v_a_1572_);
lean_dec_ref(v_a_1571_);
lean_dec(v_a_1570_);
lean_dec_ref(v_a_1569_);
lean_dec(v_a_1568_);
lean_dec_ref(v_a_1567_);
lean_dec(v_a_1566_);
lean_dec_ref(v_a_1565_);
lean_dec(v_a_1564_);
lean_dec(v_a_1563_);
lean_dec(v_a_1562_);
return v_res_1574_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_eliminated(lean_object* v_x_1575_, lean_object* v_a_1576_, lean_object* v_a_1577_, lean_object* v_a_1578_, lean_object* v_a_1579_, lean_object* v_a_1580_, lean_object* v_a_1581_, lean_object* v_a_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_){
_start:
{
lean_object* v___x_1588_; lean_object* v___y_1589_; uint8_t v___y_1590_; 
v___x_1588_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1576_, v_a_1577_, v_a_1578_, v_a_1579_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_, v_a_1585_, v_a_1586_);
v___y_1589_ = _res.v0;
v___y_1590_ = _res.v1;
}
if (v___y_1590_ == 0)
{
lean_object* v___y_1592_; lean_object* v_elimEqs_1599_; lean_object* v_size_1600_; uint8_t v___x_1601_; 
v_elimEqs_1599_ = lean_ctor_get(v___y_1589_, 38);
lean_inc_ref(v_elimEqs_1599_);
lean_dec(v___y_1589_);
v_size_1600_ = lean_ctor_get(v_elimEqs_1599_, 2);
v___x_1601_ = lean_nat_dec_lt(v_x_1575_, v_size_1600_);
if (v___x_1601_ == 0)
{
lean_object* v___x_1602_; 
lean_dec_ref(v_elimEqs_1599_);
v___x_1602_ = l_outOfBounds___redArg(v___x_1588_);
v___y_1592_ = v___x_1602_;
goto v___jp_1591_;
}
else
{
lean_object* v___x_1603_; 
v___x_1603_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1588_, v_elimEqs_1599_, v_x_1575_);
lean_dec_ref(v_elimEqs_1599_);
v___y_1592_ = v___x_1603_;
goto v___jp_1591_;
}
v___jp_1591_:
{
if (!lean_is_scalar(v___y_1592_))
{
uint8_t v___x_1596_; uint8_t v_tag_1597_; lean_object* v___x_1598_; 
lean_dec_ref_known(v___y_1592_, 1);
v___x_1596_ = 1;
v_tag_1597_ = 0;
v___x_1598_ = lean_box(v___x_1596_);
struct lean_results_1 _res = {v___x_1598_, v_tag_1597_};
return _res;
}
else
{
uint8_t v___x_1593_; uint8_t v_tag_1594_; lean_object* v___x_1595_; 
v___x_1593_ = 0;
v_tag_1594_ = 0;
v___x_1595_ = lean_box(v___x_1593_);
struct lean_results_1 _res = {v___x_1595_, v_tag_1594_};
return _res;
}
}
}
else
{
uint8_t v_tag_1604_; 
v_tag_1604_ = 1;
struct lean_results_1 _res = {v___y_1589_, v_tag_1604_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_eliminated___boxed(lean_object* v_x_1605_, lean_object* v_a_1606_, lean_object* v_a_1607_, lean_object* v_a_1608_, lean_object* v_a_1609_, lean_object* v_a_1610_, lean_object* v_a_1611_, lean_object* v_a_1612_, lean_object* v_a_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_){
_start:
{
lean_object* v_res_1618_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_eliminated(v_x_1605_, v_a_1606_, v_a_1607_, v_a_1608_, v_a_1609_, v_a_1610_, v_a_1611_, v_a_1612_, v_a_1613_, v_a_1614_, v_a_1615_, v_a_1616_);
v_res_1618_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1618_, 0, _res.v0);
}
lean_dec(v_a_1616_);
lean_dec_ref(v_a_1615_);
lean_dec(v_a_1614_);
lean_dec_ref(v_a_1613_);
lean_dec(v_a_1612_);
lean_dec_ref(v_a_1611_);
lean_dec(v_a_1610_);
lean_dec_ref(v_a_1609_);
lean_dec(v_a_1608_);
lean_dec(v_a_1607_);
lean_dec(v_a_1606_);
lean_dec(v_x_1605_);
return v_res_1618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getOccursOf(lean_object* v_x_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_){
_start:
{
lean_object* v___y_1632_; uint8_t v___y_1633_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_, v_a_1630_);
v___y_1632_ = _res.v0;
v___y_1633_ = _res.v1;
}
if (v___y_1633_ == 0)
{
lean_object* v_occurs_1634_; lean_object* v_size_1635_; lean_object* v___x_1636_; uint8_t v___x_1637_; 
v_occurs_1634_ = lean_ctor_get(v___y_1632_, 40);
lean_inc_ref(v_occurs_1634_);
lean_dec(v___y_1632_);
v_size_1635_ = lean_ctor_get(v_occurs_1634_, 2);
v___x_1636_ = lean_box(1);
v___x_1637_ = lean_nat_dec_lt(v_x_1619_, v_size_1635_);
if (v___x_1637_ == 0)
{
lean_object* v___x_1638_; uint8_t v_tag_1639_; 
lean_dec_ref(v_occurs_1634_);
v___x_1638_ = l_outOfBounds___redArg(v___x_1636_);
v_tag_1639_ = 0;
struct lean_results_1 _res = {v___x_1638_, v_tag_1639_};
return _res;
}
else
{
lean_object* v___x_1640_; uint8_t v_tag_1641_; 
v___x_1640_ = l_Lean_PersistentArray_get_x21___redArg(v___x_1636_, v_occurs_1634_, v_x_1619_);
lean_dec_ref(v_occurs_1634_);
v_tag_1641_ = 0;
struct lean_results_1 _res = {v___x_1640_, v_tag_1641_};
return _res;
}
}
else
{
uint8_t v_tag_1642_; 
v_tag_1642_ = 1;
struct lean_results_1 _res = {v___y_1632_, v_tag_1642_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getOccursOf___boxed(lean_object* v_x_1643_, lean_object* v_a_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_, lean_object* v_a_1651_, lean_object* v_a_1652_, lean_object* v_a_1653_, lean_object* v_a_1654_, lean_object* v_a_1655_){
_start:
{
lean_object* v_res_1656_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getOccursOf(v_x_1643_, v_a_1644_, v_a_1645_, v_a_1646_, v_a_1647_, v_a_1648_, v_a_1649_, v_a_1650_, v_a_1651_, v_a_1652_, v_a_1653_, v_a_1654_);
v_res_1656_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1656_, 0, _res.v0);
}
lean_dec(v_a_1654_);
lean_dec_ref(v_a_1653_);
lean_dec(v_a_1652_);
lean_dec_ref(v_a_1651_);
lean_dec(v_a_1650_);
lean_dec_ref(v_a_1649_);
lean_dec(v_a_1648_);
lean_dec_ref(v_a_1647_);
lean_dec(v_a_1646_);
lean_dec(v_a_1645_);
lean_dec(v_a_1644_);
lean_dec(v_x_1643_);
return v_res_1656_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(lean_object* v_k_1657_, lean_object* v_t_1658_){
_start:
{
if (!lean_is_scalar(v_t_1658_))
{
lean_object* v_k_1659_; lean_object* v_l_1660_; lean_object* v_r_1661_; uint8_t v___x_1662_; 
v_k_1659_ = lean_ctor_get(v_t_1658_, 1);
v_l_1660_ = lean_ctor_get(v_t_1658_, 3);
v_r_1661_ = lean_ctor_get(v_t_1658_, 4);
v___x_1662_ = lean_nat_dec_lt(v_k_1657_, v_k_1659_);
if (v___x_1662_ == 0)
{
uint8_t v___x_1663_; 
v___x_1663_ = lean_nat_dec_eq(v_k_1657_, v_k_1659_);
if (v___x_1663_ == 0)
{
v_t_1658_ = v_r_1661_;
goto _start;
}
else
{
return v___x_1663_;
}
}
else
{
v_t_1658_ = v_l_1660_;
goto _start;
}
}
else
{
uint8_t v___x_1666_; 
v___x_1666_ = 0;
return v___x_1666_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg___boxed(lean_object* v_k_1667_, lean_object* v_t_1668_){
_start:
{
uint8_t v_res_1669_; lean_object* v_r_1670_; 
v_res_1669_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(v_k_1667_, v_t_1668_);
lean_dec(v_t_1668_);
lean_dec(v_k_1667_);
v_r_1670_ = lean_box(v_res_1669_);
return v_r_1670_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(lean_object* v_k_1671_, lean_object* v_v_1672_, lean_object* v_t_1673_){
_start:
{
if (!lean_is_scalar(v_t_1673_))
{
lean_object* v_size_1674_; lean_object* v_k_1675_; lean_object* v_v_1676_; lean_object* v_l_1677_; lean_object* v_r_1678_; lean_object* v___x_1680_; uint8_t v_isShared_1681_; uint8_t v_isSharedCheck_1941_; 
v_size_1674_ = lean_ctor_get(v_t_1673_, 0);
v_k_1675_ = lean_ctor_get(v_t_1673_, 1);
v_v_1676_ = lean_ctor_get(v_t_1673_, 2);
v_l_1677_ = lean_ctor_get(v_t_1673_, 3);
v_r_1678_ = lean_ctor_get(v_t_1673_, 4);
v_isSharedCheck_1941_ = !lean_is_exclusive(v_t_1673_);
if (v_isSharedCheck_1941_ == 0)
{
v___x_1680_ = v_t_1673_;
v_isShared_1681_ = v_isSharedCheck_1941_;
goto v_resetjp_1679_;
}
else
{
lean_inc(v_r_1678_);
lean_inc(v_l_1677_);
lean_inc(v_v_1676_);
lean_inc(v_k_1675_);
lean_inc(v_size_1674_);
lean_dec(v_t_1673_);
v___x_1680_ = lean_box(0);
v_isShared_1681_ = v_isSharedCheck_1941_;
goto v_resetjp_1679_;
}
v_resetjp_1679_:
{
uint8_t v___x_1682_; 
v___x_1682_ = lean_nat_dec_lt(v_k_1671_, v_k_1675_);
if (v___x_1682_ == 0)
{
uint8_t v___x_1683_; 
v___x_1683_ = lean_nat_dec_eq(v_k_1671_, v_k_1675_);
if (v___x_1683_ == 0)
{
lean_object* v_impl_1684_; lean_object* v___x_1685_; 
lean_dec(v_size_1674_);
v_impl_1684_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(v_k_1671_, v_v_1672_, v_r_1678_);
v___x_1685_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_1677_))
{
lean_object* v_size_1686_; lean_object* v_size_1687_; lean_object* v_k_1688_; lean_object* v_v_1689_; lean_object* v_l_1690_; lean_object* v_r_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; uint8_t v___x_1694_; 
v_size_1686_ = lean_ctor_get(v_l_1677_, 0);
v_size_1687_ = lean_ctor_get(v_impl_1684_, 0);
v_k_1688_ = lean_ctor_get(v_impl_1684_, 1);
v_v_1689_ = lean_ctor_get(v_impl_1684_, 2);
v_l_1690_ = lean_ctor_get(v_impl_1684_, 3);
lean_inc(v_l_1690_);
v_r_1691_ = lean_ctor_get(v_impl_1684_, 4);
v___x_1692_ = lean_unsigned_to_nat(3u);
v___x_1693_ = lean_nat_mul(v___x_1692_, v_size_1686_);
v___x_1694_ = lean_nat_dec_lt(v___x_1693_, v_size_1687_);
lean_dec(v___x_1693_);
if (v___x_1694_ == 0)
{
lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1698_; 
lean_dec(v_l_1690_);
v___x_1695_ = lean_nat_add(v___x_1685_, v_size_1686_);
v___x_1696_ = lean_nat_add(v___x_1695_, v_size_1687_);
lean_dec(v___x_1695_);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 4, v_impl_1684_);
lean_ctor_set(v___x_1680_, 0, v___x_1696_);
v___x_1698_ = v___x_1680_;
goto v_reusejp_1697_;
}
else
{
lean_object* v_reuseFailAlloc_1699_; 
v_reuseFailAlloc_1699_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1699_, 0, v___x_1696_);
lean_ctor_set(v_reuseFailAlloc_1699_, 1, v_k_1675_);
lean_ctor_set(v_reuseFailAlloc_1699_, 2, v_v_1676_);
lean_ctor_set(v_reuseFailAlloc_1699_, 3, v_l_1677_);
lean_ctor_set(v_reuseFailAlloc_1699_, 4, v_impl_1684_);
v___x_1698_ = v_reuseFailAlloc_1699_;
goto v_reusejp_1697_;
}
v_reusejp_1697_:
{
return v___x_1698_;
}
}
else
{
lean_object* v___x_1701_; uint8_t v_isShared_1702_; uint8_t v_isSharedCheck_1754_; 
lean_inc(v_r_1691_);
lean_inc(v_v_1689_);
lean_inc(v_k_1688_);
lean_inc(v_size_1687_);
v_isSharedCheck_1754_ = !lean_is_exclusive(v_impl_1684_);
if (v_isSharedCheck_1754_ == 0)
{
lean_object* v_unused_1755_; lean_object* v_unused_1756_; lean_object* v_unused_1757_; lean_object* v_unused_1758_; lean_object* v_unused_1759_; 
v_unused_1755_ = lean_ctor_get(v_impl_1684_, 4);
lean_dec(v_unused_1755_);
v_unused_1756_ = lean_ctor_get(v_impl_1684_, 3);
lean_dec(v_unused_1756_);
v_unused_1757_ = lean_ctor_get(v_impl_1684_, 2);
lean_dec(v_unused_1757_);
v_unused_1758_ = lean_ctor_get(v_impl_1684_, 1);
lean_dec(v_unused_1758_);
v_unused_1759_ = lean_ctor_get(v_impl_1684_, 0);
lean_dec(v_unused_1759_);
v___x_1701_ = v_impl_1684_;
v_isShared_1702_ = v_isSharedCheck_1754_;
goto v_resetjp_1700_;
}
else
{
lean_dec(v_impl_1684_);
v___x_1701_ = lean_box(0);
v_isShared_1702_ = v_isSharedCheck_1754_;
goto v_resetjp_1700_;
}
v_resetjp_1700_:
{
lean_object* v_size_1703_; lean_object* v_k_1704_; lean_object* v_v_1705_; lean_object* v_l_1706_; lean_object* v_r_1707_; lean_object* v_size_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; uint8_t v___x_1711_; 
v_size_1703_ = lean_ctor_get(v_l_1690_, 0);
v_k_1704_ = lean_ctor_get(v_l_1690_, 1);
v_v_1705_ = lean_ctor_get(v_l_1690_, 2);
v_l_1706_ = lean_ctor_get(v_l_1690_, 3);
v_r_1707_ = lean_ctor_get(v_l_1690_, 4);
v_size_1708_ = lean_ctor_get(v_r_1691_, 0);
v___x_1709_ = lean_unsigned_to_nat(2u);
v___x_1710_ = lean_nat_mul(v___x_1709_, v_size_1708_);
v___x_1711_ = lean_nat_dec_lt(v_size_1703_, v___x_1710_);
lean_dec(v___x_1710_);
if (v___x_1711_ == 0)
{
lean_object* v___x_1713_; uint8_t v_isShared_1714_; uint8_t v_isSharedCheck_1739_; 
lean_inc(v_r_1707_);
lean_inc(v_l_1706_);
lean_inc(v_v_1705_);
lean_inc(v_k_1704_);
v_isSharedCheck_1739_ = !lean_is_exclusive(v_l_1690_);
if (v_isSharedCheck_1739_ == 0)
{
lean_object* v_unused_1740_; lean_object* v_unused_1741_; lean_object* v_unused_1742_; lean_object* v_unused_1743_; lean_object* v_unused_1744_; 
v_unused_1740_ = lean_ctor_get(v_l_1690_, 4);
lean_dec(v_unused_1740_);
v_unused_1741_ = lean_ctor_get(v_l_1690_, 3);
lean_dec(v_unused_1741_);
v_unused_1742_ = lean_ctor_get(v_l_1690_, 2);
lean_dec(v_unused_1742_);
v_unused_1743_ = lean_ctor_get(v_l_1690_, 1);
lean_dec(v_unused_1743_);
v_unused_1744_ = lean_ctor_get(v_l_1690_, 0);
lean_dec(v_unused_1744_);
v___x_1713_ = v_l_1690_;
v_isShared_1714_ = v_isSharedCheck_1739_;
goto v_resetjp_1712_;
}
else
{
lean_dec(v_l_1690_);
v___x_1713_ = lean_box(0);
v_isShared_1714_ = v_isSharedCheck_1739_;
goto v_resetjp_1712_;
}
v_resetjp_1712_:
{
lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___y_1718_; lean_object* v___y_1719_; lean_object* v___y_1720_; lean_object* v___y_1729_; 
v___x_1715_ = lean_nat_add(v___x_1685_, v_size_1686_);
v___x_1716_ = lean_nat_add(v___x_1715_, v_size_1687_);
lean_dec(v_size_1687_);
if (!lean_is_scalar(v_l_1706_))
{
lean_object* v_size_1737_; 
v_size_1737_ = lean_ctor_get(v_l_1706_, 0);
lean_inc(v_size_1737_);
v___y_1729_ = v_size_1737_;
goto v___jp_1728_;
}
else
{
lean_object* v___x_1738_; 
v___x_1738_ = lean_unsigned_to_nat(0u);
v___y_1729_ = v___x_1738_;
goto v___jp_1728_;
}
v___jp_1717_:
{
lean_object* v___x_1721_; lean_object* v___x_1723_; 
v___x_1721_ = lean_nat_add(v___y_1718_, v___y_1720_);
lean_dec(v___y_1720_);
lean_dec(v___y_1718_);
if (v_isShared_1714_ == 0)
{
lean_ctor_set(v___x_1713_, 4, v_r_1691_);
lean_ctor_set(v___x_1713_, 3, v_r_1707_);
lean_ctor_set(v___x_1713_, 2, v_v_1689_);
lean_ctor_set(v___x_1713_, 1, v_k_1688_);
lean_ctor_set(v___x_1713_, 0, v___x_1721_);
v___x_1723_ = v___x_1713_;
goto v_reusejp_1722_;
}
else
{
lean_object* v_reuseFailAlloc_1727_; 
v_reuseFailAlloc_1727_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1727_, 0, v___x_1721_);
lean_ctor_set(v_reuseFailAlloc_1727_, 1, v_k_1688_);
lean_ctor_set(v_reuseFailAlloc_1727_, 2, v_v_1689_);
lean_ctor_set(v_reuseFailAlloc_1727_, 3, v_r_1707_);
lean_ctor_set(v_reuseFailAlloc_1727_, 4, v_r_1691_);
v___x_1723_ = v_reuseFailAlloc_1727_;
goto v_reusejp_1722_;
}
v_reusejp_1722_:
{
lean_object* v___x_1725_; 
if (v_isShared_1702_ == 0)
{
lean_ctor_set(v___x_1701_, 4, v___x_1723_);
lean_ctor_set(v___x_1701_, 3, v___y_1719_);
lean_ctor_set(v___x_1701_, 2, v_v_1705_);
lean_ctor_set(v___x_1701_, 1, v_k_1704_);
lean_ctor_set(v___x_1701_, 0, v___x_1716_);
v___x_1725_ = v___x_1701_;
goto v_reusejp_1724_;
}
else
{
lean_object* v_reuseFailAlloc_1726_; 
v_reuseFailAlloc_1726_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1726_, 0, v___x_1716_);
lean_ctor_set(v_reuseFailAlloc_1726_, 1, v_k_1704_);
lean_ctor_set(v_reuseFailAlloc_1726_, 2, v_v_1705_);
lean_ctor_set(v_reuseFailAlloc_1726_, 3, v___y_1719_);
lean_ctor_set(v_reuseFailAlloc_1726_, 4, v___x_1723_);
v___x_1725_ = v_reuseFailAlloc_1726_;
goto v_reusejp_1724_;
}
v_reusejp_1724_:
{
return v___x_1725_;
}
}
}
v___jp_1728_:
{
lean_object* v___x_1730_; lean_object* v___x_1732_; 
v___x_1730_ = lean_nat_add(v___x_1715_, v___y_1729_);
lean_dec(v___y_1729_);
lean_dec(v___x_1715_);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 4, v_l_1706_);
lean_ctor_set(v___x_1680_, 0, v___x_1730_);
v___x_1732_ = v___x_1680_;
goto v_reusejp_1731_;
}
else
{
lean_object* v_reuseFailAlloc_1736_; 
v_reuseFailAlloc_1736_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1736_, 0, v___x_1730_);
lean_ctor_set(v_reuseFailAlloc_1736_, 1, v_k_1675_);
lean_ctor_set(v_reuseFailAlloc_1736_, 2, v_v_1676_);
lean_ctor_set(v_reuseFailAlloc_1736_, 3, v_l_1677_);
lean_ctor_set(v_reuseFailAlloc_1736_, 4, v_l_1706_);
v___x_1732_ = v_reuseFailAlloc_1736_;
goto v_reusejp_1731_;
}
v_reusejp_1731_:
{
lean_object* v___x_1733_; 
v___x_1733_ = lean_nat_add(v___x_1685_, v_size_1708_);
if (!lean_is_scalar(v_r_1707_))
{
lean_object* v_size_1734_; 
v_size_1734_ = lean_ctor_get(v_r_1707_, 0);
lean_inc(v_size_1734_);
v___y_1718_ = v___x_1733_;
v___y_1719_ = v___x_1732_;
v___y_1720_ = v_size_1734_;
goto v___jp_1717_;
}
else
{
lean_object* v___x_1735_; 
v___x_1735_ = lean_unsigned_to_nat(0u);
v___y_1718_ = v___x_1733_;
v___y_1719_ = v___x_1732_;
v___y_1720_ = v___x_1735_;
goto v___jp_1717_;
}
}
}
}
}
else
{
lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1749_; 
v___x_1745_ = lean_nat_add(v___x_1685_, v_size_1686_);
v___x_1746_ = lean_nat_add(v___x_1745_, v_size_1687_);
lean_dec(v_size_1687_);
v___x_1747_ = lean_nat_add(v___x_1745_, v_size_1703_);
lean_dec(v___x_1745_);
if (v_isShared_1702_ == 0)
{
lean_ctor_set(v___x_1701_, 4, v_l_1690_);
lean_ctor_set(v___x_1701_, 3, v_l_1677_);
lean_ctor_set(v___x_1701_, 2, v_v_1676_);
lean_ctor_set(v___x_1701_, 1, v_k_1675_);
lean_ctor_set(v___x_1701_, 0, v___x_1747_);
v___x_1749_ = v___x_1701_;
goto v_reusejp_1748_;
}
else
{
lean_object* v_reuseFailAlloc_1753_; 
v_reuseFailAlloc_1753_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1753_, 0, v___x_1747_);
lean_ctor_set(v_reuseFailAlloc_1753_, 1, v_k_1675_);
lean_ctor_set(v_reuseFailAlloc_1753_, 2, v_v_1676_);
lean_ctor_set(v_reuseFailAlloc_1753_, 3, v_l_1677_);
lean_ctor_set(v_reuseFailAlloc_1753_, 4, v_l_1690_);
v___x_1749_ = v_reuseFailAlloc_1753_;
goto v_reusejp_1748_;
}
v_reusejp_1748_:
{
lean_object* v___x_1751_; 
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 4, v_r_1691_);
lean_ctor_set(v___x_1680_, 3, v___x_1749_);
lean_ctor_set(v___x_1680_, 2, v_v_1689_);
lean_ctor_set(v___x_1680_, 1, v_k_1688_);
lean_ctor_set(v___x_1680_, 0, v___x_1746_);
v___x_1751_ = v___x_1680_;
goto v_reusejp_1750_;
}
else
{
lean_object* v_reuseFailAlloc_1752_; 
v_reuseFailAlloc_1752_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1752_, 0, v___x_1746_);
lean_ctor_set(v_reuseFailAlloc_1752_, 1, v_k_1688_);
lean_ctor_set(v_reuseFailAlloc_1752_, 2, v_v_1689_);
lean_ctor_set(v_reuseFailAlloc_1752_, 3, v___x_1749_);
lean_ctor_set(v_reuseFailAlloc_1752_, 4, v_r_1691_);
v___x_1751_ = v_reuseFailAlloc_1752_;
goto v_reusejp_1750_;
}
v_reusejp_1750_:
{
return v___x_1751_;
}
}
}
}
}
}
else
{
lean_object* v_l_1760_; 
v_l_1760_ = lean_ctor_get(v_impl_1684_, 3);
lean_inc(v_l_1760_);
if (!lean_is_scalar(v_l_1760_))
{
lean_object* v_r_1761_; lean_object* v_k_1762_; lean_object* v_v_1763_; lean_object* v___x_1765_; uint8_t v_isShared_1766_; uint8_t v_isSharedCheck_1786_; 
v_r_1761_ = lean_ctor_get(v_impl_1684_, 4);
v_k_1762_ = lean_ctor_get(v_impl_1684_, 1);
v_v_1763_ = lean_ctor_get(v_impl_1684_, 2);
v_isSharedCheck_1786_ = !lean_is_exclusive(v_impl_1684_);
if (v_isSharedCheck_1786_ == 0)
{
lean_object* v_unused_1787_; lean_object* v_unused_1788_; 
v_unused_1787_ = lean_ctor_get(v_impl_1684_, 3);
lean_dec(v_unused_1787_);
v_unused_1788_ = lean_ctor_get(v_impl_1684_, 0);
lean_dec(v_unused_1788_);
v___x_1765_ = v_impl_1684_;
v_isShared_1766_ = v_isSharedCheck_1786_;
goto v_resetjp_1764_;
}
else
{
lean_inc(v_r_1761_);
lean_inc(v_v_1763_);
lean_inc(v_k_1762_);
lean_dec(v_impl_1684_);
v___x_1765_ = lean_box(0);
v_isShared_1766_ = v_isSharedCheck_1786_;
goto v_resetjp_1764_;
}
v_resetjp_1764_:
{
lean_object* v_k_1767_; lean_object* v_v_1768_; lean_object* v___x_1770_; uint8_t v_isShared_1771_; uint8_t v_isSharedCheck_1782_; 
v_k_1767_ = lean_ctor_get(v_l_1760_, 1);
v_v_1768_ = lean_ctor_get(v_l_1760_, 2);
v_isSharedCheck_1782_ = !lean_is_exclusive(v_l_1760_);
if (v_isSharedCheck_1782_ == 0)
{
lean_object* v_unused_1783_; lean_object* v_unused_1784_; lean_object* v_unused_1785_; 
v_unused_1783_ = lean_ctor_get(v_l_1760_, 4);
lean_dec(v_unused_1783_);
v_unused_1784_ = lean_ctor_get(v_l_1760_, 3);
lean_dec(v_unused_1784_);
v_unused_1785_ = lean_ctor_get(v_l_1760_, 0);
lean_dec(v_unused_1785_);
v___x_1770_ = v_l_1760_;
v_isShared_1771_ = v_isSharedCheck_1782_;
goto v_resetjp_1769_;
}
else
{
lean_inc(v_v_1768_);
lean_inc(v_k_1767_);
lean_dec(v_l_1760_);
v___x_1770_ = lean_box(0);
v_isShared_1771_ = v_isSharedCheck_1782_;
goto v_resetjp_1769_;
}
v_resetjp_1769_:
{
lean_object* v___x_1772_; lean_object* v___x_1774_; 
v___x_1772_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_1761_, 2);
if (v_isShared_1771_ == 0)
{
lean_ctor_set(v___x_1770_, 4, v_r_1761_);
lean_ctor_set(v___x_1770_, 3, v_r_1761_);
lean_ctor_set(v___x_1770_, 2, v_v_1676_);
lean_ctor_set(v___x_1770_, 1, v_k_1675_);
lean_ctor_set(v___x_1770_, 0, v___x_1685_);
v___x_1774_ = v___x_1770_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1781_; 
v_reuseFailAlloc_1781_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1781_, 0, v___x_1685_);
lean_ctor_set(v_reuseFailAlloc_1781_, 1, v_k_1675_);
lean_ctor_set(v_reuseFailAlloc_1781_, 2, v_v_1676_);
lean_ctor_set(v_reuseFailAlloc_1781_, 3, v_r_1761_);
lean_ctor_set(v_reuseFailAlloc_1781_, 4, v_r_1761_);
v___x_1774_ = v_reuseFailAlloc_1781_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
lean_object* v___x_1776_; 
lean_inc(v_r_1761_);
if (v_isShared_1766_ == 0)
{
lean_ctor_set(v___x_1765_, 3, v_r_1761_);
lean_ctor_set(v___x_1765_, 0, v___x_1685_);
v___x_1776_ = v___x_1765_;
goto v_reusejp_1775_;
}
else
{
lean_object* v_reuseFailAlloc_1780_; 
v_reuseFailAlloc_1780_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1780_, 0, v___x_1685_);
lean_ctor_set(v_reuseFailAlloc_1780_, 1, v_k_1762_);
lean_ctor_set(v_reuseFailAlloc_1780_, 2, v_v_1763_);
lean_ctor_set(v_reuseFailAlloc_1780_, 3, v_r_1761_);
lean_ctor_set(v_reuseFailAlloc_1780_, 4, v_r_1761_);
v___x_1776_ = v_reuseFailAlloc_1780_;
goto v_reusejp_1775_;
}
v_reusejp_1775_:
{
lean_object* v___x_1778_; 
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 4, v___x_1776_);
lean_ctor_set(v___x_1680_, 3, v___x_1774_);
lean_ctor_set(v___x_1680_, 2, v_v_1768_);
lean_ctor_set(v___x_1680_, 1, v_k_1767_);
lean_ctor_set(v___x_1680_, 0, v___x_1772_);
v___x_1778_ = v___x_1680_;
goto v_reusejp_1777_;
}
else
{
lean_object* v_reuseFailAlloc_1779_; 
v_reuseFailAlloc_1779_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1779_, 0, v___x_1772_);
lean_ctor_set(v_reuseFailAlloc_1779_, 1, v_k_1767_);
lean_ctor_set(v_reuseFailAlloc_1779_, 2, v_v_1768_);
lean_ctor_set(v_reuseFailAlloc_1779_, 3, v___x_1774_);
lean_ctor_set(v_reuseFailAlloc_1779_, 4, v___x_1776_);
v___x_1778_ = v_reuseFailAlloc_1779_;
goto v_reusejp_1777_;
}
v_reusejp_1777_:
{
return v___x_1778_;
}
}
}
}
}
}
else
{
lean_object* v_r_1789_; 
v_r_1789_ = lean_ctor_get(v_impl_1684_, 4);
lean_inc(v_r_1789_);
if (!lean_is_scalar(v_r_1789_))
{
lean_object* v_k_1790_; lean_object* v_v_1791_; lean_object* v___x_1793_; uint8_t v_isShared_1794_; uint8_t v_isSharedCheck_1802_; 
v_k_1790_ = lean_ctor_get(v_impl_1684_, 1);
v_v_1791_ = lean_ctor_get(v_impl_1684_, 2);
v_isSharedCheck_1802_ = !lean_is_exclusive(v_impl_1684_);
if (v_isSharedCheck_1802_ == 0)
{
lean_object* v_unused_1803_; lean_object* v_unused_1804_; lean_object* v_unused_1805_; 
v_unused_1803_ = lean_ctor_get(v_impl_1684_, 4);
lean_dec(v_unused_1803_);
v_unused_1804_ = lean_ctor_get(v_impl_1684_, 3);
lean_dec(v_unused_1804_);
v_unused_1805_ = lean_ctor_get(v_impl_1684_, 0);
lean_dec(v_unused_1805_);
v___x_1793_ = v_impl_1684_;
v_isShared_1794_ = v_isSharedCheck_1802_;
goto v_resetjp_1792_;
}
else
{
lean_inc(v_v_1791_);
lean_inc(v_k_1790_);
lean_dec(v_impl_1684_);
v___x_1793_ = lean_box(0);
v_isShared_1794_ = v_isSharedCheck_1802_;
goto v_resetjp_1792_;
}
v_resetjp_1792_:
{
lean_object* v___x_1795_; lean_object* v___x_1797_; 
v___x_1795_ = lean_unsigned_to_nat(3u);
if (v_isShared_1794_ == 0)
{
lean_ctor_set(v___x_1793_, 4, v_l_1760_);
lean_ctor_set(v___x_1793_, 2, v_v_1676_);
lean_ctor_set(v___x_1793_, 1, v_k_1675_);
lean_ctor_set(v___x_1793_, 0, v___x_1685_);
v___x_1797_ = v___x_1793_;
goto v_reusejp_1796_;
}
else
{
lean_object* v_reuseFailAlloc_1801_; 
v_reuseFailAlloc_1801_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1801_, 0, v___x_1685_);
lean_ctor_set(v_reuseFailAlloc_1801_, 1, v_k_1675_);
lean_ctor_set(v_reuseFailAlloc_1801_, 2, v_v_1676_);
lean_ctor_set(v_reuseFailAlloc_1801_, 3, v_l_1760_);
lean_ctor_set(v_reuseFailAlloc_1801_, 4, v_l_1760_);
v___x_1797_ = v_reuseFailAlloc_1801_;
goto v_reusejp_1796_;
}
v_reusejp_1796_:
{
lean_object* v___x_1799_; 
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 4, v_r_1789_);
lean_ctor_set(v___x_1680_, 3, v___x_1797_);
lean_ctor_set(v___x_1680_, 2, v_v_1791_);
lean_ctor_set(v___x_1680_, 1, v_k_1790_);
lean_ctor_set(v___x_1680_, 0, v___x_1795_);
v___x_1799_ = v___x_1680_;
goto v_reusejp_1798_;
}
else
{
lean_object* v_reuseFailAlloc_1800_; 
v_reuseFailAlloc_1800_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1800_, 0, v___x_1795_);
lean_ctor_set(v_reuseFailAlloc_1800_, 1, v_k_1790_);
lean_ctor_set(v_reuseFailAlloc_1800_, 2, v_v_1791_);
lean_ctor_set(v_reuseFailAlloc_1800_, 3, v___x_1797_);
lean_ctor_set(v_reuseFailAlloc_1800_, 4, v_r_1789_);
v___x_1799_ = v_reuseFailAlloc_1800_;
goto v_reusejp_1798_;
}
v_reusejp_1798_:
{
return v___x_1799_;
}
}
}
}
else
{
lean_object* v___x_1806_; lean_object* v___x_1808_; 
v___x_1806_ = lean_unsigned_to_nat(2u);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 4, v_impl_1684_);
lean_ctor_set(v___x_1680_, 3, v_r_1789_);
lean_ctor_set(v___x_1680_, 0, v___x_1806_);
v___x_1808_ = v___x_1680_;
goto v_reusejp_1807_;
}
else
{
lean_object* v_reuseFailAlloc_1809_; 
v_reuseFailAlloc_1809_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1809_, 0, v___x_1806_);
lean_ctor_set(v_reuseFailAlloc_1809_, 1, v_k_1675_);
lean_ctor_set(v_reuseFailAlloc_1809_, 2, v_v_1676_);
lean_ctor_set(v_reuseFailAlloc_1809_, 3, v_r_1789_);
lean_ctor_set(v_reuseFailAlloc_1809_, 4, v_impl_1684_);
v___x_1808_ = v_reuseFailAlloc_1809_;
goto v_reusejp_1807_;
}
v_reusejp_1807_:
{
return v___x_1808_;
}
}
}
}
}
else
{
lean_object* v___x_1811_; 
lean_dec(v_v_1676_);
lean_dec(v_k_1675_);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 2, v_v_1672_);
lean_ctor_set(v___x_1680_, 1, v_k_1671_);
v___x_1811_ = v___x_1680_;
goto v_reusejp_1810_;
}
else
{
lean_object* v_reuseFailAlloc_1812_; 
v_reuseFailAlloc_1812_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1812_, 0, v_size_1674_);
lean_ctor_set(v_reuseFailAlloc_1812_, 1, v_k_1671_);
lean_ctor_set(v_reuseFailAlloc_1812_, 2, v_v_1672_);
lean_ctor_set(v_reuseFailAlloc_1812_, 3, v_l_1677_);
lean_ctor_set(v_reuseFailAlloc_1812_, 4, v_r_1678_);
v___x_1811_ = v_reuseFailAlloc_1812_;
goto v_reusejp_1810_;
}
v_reusejp_1810_:
{
return v___x_1811_;
}
}
}
else
{
lean_object* v_impl_1813_; lean_object* v___x_1814_; 
lean_dec(v_size_1674_);
v_impl_1813_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(v_k_1671_, v_v_1672_, v_l_1677_);
v___x_1814_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_1678_))
{
lean_object* v_size_1815_; lean_object* v_size_1816_; lean_object* v_k_1817_; lean_object* v_v_1818_; lean_object* v_l_1819_; lean_object* v_r_1820_; lean_object* v___x_1821_; lean_object* v___x_1822_; uint8_t v___x_1823_; 
v_size_1815_ = lean_ctor_get(v_r_1678_, 0);
v_size_1816_ = lean_ctor_get(v_impl_1813_, 0);
v_k_1817_ = lean_ctor_get(v_impl_1813_, 1);
v_v_1818_ = lean_ctor_get(v_impl_1813_, 2);
v_l_1819_ = lean_ctor_get(v_impl_1813_, 3);
v_r_1820_ = lean_ctor_get(v_impl_1813_, 4);
lean_inc(v_r_1820_);
v___x_1821_ = lean_unsigned_to_nat(3u);
v___x_1822_ = lean_nat_mul(v___x_1821_, v_size_1815_);
v___x_1823_ = lean_nat_dec_lt(v___x_1822_, v_size_1816_);
lean_dec(v___x_1822_);
if (v___x_1823_ == 0)
{
lean_object* v___x_1824_; lean_object* v___x_1825_; lean_object* v___x_1827_; 
lean_dec(v_r_1820_);
v___x_1824_ = lean_nat_add(v___x_1814_, v_size_1816_);
v___x_1825_ = lean_nat_add(v___x_1824_, v_size_1815_);
lean_dec(v___x_1824_);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 3, v_impl_1813_);
lean_ctor_set(v___x_1680_, 0, v___x_1825_);
v___x_1827_ = v___x_1680_;
goto v_reusejp_1826_;
}
else
{
lean_object* v_reuseFailAlloc_1828_; 
v_reuseFailAlloc_1828_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1828_, 0, v___x_1825_);
lean_ctor_set(v_reuseFailAlloc_1828_, 1, v_k_1675_);
lean_ctor_set(v_reuseFailAlloc_1828_, 2, v_v_1676_);
lean_ctor_set(v_reuseFailAlloc_1828_, 3, v_impl_1813_);
lean_ctor_set(v_reuseFailAlloc_1828_, 4, v_r_1678_);
v___x_1827_ = v_reuseFailAlloc_1828_;
goto v_reusejp_1826_;
}
v_reusejp_1826_:
{
return v___x_1827_;
}
}
else
{
lean_object* v___x_1830_; uint8_t v_isShared_1831_; uint8_t v_isSharedCheck_1885_; 
lean_inc(v_l_1819_);
lean_inc(v_v_1818_);
lean_inc(v_k_1817_);
lean_inc(v_size_1816_);
v_isSharedCheck_1885_ = !lean_is_exclusive(v_impl_1813_);
if (v_isSharedCheck_1885_ == 0)
{
lean_object* v_unused_1886_; lean_object* v_unused_1887_; lean_object* v_unused_1888_; lean_object* v_unused_1889_; lean_object* v_unused_1890_; 
v_unused_1886_ = lean_ctor_get(v_impl_1813_, 4);
lean_dec(v_unused_1886_);
v_unused_1887_ = lean_ctor_get(v_impl_1813_, 3);
lean_dec(v_unused_1887_);
v_unused_1888_ = lean_ctor_get(v_impl_1813_, 2);
lean_dec(v_unused_1888_);
v_unused_1889_ = lean_ctor_get(v_impl_1813_, 1);
lean_dec(v_unused_1889_);
v_unused_1890_ = lean_ctor_get(v_impl_1813_, 0);
lean_dec(v_unused_1890_);
v___x_1830_ = v_impl_1813_;
v_isShared_1831_ = v_isSharedCheck_1885_;
goto v_resetjp_1829_;
}
else
{
lean_dec(v_impl_1813_);
v___x_1830_ = lean_box(0);
v_isShared_1831_ = v_isSharedCheck_1885_;
goto v_resetjp_1829_;
}
v_resetjp_1829_:
{
lean_object* v_size_1832_; lean_object* v_size_1833_; lean_object* v_k_1834_; lean_object* v_v_1835_; lean_object* v_l_1836_; lean_object* v_r_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; uint8_t v___x_1840_; 
v_size_1832_ = lean_ctor_get(v_l_1819_, 0);
v_size_1833_ = lean_ctor_get(v_r_1820_, 0);
v_k_1834_ = lean_ctor_get(v_r_1820_, 1);
v_v_1835_ = lean_ctor_get(v_r_1820_, 2);
v_l_1836_ = lean_ctor_get(v_r_1820_, 3);
v_r_1837_ = lean_ctor_get(v_r_1820_, 4);
v___x_1838_ = lean_unsigned_to_nat(2u);
v___x_1839_ = lean_nat_mul(v___x_1838_, v_size_1832_);
v___x_1840_ = lean_nat_dec_lt(v_size_1833_, v___x_1839_);
lean_dec(v___x_1839_);
if (v___x_1840_ == 0)
{
lean_object* v___x_1842_; uint8_t v_isShared_1843_; uint8_t v_isSharedCheck_1869_; 
lean_inc(v_r_1837_);
lean_inc(v_l_1836_);
lean_inc(v_v_1835_);
lean_inc(v_k_1834_);
v_isSharedCheck_1869_ = !lean_is_exclusive(v_r_1820_);
if (v_isSharedCheck_1869_ == 0)
{
lean_object* v_unused_1870_; lean_object* v_unused_1871_; lean_object* v_unused_1872_; lean_object* v_unused_1873_; lean_object* v_unused_1874_; 
v_unused_1870_ = lean_ctor_get(v_r_1820_, 4);
lean_dec(v_unused_1870_);
v_unused_1871_ = lean_ctor_get(v_r_1820_, 3);
lean_dec(v_unused_1871_);
v_unused_1872_ = lean_ctor_get(v_r_1820_, 2);
lean_dec(v_unused_1872_);
v_unused_1873_ = lean_ctor_get(v_r_1820_, 1);
lean_dec(v_unused_1873_);
v_unused_1874_ = lean_ctor_get(v_r_1820_, 0);
lean_dec(v_unused_1874_);
v___x_1842_ = v_r_1820_;
v_isShared_1843_ = v_isSharedCheck_1869_;
goto v_resetjp_1841_;
}
else
{
lean_dec(v_r_1820_);
v___x_1842_ = lean_box(0);
v_isShared_1843_ = v_isSharedCheck_1869_;
goto v_resetjp_1841_;
}
v_resetjp_1841_:
{
lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___y_1847_; lean_object* v___y_1848_; lean_object* v___y_1849_; lean_object* v___x_1857_; lean_object* v___y_1859_; 
v___x_1844_ = lean_nat_add(v___x_1814_, v_size_1816_);
lean_dec(v_size_1816_);
v___x_1845_ = lean_nat_add(v___x_1844_, v_size_1815_);
lean_dec(v___x_1844_);
v___x_1857_ = lean_nat_add(v___x_1814_, v_size_1832_);
if (!lean_is_scalar(v_l_1836_))
{
lean_object* v_size_1867_; 
v_size_1867_ = lean_ctor_get(v_l_1836_, 0);
lean_inc(v_size_1867_);
v___y_1859_ = v_size_1867_;
goto v___jp_1858_;
}
else
{
lean_object* v___x_1868_; 
v___x_1868_ = lean_unsigned_to_nat(0u);
v___y_1859_ = v___x_1868_;
goto v___jp_1858_;
}
v___jp_1846_:
{
lean_object* v___x_1850_; lean_object* v___x_1852_; 
v___x_1850_ = lean_nat_add(v___y_1848_, v___y_1849_);
lean_dec(v___y_1849_);
lean_dec(v___y_1848_);
if (v_isShared_1843_ == 0)
{
lean_ctor_set(v___x_1842_, 4, v_r_1678_);
lean_ctor_set(v___x_1842_, 3, v_r_1837_);
lean_ctor_set(v___x_1842_, 2, v_v_1676_);
lean_ctor_set(v___x_1842_, 1, v_k_1675_);
lean_ctor_set(v___x_1842_, 0, v___x_1850_);
v___x_1852_ = v___x_1842_;
goto v_reusejp_1851_;
}
else
{
lean_object* v_reuseFailAlloc_1856_; 
v_reuseFailAlloc_1856_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1856_, 0, v___x_1850_);
lean_ctor_set(v_reuseFailAlloc_1856_, 1, v_k_1675_);
lean_ctor_set(v_reuseFailAlloc_1856_, 2, v_v_1676_);
lean_ctor_set(v_reuseFailAlloc_1856_, 3, v_r_1837_);
lean_ctor_set(v_reuseFailAlloc_1856_, 4, v_r_1678_);
v___x_1852_ = v_reuseFailAlloc_1856_;
goto v_reusejp_1851_;
}
v_reusejp_1851_:
{
lean_object* v___x_1854_; 
if (v_isShared_1831_ == 0)
{
lean_ctor_set(v___x_1830_, 4, v___x_1852_);
lean_ctor_set(v___x_1830_, 3, v___y_1847_);
lean_ctor_set(v___x_1830_, 2, v_v_1835_);
lean_ctor_set(v___x_1830_, 1, v_k_1834_);
lean_ctor_set(v___x_1830_, 0, v___x_1845_);
v___x_1854_ = v___x_1830_;
goto v_reusejp_1853_;
}
else
{
lean_object* v_reuseFailAlloc_1855_; 
v_reuseFailAlloc_1855_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1855_, 0, v___x_1845_);
lean_ctor_set(v_reuseFailAlloc_1855_, 1, v_k_1834_);
lean_ctor_set(v_reuseFailAlloc_1855_, 2, v_v_1835_);
lean_ctor_set(v_reuseFailAlloc_1855_, 3, v___y_1847_);
lean_ctor_set(v_reuseFailAlloc_1855_, 4, v___x_1852_);
v___x_1854_ = v_reuseFailAlloc_1855_;
goto v_reusejp_1853_;
}
v_reusejp_1853_:
{
return v___x_1854_;
}
}
}
v___jp_1858_:
{
lean_object* v___x_1860_; lean_object* v___x_1862_; 
v___x_1860_ = lean_nat_add(v___x_1857_, v___y_1859_);
lean_dec(v___y_1859_);
lean_dec(v___x_1857_);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 4, v_l_1836_);
lean_ctor_set(v___x_1680_, 3, v_l_1819_);
lean_ctor_set(v___x_1680_, 2, v_v_1818_);
lean_ctor_set(v___x_1680_, 1, v_k_1817_);
lean_ctor_set(v___x_1680_, 0, v___x_1860_);
v___x_1862_ = v___x_1680_;
goto v_reusejp_1861_;
}
else
{
lean_object* v_reuseFailAlloc_1866_; 
v_reuseFailAlloc_1866_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1866_, 0, v___x_1860_);
lean_ctor_set(v_reuseFailAlloc_1866_, 1, v_k_1817_);
lean_ctor_set(v_reuseFailAlloc_1866_, 2, v_v_1818_);
lean_ctor_set(v_reuseFailAlloc_1866_, 3, v_l_1819_);
lean_ctor_set(v_reuseFailAlloc_1866_, 4, v_l_1836_);
v___x_1862_ = v_reuseFailAlloc_1866_;
goto v_reusejp_1861_;
}
v_reusejp_1861_:
{
lean_object* v___x_1863_; 
v___x_1863_ = lean_nat_add(v___x_1814_, v_size_1815_);
if (!lean_is_scalar(v_r_1837_))
{
lean_object* v_size_1864_; 
v_size_1864_ = lean_ctor_get(v_r_1837_, 0);
lean_inc(v_size_1864_);
v___y_1847_ = v___x_1862_;
v___y_1848_ = v___x_1863_;
v___y_1849_ = v_size_1864_;
goto v___jp_1846_;
}
else
{
lean_object* v___x_1865_; 
v___x_1865_ = lean_unsigned_to_nat(0u);
v___y_1847_ = v___x_1862_;
v___y_1848_ = v___x_1863_;
v___y_1849_ = v___x_1865_;
goto v___jp_1846_;
}
}
}
}
}
else
{
lean_object* v___x_1875_; lean_object* v___x_1876_; lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1880_; 
v___x_1875_ = lean_nat_add(v___x_1814_, v_size_1816_);
lean_dec(v_size_1816_);
v___x_1876_ = lean_nat_add(v___x_1875_, v_size_1815_);
lean_dec(v___x_1875_);
v___x_1877_ = lean_nat_add(v___x_1814_, v_size_1815_);
v___x_1878_ = lean_nat_add(v___x_1877_, v_size_1833_);
lean_dec(v___x_1877_);
if (v_isShared_1831_ == 0)
{
lean_ctor_set(v___x_1830_, 4, v_r_1678_);
lean_ctor_set(v___x_1830_, 3, v_r_1820_);
lean_ctor_set(v___x_1830_, 2, v_v_1676_);
lean_ctor_set(v___x_1830_, 1, v_k_1675_);
lean_ctor_set(v___x_1830_, 0, v___x_1878_);
v___x_1880_ = v___x_1830_;
goto v_reusejp_1879_;
}
else
{
lean_object* v_reuseFailAlloc_1884_; 
v_reuseFailAlloc_1884_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1884_, 0, v___x_1878_);
lean_ctor_set(v_reuseFailAlloc_1884_, 1, v_k_1675_);
lean_ctor_set(v_reuseFailAlloc_1884_, 2, v_v_1676_);
lean_ctor_set(v_reuseFailAlloc_1884_, 3, v_r_1820_);
lean_ctor_set(v_reuseFailAlloc_1884_, 4, v_r_1678_);
v___x_1880_ = v_reuseFailAlloc_1884_;
goto v_reusejp_1879_;
}
v_reusejp_1879_:
{
lean_object* v___x_1882_; 
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 4, v___x_1880_);
lean_ctor_set(v___x_1680_, 3, v_l_1819_);
lean_ctor_set(v___x_1680_, 2, v_v_1818_);
lean_ctor_set(v___x_1680_, 1, v_k_1817_);
lean_ctor_set(v___x_1680_, 0, v___x_1876_);
v___x_1882_ = v___x_1680_;
goto v_reusejp_1881_;
}
else
{
lean_object* v_reuseFailAlloc_1883_; 
v_reuseFailAlloc_1883_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1883_, 0, v___x_1876_);
lean_ctor_set(v_reuseFailAlloc_1883_, 1, v_k_1817_);
lean_ctor_set(v_reuseFailAlloc_1883_, 2, v_v_1818_);
lean_ctor_set(v_reuseFailAlloc_1883_, 3, v_l_1819_);
lean_ctor_set(v_reuseFailAlloc_1883_, 4, v___x_1880_);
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
}
}
else
{
lean_object* v_l_1891_; 
v_l_1891_ = lean_ctor_get(v_impl_1813_, 3);
if (!lean_is_scalar(v_l_1891_))
{
lean_object* v_r_1892_; lean_object* v_k_1893_; lean_object* v_v_1894_; lean_object* v___x_1896_; uint8_t v_isShared_1897_; uint8_t v_isSharedCheck_1905_; 
lean_inc_ref(v_l_1891_);
v_r_1892_ = lean_ctor_get(v_impl_1813_, 4);
v_k_1893_ = lean_ctor_get(v_impl_1813_, 1);
v_v_1894_ = lean_ctor_get(v_impl_1813_, 2);
v_isSharedCheck_1905_ = !lean_is_exclusive(v_impl_1813_);
if (v_isSharedCheck_1905_ == 0)
{
lean_object* v_unused_1906_; lean_object* v_unused_1907_; 
v_unused_1906_ = lean_ctor_get(v_impl_1813_, 3);
lean_dec(v_unused_1906_);
v_unused_1907_ = lean_ctor_get(v_impl_1813_, 0);
lean_dec(v_unused_1907_);
v___x_1896_ = v_impl_1813_;
v_isShared_1897_ = v_isSharedCheck_1905_;
goto v_resetjp_1895_;
}
else
{
lean_inc(v_r_1892_);
lean_inc(v_v_1894_);
lean_inc(v_k_1893_);
lean_dec(v_impl_1813_);
v___x_1896_ = lean_box(0);
v_isShared_1897_ = v_isSharedCheck_1905_;
goto v_resetjp_1895_;
}
v_resetjp_1895_:
{
lean_object* v___x_1898_; lean_object* v___x_1900_; 
v___x_1898_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_1892_);
if (v_isShared_1897_ == 0)
{
lean_ctor_set(v___x_1896_, 3, v_r_1892_);
lean_ctor_set(v___x_1896_, 2, v_v_1676_);
lean_ctor_set(v___x_1896_, 1, v_k_1675_);
lean_ctor_set(v___x_1896_, 0, v___x_1814_);
v___x_1900_ = v___x_1896_;
goto v_reusejp_1899_;
}
else
{
lean_object* v_reuseFailAlloc_1904_; 
v_reuseFailAlloc_1904_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1904_, 0, v___x_1814_);
lean_ctor_set(v_reuseFailAlloc_1904_, 1, v_k_1675_);
lean_ctor_set(v_reuseFailAlloc_1904_, 2, v_v_1676_);
lean_ctor_set(v_reuseFailAlloc_1904_, 3, v_r_1892_);
lean_ctor_set(v_reuseFailAlloc_1904_, 4, v_r_1892_);
v___x_1900_ = v_reuseFailAlloc_1904_;
goto v_reusejp_1899_;
}
v_reusejp_1899_:
{
lean_object* v___x_1902_; 
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 4, v___x_1900_);
lean_ctor_set(v___x_1680_, 3, v_l_1891_);
lean_ctor_set(v___x_1680_, 2, v_v_1894_);
lean_ctor_set(v___x_1680_, 1, v_k_1893_);
lean_ctor_set(v___x_1680_, 0, v___x_1898_);
v___x_1902_ = v___x_1680_;
goto v_reusejp_1901_;
}
else
{
lean_object* v_reuseFailAlloc_1903_; 
v_reuseFailAlloc_1903_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1903_, 0, v___x_1898_);
lean_ctor_set(v_reuseFailAlloc_1903_, 1, v_k_1893_);
lean_ctor_set(v_reuseFailAlloc_1903_, 2, v_v_1894_);
lean_ctor_set(v_reuseFailAlloc_1903_, 3, v_l_1891_);
lean_ctor_set(v_reuseFailAlloc_1903_, 4, v___x_1900_);
v___x_1902_ = v_reuseFailAlloc_1903_;
goto v_reusejp_1901_;
}
v_reusejp_1901_:
{
return v___x_1902_;
}
}
}
}
else
{
lean_object* v_r_1908_; 
v_r_1908_ = lean_ctor_get(v_impl_1813_, 4);
lean_inc(v_r_1908_);
if (!lean_is_scalar(v_r_1908_))
{
lean_object* v_k_1909_; lean_object* v_v_1910_; lean_object* v___x_1912_; uint8_t v_isShared_1913_; uint8_t v_isSharedCheck_1933_; 
lean_inc(v_l_1891_);
v_k_1909_ = lean_ctor_get(v_impl_1813_, 1);
v_v_1910_ = lean_ctor_get(v_impl_1813_, 2);
v_isSharedCheck_1933_ = !lean_is_exclusive(v_impl_1813_);
if (v_isSharedCheck_1933_ == 0)
{
lean_object* v_unused_1934_; lean_object* v_unused_1935_; lean_object* v_unused_1936_; 
v_unused_1934_ = lean_ctor_get(v_impl_1813_, 4);
lean_dec(v_unused_1934_);
v_unused_1935_ = lean_ctor_get(v_impl_1813_, 3);
lean_dec(v_unused_1935_);
v_unused_1936_ = lean_ctor_get(v_impl_1813_, 0);
lean_dec(v_unused_1936_);
v___x_1912_ = v_impl_1813_;
v_isShared_1913_ = v_isSharedCheck_1933_;
goto v_resetjp_1911_;
}
else
{
lean_inc(v_v_1910_);
lean_inc(v_k_1909_);
lean_dec(v_impl_1813_);
v___x_1912_ = lean_box(0);
v_isShared_1913_ = v_isSharedCheck_1933_;
goto v_resetjp_1911_;
}
v_resetjp_1911_:
{
lean_object* v_k_1914_; lean_object* v_v_1915_; lean_object* v___x_1917_; uint8_t v_isShared_1918_; uint8_t v_isSharedCheck_1929_; 
v_k_1914_ = lean_ctor_get(v_r_1908_, 1);
v_v_1915_ = lean_ctor_get(v_r_1908_, 2);
v_isSharedCheck_1929_ = !lean_is_exclusive(v_r_1908_);
if (v_isSharedCheck_1929_ == 0)
{
lean_object* v_unused_1930_; lean_object* v_unused_1931_; lean_object* v_unused_1932_; 
v_unused_1930_ = lean_ctor_get(v_r_1908_, 4);
lean_dec(v_unused_1930_);
v_unused_1931_ = lean_ctor_get(v_r_1908_, 3);
lean_dec(v_unused_1931_);
v_unused_1932_ = lean_ctor_get(v_r_1908_, 0);
lean_dec(v_unused_1932_);
v___x_1917_ = v_r_1908_;
v_isShared_1918_ = v_isSharedCheck_1929_;
goto v_resetjp_1916_;
}
else
{
lean_inc(v_v_1915_);
lean_inc(v_k_1914_);
lean_dec(v_r_1908_);
v___x_1917_ = lean_box(0);
v_isShared_1918_ = v_isSharedCheck_1929_;
goto v_resetjp_1916_;
}
v_resetjp_1916_:
{
lean_object* v___x_1919_; lean_object* v___x_1921_; 
v___x_1919_ = lean_unsigned_to_nat(3u);
if (v_isShared_1918_ == 0)
{
lean_ctor_set(v___x_1917_, 4, v_l_1891_);
lean_ctor_set(v___x_1917_, 3, v_l_1891_);
lean_ctor_set(v___x_1917_, 2, v_v_1910_);
lean_ctor_set(v___x_1917_, 1, v_k_1909_);
lean_ctor_set(v___x_1917_, 0, v___x_1814_);
v___x_1921_ = v___x_1917_;
goto v_reusejp_1920_;
}
else
{
lean_object* v_reuseFailAlloc_1928_; 
v_reuseFailAlloc_1928_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1928_, 0, v___x_1814_);
lean_ctor_set(v_reuseFailAlloc_1928_, 1, v_k_1909_);
lean_ctor_set(v_reuseFailAlloc_1928_, 2, v_v_1910_);
lean_ctor_set(v_reuseFailAlloc_1928_, 3, v_l_1891_);
lean_ctor_set(v_reuseFailAlloc_1928_, 4, v_l_1891_);
v___x_1921_ = v_reuseFailAlloc_1928_;
goto v_reusejp_1920_;
}
v_reusejp_1920_:
{
lean_object* v___x_1923_; 
if (v_isShared_1913_ == 0)
{
lean_ctor_set(v___x_1912_, 4, v_l_1891_);
lean_ctor_set(v___x_1912_, 2, v_v_1676_);
lean_ctor_set(v___x_1912_, 1, v_k_1675_);
lean_ctor_set(v___x_1912_, 0, v___x_1814_);
v___x_1923_ = v___x_1912_;
goto v_reusejp_1922_;
}
else
{
lean_object* v_reuseFailAlloc_1927_; 
v_reuseFailAlloc_1927_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1927_, 0, v___x_1814_);
lean_ctor_set(v_reuseFailAlloc_1927_, 1, v_k_1675_);
lean_ctor_set(v_reuseFailAlloc_1927_, 2, v_v_1676_);
lean_ctor_set(v_reuseFailAlloc_1927_, 3, v_l_1891_);
lean_ctor_set(v_reuseFailAlloc_1927_, 4, v_l_1891_);
v___x_1923_ = v_reuseFailAlloc_1927_;
goto v_reusejp_1922_;
}
v_reusejp_1922_:
{
lean_object* v___x_1925_; 
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 4, v___x_1923_);
lean_ctor_set(v___x_1680_, 3, v___x_1921_);
lean_ctor_set(v___x_1680_, 2, v_v_1915_);
lean_ctor_set(v___x_1680_, 1, v_k_1914_);
lean_ctor_set(v___x_1680_, 0, v___x_1919_);
v___x_1925_ = v___x_1680_;
goto v_reusejp_1924_;
}
else
{
lean_object* v_reuseFailAlloc_1926_; 
v_reuseFailAlloc_1926_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1926_, 0, v___x_1919_);
lean_ctor_set(v_reuseFailAlloc_1926_, 1, v_k_1914_);
lean_ctor_set(v_reuseFailAlloc_1926_, 2, v_v_1915_);
lean_ctor_set(v_reuseFailAlloc_1926_, 3, v___x_1921_);
lean_ctor_set(v_reuseFailAlloc_1926_, 4, v___x_1923_);
v___x_1925_ = v_reuseFailAlloc_1926_;
goto v_reusejp_1924_;
}
v_reusejp_1924_:
{
return v___x_1925_;
}
}
}
}
}
}
else
{
lean_object* v___x_1937_; lean_object* v___x_1939_; 
v___x_1937_ = lean_unsigned_to_nat(2u);
if (v_isShared_1681_ == 0)
{
lean_ctor_set(v___x_1680_, 4, v_r_1908_);
lean_ctor_set(v___x_1680_, 3, v_impl_1813_);
lean_ctor_set(v___x_1680_, 0, v___x_1937_);
v___x_1939_ = v___x_1680_;
goto v_reusejp_1938_;
}
else
{
lean_object* v_reuseFailAlloc_1940_; 
v_reuseFailAlloc_1940_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1940_, 0, v___x_1937_);
lean_ctor_set(v_reuseFailAlloc_1940_, 1, v_k_1675_);
lean_ctor_set(v_reuseFailAlloc_1940_, 2, v_v_1676_);
lean_ctor_set(v_reuseFailAlloc_1940_, 3, v_impl_1813_);
lean_ctor_set(v_reuseFailAlloc_1940_, 4, v_r_1908_);
v___x_1939_ = v_reuseFailAlloc_1940_;
goto v_reusejp_1938_;
}
v_reusejp_1938_:
{
return v___x_1939_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1942_; lean_object* v___x_1943_; 
v___x_1942_ = lean_unsigned_to_nat(1u);
v___x_1943_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1943_, 0, v___x_1942_);
lean_ctor_set(v___x_1943_, 1, v_k_1671_);
lean_ctor_set(v___x_1943_, 2, v_v_1672_);
lean_ctor_set(v___x_1943_, 3, v_t_1673_);
lean_ctor_set(v___x_1943_, 4, v_t_1673_);
return v___x_1943_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2(lean_object* v_y_1944_, lean_object* v_x_1945_, size_t v_x_1946_, size_t v_x_1947_){
_start:
{
if (lean_ptr_tag(v_x_1945_) == 0)
{
lean_object* v_cs_1948_; size_t v_j_1949_; lean_object* v___x_1950_; lean_object* v___x_1951_; uint8_t v___x_1952_; 
v_cs_1948_ = lean_ctor_get(v_x_1945_, 0);
v_j_1949_ = lean_usize_shift_right(v_x_1946_, v_x_1947_);
v___x_1950_ = lean_usize_to_nat(v_j_1949_);
v___x_1951_ = lean_array_get_size(v_cs_1948_);
v___x_1952_ = lean_nat_dec_lt(v___x_1950_, v___x_1951_);
if (v___x_1952_ == 0)
{
lean_dec(v___x_1950_);
lean_dec(v_y_1944_);
return v_x_1945_;
}
else
{
lean_object* v___x_1954_; uint8_t v_isShared_1955_; uint8_t v_isSharedCheck_1971_; 
lean_inc_ref(v_cs_1948_);
v_isSharedCheck_1971_ = !lean_is_exclusive(v_x_1945_);
if (v_isSharedCheck_1971_ == 0)
{
lean_object* v_unused_1972_; 
v_unused_1972_ = lean_ctor_get(v_x_1945_, 0);
lean_dec(v_unused_1972_);
v___x_1954_ = v_x_1945_;
v_isShared_1955_ = v_isSharedCheck_1971_;
goto v_resetjp_1953_;
}
else
{
lean_dec(v_x_1945_);
v___x_1954_ = lean_box(0);
v_isShared_1955_ = v_isSharedCheck_1971_;
goto v_resetjp_1953_;
}
v_resetjp_1953_:
{
size_t v___x_1956_; size_t v___x_1957_; size_t v___x_1958_; size_t v_i_1959_; size_t v___x_1960_; size_t v_shift_1961_; lean_object* v_xs_1962_; lean_object* v_v_1963_; lean_object* v___x_1964_; lean_object* v_xs_x27_1965_; lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1969_; 
v___x_1956_ = ((size_t)1ULL);
v___x_1957_ = lean_usize_shift_left(v___x_1956_, v_x_1947_);
v___x_1958_ = lean_usize_sub(v___x_1957_, v___x_1956_);
v_i_1959_ = lean_usize_land(v_x_1946_, v___x_1958_);
v___x_1960_ = ((size_t)5ULL);
v_shift_1961_ = lean_usize_sub(v_x_1947_, v___x_1960_);
v_xs_1962_ = lean_ensure_exclusive_array(v_cs_1948_);
v_v_1963_ = lean_array_fget_borrowed(v_xs_1962_, v___x_1950_);
v___x_1964_ = lean_box(0);
v_xs_x27_1965_ = lean_array_fset_exclusive_no_dec(v_xs_1962_, v___x_1950_, v___x_1964_);
v___x_1966_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2(v_y_1944_, v_v_1963_, v_i_1959_, v_shift_1961_);
v___x_1967_ = lean_array_fset(v_xs_x27_1965_, v___x_1950_, v___x_1966_);
lean_dec(v___x_1950_);
if (v_isShared_1955_ == 0)
{
lean_ctor_set(v___x_1954_, 0, v___x_1967_);
v___x_1969_ = v___x_1954_;
goto v_reusejp_1968_;
}
else
{
lean_object* v_reuseFailAlloc_1970_; 
v_reuseFailAlloc_1970_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1970_, 0, v___x_1967_);
v___x_1969_ = v_reuseFailAlloc_1970_;
goto v_reusejp_1968_;
}
v_reusejp_1968_:
{
return v___x_1969_;
}
}
}
}
else
{
lean_object* v_vs_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; uint8_t v___x_1976_; 
v_vs_1973_ = lean_ctor_get(v_x_1945_, 0);
v___x_1974_ = lean_usize_to_nat(v_x_1946_);
v___x_1975_ = lean_array_get_size(v_vs_1973_);
v___x_1976_ = lean_nat_dec_lt(v___x_1974_, v___x_1975_);
if (v___x_1976_ == 0)
{
lean_dec(v___x_1974_);
lean_dec(v_y_1944_);
return v_x_1945_;
}
else
{
lean_object* v___x_1978_; uint8_t v_isShared_1979_; uint8_t v_isSharedCheck_1992_; 
lean_inc_ref(v_vs_1973_);
v_isSharedCheck_1992_ = !lean_is_exclusive(v_x_1945_);
if (v_isSharedCheck_1992_ == 0)
{
lean_object* v_unused_1993_; 
v_unused_1993_ = lean_ctor_get(v_x_1945_, 0);
lean_dec(v_unused_1993_);
v___x_1978_ = v_x_1945_;
v_isShared_1979_ = v_isSharedCheck_1992_;
goto v_resetjp_1977_;
}
else
{
lean_dec(v_x_1945_);
v___x_1978_ = lean_box(0);
v_isShared_1979_ = v_isSharedCheck_1992_;
goto v_resetjp_1977_;
}
v_resetjp_1977_:
{
lean_object* v_xs_1980_; lean_object* v_v_1981_; lean_object* v___x_1982_; lean_object* v_xs_x27_1983_; lean_object* v___y_1985_; uint8_t v___x_1990_; 
v_xs_1980_ = lean_ensure_exclusive_array(v_vs_1973_);
v_v_1981_ = lean_array_fget_borrowed(v_xs_1980_, v___x_1974_);
v___x_1982_ = lean_box(0);
v_xs_x27_1983_ = lean_array_fset_exclusive_no_dec(v_xs_1980_, v___x_1974_, v___x_1982_);
v___x_1990_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(v_y_1944_, v_v_1981_);
if (v___x_1990_ == 0)
{
lean_object* v___x_1991_; 
v___x_1991_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(v_y_1944_, v___x_1982_, v_v_1981_);
v___y_1985_ = v___x_1991_;
goto v___jp_1984_;
}
else
{
lean_dec(v_y_1944_);
v___y_1985_ = v_v_1981_;
goto v___jp_1984_;
}
v___jp_1984_:
{
lean_object* v___x_1986_; lean_object* v___x_1988_; 
v___x_1986_ = lean_array_fset(v_xs_x27_1983_, v___x_1974_, v___y_1985_);
lean_dec(v___x_1974_);
if (v_isShared_1979_ == 0)
{
lean_ctor_set(v___x_1978_, 0, v___x_1986_);
v___x_1988_ = v___x_1978_;
goto v_reusejp_1987_;
}
else
{
lean_object* v_reuseFailAlloc_1989_; 
v_reuseFailAlloc_1989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1989_, 0, v___x_1986_);
v___x_1988_ = v_reuseFailAlloc_1989_;
goto v_reusejp_1987_;
}
v_reusejp_1987_:
{
return v___x_1988_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2___boxed(lean_object* v_y_1994_, lean_object* v_x_1995_, lean_object* v_x_1996_, lean_object* v_x_1997_){
_start:
{
size_t v_x_4834__boxed_1998_; size_t v_x_4835__boxed_1999_; lean_object* v_res_2000_; 
v_x_4834__boxed_1998_ = lean_unbox_usize(v_x_1996_);
lean_dec(v_x_1996_);
v_x_4835__boxed_1999_ = lean_unbox_usize(v_x_1997_);
lean_dec(v_x_1997_);
v_res_2000_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2(v_y_1994_, v_x_1995_, v_x_4834__boxed_1998_, v_x_4835__boxed_1999_);
return v_res_2000_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2(lean_object* v_y_2001_, lean_object* v_t_2002_, lean_object* v_i_2003_){
_start:
{
lean_object* v_root_2004_; lean_object* v_tail_2005_; lean_object* v_size_2006_; size_t v_shift_2007_; lean_object* v_tailOff_2008_; lean_object* v___x_2010_; uint8_t v_isShared_2011_; uint8_t v_isSharedCheck_2036_; 
v_root_2004_ = lean_ctor_get(v_t_2002_, 0);
v_tail_2005_ = lean_ctor_get(v_t_2002_, 1);
v_size_2006_ = lean_ctor_get(v_t_2002_, 2);
v_shift_2007_ = lean_ctor_get_usize(v_t_2002_, 4);
v_tailOff_2008_ = lean_ctor_get(v_t_2002_, 3);
v_isSharedCheck_2036_ = !lean_is_exclusive(v_t_2002_);
if (v_isSharedCheck_2036_ == 0)
{
v___x_2010_ = v_t_2002_;
v_isShared_2011_ = v_isSharedCheck_2036_;
goto v_resetjp_2009_;
}
else
{
lean_inc(v_tailOff_2008_);
lean_inc(v_size_2006_);
lean_inc(v_tail_2005_);
lean_inc(v_root_2004_);
lean_dec(v_t_2002_);
v___x_2010_ = lean_box(0);
v_isShared_2011_ = v_isSharedCheck_2036_;
goto v_resetjp_2009_;
}
v_resetjp_2009_:
{
uint8_t v___x_2012_; 
v___x_2012_ = lean_nat_dec_le(v_tailOff_2008_, v_i_2003_);
if (v___x_2012_ == 0)
{
size_t v___x_2013_; lean_object* v___x_2014_; lean_object* v___x_2016_; 
v___x_2013_ = lean_usize_of_nat(v_i_2003_);
v___x_2014_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2_spec__2(v_y_2001_, v_root_2004_, v___x_2013_, v_shift_2007_);
if (v_isShared_2011_ == 0)
{
lean_ctor_set(v___x_2010_, 0, v___x_2014_);
v___x_2016_ = v___x_2010_;
goto v_reusejp_2015_;
}
else
{
lean_object* v_reuseFailAlloc_2017_; 
v_reuseFailAlloc_2017_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2017_, 0, v___x_2014_);
lean_ctor_set(v_reuseFailAlloc_2017_, 1, v_tail_2005_);
lean_ctor_set(v_reuseFailAlloc_2017_, 2, v_size_2006_);
lean_ctor_set(v_reuseFailAlloc_2017_, 3, v_tailOff_2008_);
lean_ctor_set_usize(v_reuseFailAlloc_2017_, 4, v_shift_2007_);
v___x_2016_ = v_reuseFailAlloc_2017_;
goto v_reusejp_2015_;
}
v_reusejp_2015_:
{
return v___x_2016_;
}
}
else
{
lean_object* v___x_2018_; lean_object* v___x_2019_; uint8_t v___x_2020_; 
v___x_2018_ = lean_nat_sub(v_i_2003_, v_tailOff_2008_);
v___x_2019_ = lean_array_get_size(v_tail_2005_);
v___x_2020_ = lean_nat_dec_lt(v___x_2018_, v___x_2019_);
if (v___x_2020_ == 0)
{
lean_object* v___x_2022_; 
lean_dec(v___x_2018_);
lean_dec(v_y_2001_);
if (v_isShared_2011_ == 0)
{
v___x_2022_ = v___x_2010_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2023_; 
v_reuseFailAlloc_2023_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2023_, 0, v_root_2004_);
lean_ctor_set(v_reuseFailAlloc_2023_, 1, v_tail_2005_);
lean_ctor_set(v_reuseFailAlloc_2023_, 2, v_size_2006_);
lean_ctor_set(v_reuseFailAlloc_2023_, 3, v_tailOff_2008_);
lean_ctor_set_usize(v_reuseFailAlloc_2023_, 4, v_shift_2007_);
v___x_2022_ = v_reuseFailAlloc_2023_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
return v___x_2022_;
}
}
else
{
lean_object* v_xs_2024_; lean_object* v_v_2025_; lean_object* v___x_2026_; lean_object* v_xs_x27_2027_; lean_object* v___y_2029_; uint8_t v___x_2034_; 
v_xs_2024_ = lean_ensure_exclusive_array(v_tail_2005_);
v_v_2025_ = lean_array_fget_borrowed(v_xs_2024_, v___x_2018_);
v___x_2026_ = lean_box(0);
v_xs_x27_2027_ = lean_array_fset_exclusive_no_dec(v_xs_2024_, v___x_2018_, v___x_2026_);
v___x_2034_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(v_y_2001_, v_v_2025_);
if (v___x_2034_ == 0)
{
lean_object* v___x_2035_; 
v___x_2035_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(v_y_2001_, v___x_2026_, v_v_2025_);
v___y_2029_ = v___x_2035_;
goto v___jp_2028_;
}
else
{
lean_dec(v_y_2001_);
v___y_2029_ = v_v_2025_;
goto v___jp_2028_;
}
v___jp_2028_:
{
lean_object* v___x_2030_; lean_object* v___x_2032_; 
v___x_2030_ = lean_array_fset(v_xs_x27_2027_, v___x_2018_, v___y_2029_);
lean_dec(v___x_2018_);
if (v_isShared_2011_ == 0)
{
lean_ctor_set(v___x_2010_, 1, v___x_2030_);
v___x_2032_ = v___x_2010_;
goto v_reusejp_2031_;
}
else
{
lean_object* v_reuseFailAlloc_2033_; 
v_reuseFailAlloc_2033_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_2033_, 0, v_root_2004_);
lean_ctor_set(v_reuseFailAlloc_2033_, 1, v___x_2030_);
lean_ctor_set(v_reuseFailAlloc_2033_, 2, v_size_2006_);
lean_ctor_set(v_reuseFailAlloc_2033_, 3, v_tailOff_2008_);
lean_ctor_set_usize(v_reuseFailAlloc_2033_, 4, v_shift_2007_);
v___x_2032_ = v_reuseFailAlloc_2033_;
goto v_reusejp_2031_;
}
v_reusejp_2031_:
{
return v___x_2032_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2___boxed(lean_object* v_y_2037_, lean_object* v_t_2038_, lean_object* v_i_2039_){
_start:
{
lean_object* v_res_2040_; 
v_res_2040_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2(v_y_2037_, v_t_2038_, v_i_2039_);
lean_dec(v_i_2039_);
return v_res_2040_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0(lean_object* v_a_2041_, lean_object* v_y_2042_, lean_object* v_x_2043_, lean_object* v_s_2044_){
_start:
{
lean_object* v_structs_2045_; lean_object* v_typeIdOf_2046_; lean_object* v_exprToStructId_2047_; lean_object* v_exprToStructIdEntries_2048_; lean_object* v_forbiddenNatModules_2049_; lean_object* v_natStructs_2050_; lean_object* v_natTypeIdOf_2051_; lean_object* v_exprToNatStructId_2052_; lean_object* v___x_2053_; uint8_t v___x_2054_; 
v_structs_2045_ = lean_ctor_get(v_s_2044_, 0);
v_typeIdOf_2046_ = lean_ctor_get(v_s_2044_, 1);
v_exprToStructId_2047_ = lean_ctor_get(v_s_2044_, 2);
v_exprToStructIdEntries_2048_ = lean_ctor_get(v_s_2044_, 3);
v_forbiddenNatModules_2049_ = lean_ctor_get(v_s_2044_, 4);
v_natStructs_2050_ = lean_ctor_get(v_s_2044_, 5);
v_natTypeIdOf_2051_ = lean_ctor_get(v_s_2044_, 6);
v_exprToNatStructId_2052_ = lean_ctor_get(v_s_2044_, 7);
v___x_2053_ = lean_array_get_size(v_structs_2045_);
v___x_2054_ = lean_nat_dec_lt(v_a_2041_, v___x_2053_);
if (v___x_2054_ == 0)
{
lean_dec(v_y_2042_);
return v_s_2044_;
}
else
{
lean_object* v___x_2056_; uint8_t v_isShared_2057_; uint8_t v_isSharedCheck_2116_; 
lean_inc_ref(v_exprToNatStructId_2052_);
lean_inc_ref(v_natTypeIdOf_2051_);
lean_inc_ref(v_natStructs_2050_);
lean_inc_ref(v_forbiddenNatModules_2049_);
lean_inc_ref(v_exprToStructIdEntries_2048_);
lean_inc_ref(v_exprToStructId_2047_);
lean_inc_ref(v_typeIdOf_2046_);
lean_inc_ref(v_structs_2045_);
v_isSharedCheck_2116_ = !lean_is_exclusive(v_s_2044_);
if (v_isSharedCheck_2116_ == 0)
{
lean_object* v_unused_2117_; lean_object* v_unused_2118_; lean_object* v_unused_2119_; lean_object* v_unused_2120_; lean_object* v_unused_2121_; lean_object* v_unused_2122_; lean_object* v_unused_2123_; lean_object* v_unused_2124_; 
v_unused_2117_ = lean_ctor_get(v_s_2044_, 7);
lean_dec(v_unused_2117_);
v_unused_2118_ = lean_ctor_get(v_s_2044_, 6);
lean_dec(v_unused_2118_);
v_unused_2119_ = lean_ctor_get(v_s_2044_, 5);
lean_dec(v_unused_2119_);
v_unused_2120_ = lean_ctor_get(v_s_2044_, 4);
lean_dec(v_unused_2120_);
v_unused_2121_ = lean_ctor_get(v_s_2044_, 3);
lean_dec(v_unused_2121_);
v_unused_2122_ = lean_ctor_get(v_s_2044_, 2);
lean_dec(v_unused_2122_);
v_unused_2123_ = lean_ctor_get(v_s_2044_, 1);
lean_dec(v_unused_2123_);
v_unused_2124_ = lean_ctor_get(v_s_2044_, 0);
lean_dec(v_unused_2124_);
v___x_2056_ = v_s_2044_;
v_isShared_2057_ = v_isSharedCheck_2116_;
goto v_resetjp_2055_;
}
else
{
lean_dec(v_s_2044_);
v___x_2056_ = lean_box(0);
v_isShared_2057_ = v_isSharedCheck_2116_;
goto v_resetjp_2055_;
}
v_resetjp_2055_:
{
lean_object* v_v_2058_; lean_object* v_id_2059_; lean_object* v_ringId_x3f_2060_; lean_object* v_type_2061_; lean_object* v_u_2062_; lean_object* v_intModuleInst_2063_; lean_object* v_leInst_x3f_2064_; lean_object* v_ltInst_x3f_2065_; lean_object* v_lawfulOrderLTInst_x3f_2066_; lean_object* v_isPreorderInst_x3f_2067_; lean_object* v_orderedAddInst_x3f_2068_; lean_object* v_isLinearInst_x3f_2069_; lean_object* v_noNatDivInst_x3f_2070_; lean_object* v_ringInst_x3f_2071_; lean_object* v_commRingInst_x3f_2072_; lean_object* v_orderedRingInst_x3f_2073_; lean_object* v_fieldInst_x3f_2074_; lean_object* v_charInst_x3f_2075_; lean_object* v_zero_2076_; lean_object* v_ofNatZero_2077_; lean_object* v_one_x3f_2078_; lean_object* v_leFn_x3f_2079_; lean_object* v_ltFn_x3f_2080_; lean_object* v_addFn_2081_; lean_object* v_zsmulFn_2082_; lean_object* v_nsmulFn_2083_; lean_object* v_zsmulFn_x3f_2084_; lean_object* v_nsmulFn_x3f_2085_; lean_object* v_homomulFn_x3f_2086_; lean_object* v_subFn_2087_; lean_object* v_negFn_2088_; lean_object* v_vars_2089_; lean_object* v_varMap_2090_; lean_object* v_lowers_2091_; lean_object* v_uppers_2092_; lean_object* v_diseqs_2093_; lean_object* v_assignment_2094_; uint8_t v_caseSplits_2095_; lean_object* v_conflict_x3f_2096_; lean_object* v_diseqSplits_2097_; lean_object* v_elimEqs_2098_; lean_object* v_elimStack_2099_; lean_object* v_occurs_2100_; lean_object* v_ignored_2101_; lean_object* v___x_2103_; uint8_t v_isShared_2104_; uint8_t v_isSharedCheck_2115_; 
v_v_2058_ = lean_array_fget(v_structs_2045_, v_a_2041_);
v_id_2059_ = lean_ctor_get(v_v_2058_, 0);
v_ringId_x3f_2060_ = lean_ctor_get(v_v_2058_, 1);
v_type_2061_ = lean_ctor_get(v_v_2058_, 2);
v_u_2062_ = lean_ctor_get(v_v_2058_, 3);
v_intModuleInst_2063_ = lean_ctor_get(v_v_2058_, 4);
v_leInst_x3f_2064_ = lean_ctor_get(v_v_2058_, 5);
v_ltInst_x3f_2065_ = lean_ctor_get(v_v_2058_, 6);
v_lawfulOrderLTInst_x3f_2066_ = lean_ctor_get(v_v_2058_, 7);
v_isPreorderInst_x3f_2067_ = lean_ctor_get(v_v_2058_, 8);
v_orderedAddInst_x3f_2068_ = lean_ctor_get(v_v_2058_, 9);
v_isLinearInst_x3f_2069_ = lean_ctor_get(v_v_2058_, 10);
v_noNatDivInst_x3f_2070_ = lean_ctor_get(v_v_2058_, 11);
v_ringInst_x3f_2071_ = lean_ctor_get(v_v_2058_, 12);
v_commRingInst_x3f_2072_ = lean_ctor_get(v_v_2058_, 13);
v_orderedRingInst_x3f_2073_ = lean_ctor_get(v_v_2058_, 14);
v_fieldInst_x3f_2074_ = lean_ctor_get(v_v_2058_, 15);
v_charInst_x3f_2075_ = lean_ctor_get(v_v_2058_, 16);
v_zero_2076_ = lean_ctor_get(v_v_2058_, 17);
v_ofNatZero_2077_ = lean_ctor_get(v_v_2058_, 18);
v_one_x3f_2078_ = lean_ctor_get(v_v_2058_, 19);
v_leFn_x3f_2079_ = lean_ctor_get(v_v_2058_, 20);
v_ltFn_x3f_2080_ = lean_ctor_get(v_v_2058_, 21);
v_addFn_2081_ = lean_ctor_get(v_v_2058_, 22);
v_zsmulFn_2082_ = lean_ctor_get(v_v_2058_, 23);
v_nsmulFn_2083_ = lean_ctor_get(v_v_2058_, 24);
v_zsmulFn_x3f_2084_ = lean_ctor_get(v_v_2058_, 25);
v_nsmulFn_x3f_2085_ = lean_ctor_get(v_v_2058_, 26);
v_homomulFn_x3f_2086_ = lean_ctor_get(v_v_2058_, 27);
v_subFn_2087_ = lean_ctor_get(v_v_2058_, 28);
v_negFn_2088_ = lean_ctor_get(v_v_2058_, 29);
v_vars_2089_ = lean_ctor_get(v_v_2058_, 30);
v_varMap_2090_ = lean_ctor_get(v_v_2058_, 31);
v_lowers_2091_ = lean_ctor_get(v_v_2058_, 32);
v_uppers_2092_ = lean_ctor_get(v_v_2058_, 33);
v_diseqs_2093_ = lean_ctor_get(v_v_2058_, 34);
v_assignment_2094_ = lean_ctor_get(v_v_2058_, 35);
v_caseSplits_2095_ = lean_ctor_get_uint8(v_v_2058_, sizeof(void*)*42);
v_conflict_x3f_2096_ = lean_ctor_get(v_v_2058_, 36);
v_diseqSplits_2097_ = lean_ctor_get(v_v_2058_, 37);
v_elimEqs_2098_ = lean_ctor_get(v_v_2058_, 38);
v_elimStack_2099_ = lean_ctor_get(v_v_2058_, 39);
v_occurs_2100_ = lean_ctor_get(v_v_2058_, 40);
v_ignored_2101_ = lean_ctor_get(v_v_2058_, 41);
v_isSharedCheck_2115_ = !lean_is_exclusive(v_v_2058_);
if (v_isSharedCheck_2115_ == 0)
{
v___x_2103_ = v_v_2058_;
v_isShared_2104_ = v_isSharedCheck_2115_;
goto v_resetjp_2102_;
}
else
{
lean_inc(v_ignored_2101_);
lean_inc(v_occurs_2100_);
lean_inc(v_elimStack_2099_);
lean_inc(v_elimEqs_2098_);
lean_inc(v_diseqSplits_2097_);
lean_inc(v_conflict_x3f_2096_);
lean_inc(v_assignment_2094_);
lean_inc(v_diseqs_2093_);
lean_inc(v_uppers_2092_);
lean_inc(v_lowers_2091_);
lean_inc(v_varMap_2090_);
lean_inc(v_vars_2089_);
lean_inc(v_negFn_2088_);
lean_inc(v_subFn_2087_);
lean_inc(v_homomulFn_x3f_2086_);
lean_inc(v_nsmulFn_x3f_2085_);
lean_inc(v_zsmulFn_x3f_2084_);
lean_inc(v_nsmulFn_2083_);
lean_inc(v_zsmulFn_2082_);
lean_inc(v_addFn_2081_);
lean_inc(v_ltFn_x3f_2080_);
lean_inc(v_leFn_x3f_2079_);
lean_inc(v_one_x3f_2078_);
lean_inc(v_ofNatZero_2077_);
lean_inc(v_zero_2076_);
lean_inc(v_charInst_x3f_2075_);
lean_inc(v_fieldInst_x3f_2074_);
lean_inc(v_orderedRingInst_x3f_2073_);
lean_inc(v_commRingInst_x3f_2072_);
lean_inc(v_ringInst_x3f_2071_);
lean_inc(v_noNatDivInst_x3f_2070_);
lean_inc(v_isLinearInst_x3f_2069_);
lean_inc(v_orderedAddInst_x3f_2068_);
lean_inc(v_isPreorderInst_x3f_2067_);
lean_inc(v_lawfulOrderLTInst_x3f_2066_);
lean_inc(v_ltInst_x3f_2065_);
lean_inc(v_leInst_x3f_2064_);
lean_inc(v_intModuleInst_2063_);
lean_inc(v_u_2062_);
lean_inc(v_type_2061_);
lean_inc(v_ringId_x3f_2060_);
lean_inc(v_id_2059_);
lean_dec(v_v_2058_);
v___x_2103_ = lean_box(0);
v_isShared_2104_ = v_isSharedCheck_2115_;
goto v_resetjp_2102_;
}
v_resetjp_2102_:
{
lean_object* v___x_2105_; lean_object* v_xs_x27_2106_; lean_object* v___x_2107_; lean_object* v___x_2109_; 
v___x_2105_ = lean_box(0);
v_xs_x27_2106_ = lean_array_fset(v_structs_2045_, v_a_2041_, v___x_2105_);
v___x_2107_ = l_Lean_PersistentArray_modify___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__2(v_y_2042_, v_occurs_2100_, v_x_2043_);
if (v_isShared_2104_ == 0)
{
lean_ctor_set(v___x_2103_, 40, v___x_2107_);
v___x_2109_ = v___x_2103_;
goto v_reusejp_2108_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v_id_2059_);
lean_ctor_set(v_reuseFailAlloc_2114_, 1, v_ringId_x3f_2060_);
lean_ctor_set(v_reuseFailAlloc_2114_, 2, v_type_2061_);
lean_ctor_set(v_reuseFailAlloc_2114_, 3, v_u_2062_);
lean_ctor_set(v_reuseFailAlloc_2114_, 4, v_intModuleInst_2063_);
lean_ctor_set(v_reuseFailAlloc_2114_, 5, v_leInst_x3f_2064_);
lean_ctor_set(v_reuseFailAlloc_2114_, 6, v_ltInst_x3f_2065_);
lean_ctor_set(v_reuseFailAlloc_2114_, 7, v_lawfulOrderLTInst_x3f_2066_);
lean_ctor_set(v_reuseFailAlloc_2114_, 8, v_isPreorderInst_x3f_2067_);
lean_ctor_set(v_reuseFailAlloc_2114_, 9, v_orderedAddInst_x3f_2068_);
lean_ctor_set(v_reuseFailAlloc_2114_, 10, v_isLinearInst_x3f_2069_);
lean_ctor_set(v_reuseFailAlloc_2114_, 11, v_noNatDivInst_x3f_2070_);
lean_ctor_set(v_reuseFailAlloc_2114_, 12, v_ringInst_x3f_2071_);
lean_ctor_set(v_reuseFailAlloc_2114_, 13, v_commRingInst_x3f_2072_);
lean_ctor_set(v_reuseFailAlloc_2114_, 14, v_orderedRingInst_x3f_2073_);
lean_ctor_set(v_reuseFailAlloc_2114_, 15, v_fieldInst_x3f_2074_);
lean_ctor_set(v_reuseFailAlloc_2114_, 16, v_charInst_x3f_2075_);
lean_ctor_set(v_reuseFailAlloc_2114_, 17, v_zero_2076_);
lean_ctor_set(v_reuseFailAlloc_2114_, 18, v_ofNatZero_2077_);
lean_ctor_set(v_reuseFailAlloc_2114_, 19, v_one_x3f_2078_);
lean_ctor_set(v_reuseFailAlloc_2114_, 20, v_leFn_x3f_2079_);
lean_ctor_set(v_reuseFailAlloc_2114_, 21, v_ltFn_x3f_2080_);
lean_ctor_set(v_reuseFailAlloc_2114_, 22, v_addFn_2081_);
lean_ctor_set(v_reuseFailAlloc_2114_, 23, v_zsmulFn_2082_);
lean_ctor_set(v_reuseFailAlloc_2114_, 24, v_nsmulFn_2083_);
lean_ctor_set(v_reuseFailAlloc_2114_, 25, v_zsmulFn_x3f_2084_);
lean_ctor_set(v_reuseFailAlloc_2114_, 26, v_nsmulFn_x3f_2085_);
lean_ctor_set(v_reuseFailAlloc_2114_, 27, v_homomulFn_x3f_2086_);
lean_ctor_set(v_reuseFailAlloc_2114_, 28, v_subFn_2087_);
lean_ctor_set(v_reuseFailAlloc_2114_, 29, v_negFn_2088_);
lean_ctor_set(v_reuseFailAlloc_2114_, 30, v_vars_2089_);
lean_ctor_set(v_reuseFailAlloc_2114_, 31, v_varMap_2090_);
lean_ctor_set(v_reuseFailAlloc_2114_, 32, v_lowers_2091_);
lean_ctor_set(v_reuseFailAlloc_2114_, 33, v_uppers_2092_);
lean_ctor_set(v_reuseFailAlloc_2114_, 34, v_diseqs_2093_);
lean_ctor_set(v_reuseFailAlloc_2114_, 35, v_assignment_2094_);
lean_ctor_set(v_reuseFailAlloc_2114_, 36, v_conflict_x3f_2096_);
lean_ctor_set(v_reuseFailAlloc_2114_, 37, v_diseqSplits_2097_);
lean_ctor_set(v_reuseFailAlloc_2114_, 38, v_elimEqs_2098_);
lean_ctor_set(v_reuseFailAlloc_2114_, 39, v_elimStack_2099_);
lean_ctor_set(v_reuseFailAlloc_2114_, 40, v___x_2107_);
lean_ctor_set(v_reuseFailAlloc_2114_, 41, v_ignored_2101_);
lean_ctor_set_uint8(v_reuseFailAlloc_2114_, sizeof(void*)*42, v_caseSplits_2095_);
v___x_2109_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2108_;
}
v_reusejp_2108_:
{
lean_object* v___x_2110_; lean_object* v___x_2112_; 
v___x_2110_ = lean_array_fset(v_xs_x27_2106_, v_a_2041_, v___x_2109_);
if (v_isShared_2057_ == 0)
{
lean_ctor_set(v___x_2056_, 0, v___x_2110_);
v___x_2112_ = v___x_2056_;
goto v_reusejp_2111_;
}
else
{
lean_object* v_reuseFailAlloc_2113_; 
v_reuseFailAlloc_2113_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2113_, 0, v___x_2110_);
lean_ctor_set(v_reuseFailAlloc_2113_, 1, v_typeIdOf_2046_);
lean_ctor_set(v_reuseFailAlloc_2113_, 2, v_exprToStructId_2047_);
lean_ctor_set(v_reuseFailAlloc_2113_, 3, v_exprToStructIdEntries_2048_);
lean_ctor_set(v_reuseFailAlloc_2113_, 4, v_forbiddenNatModules_2049_);
lean_ctor_set(v_reuseFailAlloc_2113_, 5, v_natStructs_2050_);
lean_ctor_set(v_reuseFailAlloc_2113_, 6, v_natTypeIdOf_2051_);
lean_ctor_set(v_reuseFailAlloc_2113_, 7, v_exprToNatStructId_2052_);
v___x_2112_ = v_reuseFailAlloc_2113_;
goto v_reusejp_2111_;
}
v_reusejp_2111_:
{
return v___x_2112_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0___boxed(lean_object* v_a_2125_, lean_object* v_y_2126_, lean_object* v_x_2127_, lean_object* v_s_2128_){
_start:
{
lean_object* v_res_2129_; 
v_res_2129_ = l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0(v_a_2125_, v_y_2126_, v_x_2127_, v_s_2128_);
lean_dec(v_x_2127_);
lean_dec(v_a_2125_);
return v_res_2129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_addOcc(lean_object* v_x_2130_, lean_object* v_y_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_, lean_object* v_a_2140_, lean_object* v_a_2141_, lean_object* v_a_2142_){
_start:
{
lean_object* v___f_2144_; lean_object* v___y_2145_; uint8_t v___y_2146_; 
lean_inc(v_x_2130_);
lean_inc(v_y_2131_);
lean_inc(v_a_2132_);
v___f_2144_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_addOcc___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2144_, 0, v_a_2132_);
lean_closure_set(v___f_2144_, 1, v_y_2131_);
lean_closure_set(v___f_2144_, 2, v_x_2130_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getOccursOf(v_x_2130_, v_a_2132_, v_a_2133_, v_a_2134_, v_a_2135_, v_a_2136_, v_a_2137_, v_a_2138_, v_a_2139_, v_a_2140_, v_a_2141_, v_a_2142_);
v___y_2145_ = _res.v0;
v___y_2146_ = _res.v1;
}
lean_dec(v_x_2130_);
if (v___y_2146_ == 0)
{
uint8_t v___x_2147_; 
v___x_2147_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(v_y_2131_, v___y_2145_);
lean_dec(v___y_2145_);
lean_dec(v_y_2131_);
if (v___x_2147_ == 0)
{
lean_object* v___x_2148_; 
v___x_2148_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2148_, v___f_2144_, v_a_2133_);
}
else
{
lean_object* v___x_2151_; uint8_t v_tag_2152_; 
lean_dec_ref(v___f_2144_);
v___x_2151_ = lean_box(0);
v_tag_2152_ = 0;
struct lean_results_1 _res = {v___x_2151_, v_tag_2152_};
return _res;
}
}
else
{
uint8_t v_tag_2153_; 
lean_dec_ref(v___f_2144_);
lean_dec(v_y_2131_);
v_tag_2153_ = 1;
struct lean_results_1 _res = {v___y_2145_, v_tag_2153_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_addOcc___boxed(lean_object* v_x_2154_, lean_object* v_y_2155_, lean_object* v_a_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_, lean_object* v_a_2164_, lean_object* v_a_2165_, lean_object* v_a_2166_, lean_object* v_a_2167_){
_start:
{
lean_object* v_res_2168_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_addOcc(v_x_2154_, v_y_2155_, v_a_2156_, v_a_2157_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_, v_a_2163_, v_a_2164_, v_a_2165_, v_a_2166_);
v_res_2168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2168_, 0, _res.v0);
}
lean_dec(v_a_2166_);
lean_dec_ref(v_a_2165_);
lean_dec(v_a_2164_);
lean_dec_ref(v_a_2163_);
lean_dec(v_a_2162_);
lean_dec_ref(v_a_2161_);
lean_dec(v_a_2160_);
lean_dec_ref(v_a_2159_);
lean_dec(v_a_2158_);
lean_dec(v_a_2157_);
lean_dec(v_a_2156_);
return v_res_2168_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0(lean_object* v_00_u03b2_2169_, lean_object* v_k_2170_, lean_object* v_t_2171_){
_start:
{
uint8_t v___x_2172_; 
v___x_2172_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___redArg(v_k_2170_, v_t_2171_);
return v___x_2172_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0___boxed(lean_object* v_00_u03b2_2173_, lean_object* v_k_2174_, lean_object* v_t_2175_){
_start:
{
uint8_t v_res_2176_; lean_object* v_r_2177_; 
v_res_2176_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__0(v_00_u03b2_2173_, v_k_2174_, v_t_2175_);
lean_dec(v_t_2175_);
lean_dec(v_k_2174_);
v_r_2177_ = lean_box(v_res_2176_);
return v_r_2177_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1(lean_object* v_00_u03b2_2178_, lean_object* v_k_2179_, lean_object* v_v_2180_, lean_object* v_t_2181_, lean_object* v_hl_2182_){
_start:
{
lean_object* v___x_2183_; 
v___x_2183_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_Meta_Grind_Arith_Linear_addOcc_spec__1___redArg(v_k_2179_, v_v_2180_, v_t_2181_);
return v___x_2183_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go(lean_object* v_y_2184_, lean_object* v_p_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_, lean_object* v_a_2190_, lean_object* v_a_2191_, lean_object* v_a_2192_, lean_object* v_a_2193_, lean_object* v_a_2194_, lean_object* v_a_2195_, lean_object* v_a_2196_){
_start:
{
if (lean_obj_tag(v_p_2185_) == 1)
{
lean_object* v_v_2198_; lean_object* v_p_2199_; lean_object* v___y_2200_; uint8_t v___y_2201_; 
v_v_2198_ = lean_ctor_get(v_p_2185_, 1);
lean_inc(v_v_2198_);
v_p_2199_ = lean_ctor_get(v_p_2185_, 2);
lean_inc(v_p_2199_);
lean_dec_ref_known(v_p_2185_, 3);
lean_inc(v_y_2184_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_addOcc(v_v_2198_, v_y_2184_, v_a_2186_, v_a_2187_, v_a_2188_, v_a_2189_, v_a_2190_, v_a_2191_, v_a_2192_, v_a_2193_, v_a_2194_, v_a_2195_, v_a_2196_);
v___y_2200_ = _res.v0;
v___y_2201_ = _res.v1;
}
if (v___y_2201_ == 0)
{
lean_dec(v___y_2200_);
v_p_2185_ = v_p_2199_;
goto _start;
}
else
{
lean_dec(v_p_2199_);
lean_dec(v_y_2184_);
struct lean_results_1 _res = {v___y_2200_, v___y_2201_};
return _res;
}
}
else
{
lean_object* v___x_2204_; uint8_t v_tag_2205_; 
lean_dec(v_p_2185_);
lean_dec(v_y_2184_);
v___x_2204_ = lean_box(0);
v_tag_2205_ = 0;
struct lean_results_1 _res = {v___x_2204_, v_tag_2205_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go___boxed(lean_object* v_y_2206_, lean_object* v_p_2207_, lean_object* v_a_2208_, lean_object* v_a_2209_, lean_object* v_a_2210_, lean_object* v_a_2211_, lean_object* v_a_2212_, lean_object* v_a_2213_, lean_object* v_a_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_){
_start:
{
lean_object* v_res_2220_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go(v_y_2206_, v_p_2207_, v_a_2208_, v_a_2209_, v_a_2210_, v_a_2211_, v_a_2212_, v_a_2213_, v_a_2214_, v_a_2215_, v_a_2216_, v_a_2217_, v_a_2218_);
v_res_2220_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2220_, 0, _res.v0);
}
lean_dec(v_a_2218_);
lean_dec_ref(v_a_2217_);
lean_dec(v_a_2216_);
lean_dec_ref(v_a_2215_);
lean_dec(v_a_2214_);
lean_dec_ref(v_a_2213_);
lean_dec(v_a_2212_);
lean_dec_ref(v_a_2211_);
lean_dec(v_a_2210_);
lean_dec(v_a_2209_);
lean_dec(v_a_2208_);
return v_res_2220_;
}
}
static lean_object* _init_l_Lean_Grind_Linarith_Poly_updateOccs___closed__1(void){
_start:
{
lean_object* v___x_2222_; lean_object* v___x_2223_; 
v___x_2222_ = ((lean_object*)(l_Lean_Grind_Linarith_Poly_updateOccs___closed__0));
v___x_2223_ = l_Lean_stringToMessageData(v___x_2222_);
return v___x_2223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_Linarith_Poly_updateOccs(lean_object* v_p_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_, lean_object* v_a_2234_, lean_object* v_a_2235_){
_start:
{
if (lean_obj_tag(v_p_2224_) == 1)
{
lean_object* v_v_2237_; lean_object* v_p_2238_; 
v_v_2237_ = lean_ctor_get(v_p_2224_, 1);
lean_inc(v_v_2237_);
v_p_2238_ = lean_ctor_get(v_p_2224_, 2);
lean_inc(v_p_2238_);
lean_dec_ref_known(v_p_2224_, 3);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_updateOccs_go(v_v_2237_, v_p_2238_, v_a_2225_, v_a_2226_, v_a_2227_, v_a_2228_, v_a_2229_, v_a_2230_, v_a_2231_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_);
}
else
{
lean_object* v___x_2241_; 
lean_dec(v_p_2224_);
v___x_2241_ = lean_obj_once(&l_Lean_Grind_Linarith_Poly_updateOccs___closed__1, &l_Lean_Grind_Linarith_Poly_updateOccs___closed__1_once, _init_l_Lean_Grind_Linarith_Poly_updateOccs___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNoNatDivInst_spec__0___redArg(v___x_2241_, v_a_2232_, v_a_2233_, v_a_2234_, v_a_2235_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_updateOccs___boxed(lean_object* v_p_2244_, lean_object* v_a_2245_, lean_object* v_a_2246_, lean_object* v_a_2247_, lean_object* v_a_2248_, lean_object* v_a_2249_, lean_object* v_a_2250_, lean_object* v_a_2251_, lean_object* v_a_2252_, lean_object* v_a_2253_, lean_object* v_a_2254_, lean_object* v_a_2255_, lean_object* v_a_2256_){
_start:
{
lean_object* v_res_2257_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_updateOccs(v_p_2244_, v_a_2245_, v_a_2246_, v_a_2247_, v_a_2248_, v_a_2249_, v_a_2250_, v_a_2251_, v_a_2252_, v_a_2253_, v_a_2254_, v_a_2255_);
v_res_2257_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2257_, 0, _res.v0);
}
lean_dec(v_a_2255_);
lean_dec_ref(v_a_2254_);
lean_dec(v_a_2253_);
lean_dec_ref(v_a_2252_);
lean_dec(v_a_2251_);
lean_dec_ref(v_a_2250_);
lean_dec(v_a_2249_);
lean_dec_ref(v_a_2248_);
lean_dec(v_a_2247_);
lean_dec(v_a_2246_);
lean_dec(v_a_2245_);
return v_res_2257_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Grind_Linarith_Poly_findVarToSubst(lean_object* v_p_2258_, lean_object* v_a_2259_, lean_object* v_a_2260_, lean_object* v_a_2261_, lean_object* v_a_2262_, lean_object* v_a_2263_, lean_object* v_a_2264_, lean_object* v_a_2265_, lean_object* v_a_2266_, lean_object* v_a_2267_, lean_object* v_a_2268_, lean_object* v_a_2269_){
_start:
{
if (!lean_is_scalar(v_p_2258_))
{
lean_object* v_k_2273_; lean_object* v_v_2274_; lean_object* v_p_2275_; lean_object* v___x_2276_; lean_object* v___y_2277_; uint8_t v___y_2278_; 
v_k_2273_ = lean_ctor_get(v_p_2258_, 0);
v_v_2274_ = lean_ctor_get(v_p_2258_, 1);
v_p_2275_ = lean_ctor_get(v_p_2258_, 2);
v___x_2276_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_a_2259_, v_a_2260_, v_a_2261_, v_a_2262_, v_a_2263_, v_a_2264_, v_a_2265_, v_a_2266_, v_a_2267_, v_a_2268_, v_a_2269_);
v___y_2277_ = _res.v0;
v___y_2278_ = _res.v1;
}
if (v___y_2278_ == 0)
{
lean_object* v___y_2280_; lean_object* v_elimEqs_2294_; lean_object* v_size_2295_; uint8_t v___x_2296_; 
v_elimEqs_2294_ = lean_ctor_get(v___y_2277_, 38);
lean_inc_ref(v_elimEqs_2294_);
lean_dec(v___y_2277_);
v_size_2295_ = lean_ctor_get(v_elimEqs_2294_, 2);
v___x_2296_ = lean_nat_dec_lt(v_v_2274_, v_size_2295_);
if (v___x_2296_ == 0)
{
lean_object* v___x_2297_; 
lean_dec_ref(v_elimEqs_2294_);
v___x_2297_ = l_outOfBounds___redArg(v___x_2276_);
v___y_2280_ = v___x_2297_;
goto v___jp_2279_;
}
else
{
lean_object* v___x_2298_; 
v___x_2298_ = l_Lean_PersistentArray_get_x21___redArg(v___x_2276_, v_elimEqs_2294_, v_v_2274_);
lean_dec_ref(v_elimEqs_2294_);
v___y_2280_ = v___x_2298_;
goto v___jp_2279_;
}
v___jp_2279_:
{
if (lean_obj_tag(v___y_2280_) == 1)
{
lean_object* v_val_2281_; lean_object* v___x_2283_; uint8_t v_isShared_2284_; uint8_t v_isSharedCheck_2291_; 
v_val_2281_ = lean_ctor_get(v___y_2280_, 0);
v_isSharedCheck_2291_ = !lean_is_exclusive(v___y_2280_);
if (v_isSharedCheck_2291_ == 0)
{
v___x_2283_ = v___y_2280_;
v_isShared_2284_ = v_isSharedCheck_2291_;
goto v_resetjp_2282_;
}
else
{
lean_inc(v_val_2281_);
lean_dec(v___y_2280_);
v___x_2283_ = lean_box(0);
v_isShared_2284_ = v_isSharedCheck_2291_;
goto v_resetjp_2282_;
}
v_resetjp_2282_:
{
lean_object* v___x_2285_; lean_object* v___x_2286_; lean_object* v___x_2288_; 
lean_inc(v_v_2274_);
v___x_2285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2285_, 0, v_v_2274_);
lean_ctor_set(v___x_2285_, 1, v_val_2281_);
lean_inc(v_k_2273_);
v___x_2286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2286_, 0, v_k_2273_);
lean_ctor_set(v___x_2286_, 1, v___x_2285_);
if (v_isShared_2284_ == 0)
{
lean_ctor_set(v___x_2283_, 0, v___x_2286_);
v___x_2288_ = v___x_2283_;
goto v_reusejp_2287_;
}
else
{
lean_object* v_reuseFailAlloc_2290_; 
v_reuseFailAlloc_2290_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2290_, 0, v___x_2286_);
v___x_2288_ = v_reuseFailAlloc_2290_;
goto v_reusejp_2287_;
}
v_reusejp_2287_:
{
uint8_t v_tag_2289_; 
v_tag_2289_ = 0;
struct lean_results_1 _res = {v___x_2288_, v_tag_2289_};
return _res;
}
}
}
else
{
lean_dec(v___y_2280_);
v_p_2258_ = v_p_2275_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2299_; 
v_tag_2299_ = 1;
struct lean_results_1 _res = {v___y_2277_, v_tag_2299_};
return _res;
}
}
else
{
lean_object* v___x_2271_; uint8_t v_tag_2272_; 
v___x_2271_ = lean_box(0);
v_tag_2272_ = 0;
struct lean_results_1 _res = {v___x_2271_, v_tag_2272_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_findVarToSubst___boxed(lean_object* v_p_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_, lean_object* v_a_2308_, lean_object* v_a_2309_, lean_object* v_a_2310_, lean_object* v_a_2311_, lean_object* v_a_2312_){
_start:
{
lean_object* v_res_2313_; 
{
struct lean_results_1 _res = l_Lean_Grind_Linarith_Poly_findVarToSubst(v_p_2300_, v_a_2301_, v_a_2302_, v_a_2303_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_, v_a_2308_, v_a_2309_, v_a_2310_, v_a_2311_);
v_res_2313_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2313_, 0, _res.v0);
}
lean_dec(v_a_2311_);
lean_dec_ref(v_a_2310_);
lean_dec(v_a_2309_);
lean_dec_ref(v_a_2308_);
lean_dec(v_a_2307_);
lean_dec_ref(v_a_2306_);
lean_dec(v_a_2305_);
lean_dec_ref(v_a_2304_);
lean_dec(v_a_2303_);
lean_dec(v_a_2302_);
lean_dec(v_a_2301_);
lean_dec(v_p_2300_);
return v_res_2313_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffsAux(lean_object* v_x_2314_, lean_object* v_x_2315_){
_start:
{
if (!lean_is_scalar(v_x_2314_))
{
lean_object* v_k_2316_; lean_object* v_p_2317_; lean_object* v___x_2318_; lean_object* v___x_2319_; 
v_k_2316_ = lean_ctor_get(v_x_2314_, 0);
v_p_2317_ = lean_ctor_get(v_x_2314_, 2);
v___x_2318_ = lean_nat_to_int(v_x_2315_);
v___x_2319_ = l_Int_gcd(v_k_2316_, v___x_2318_);
lean_dec(v___x_2318_);
v_x_2314_ = v_p_2317_;
v_x_2315_ = v___x_2319_;
goto _start;
}
else
{
return v_x_2315_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffsAux___boxed(lean_object* v_x_2321_, lean_object* v_x_2322_){
_start:
{
lean_object* v_res_2323_; 
v_res_2323_ = l_Lean_Grind_Linarith_Poly_gcdCoeffsAux(v_x_2321_, v_x_2322_);
lean_dec(v_x_2321_);
return v_res_2323_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffs(lean_object* v_p_2324_){
_start:
{
if (!lean_is_scalar(v_p_2324_))
{
lean_object* v_k_2326_; lean_object* v_p_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; 
v_k_2326_ = lean_ctor_get(v_p_2324_, 0);
v_p_2327_ = lean_ctor_get(v_p_2324_, 2);
v___x_2328_ = lean_nat_abs(v_k_2326_);
v___x_2329_ = l_Lean_Grind_Linarith_Poly_gcdCoeffsAux(v_p_2327_, v___x_2328_);
return v___x_2329_;
}
else
{
lean_object* v___x_2325_; 
v___x_2325_ = lean_unsigned_to_nat(1u);
return v___x_2325_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_gcdCoeffs___boxed(lean_object* v_p_2330_){
_start:
{
lean_object* v_res_2331_; 
v_res_2331_ = l_Lean_Grind_Linarith_Poly_gcdCoeffs(v_p_2330_);
lean_dec(v_p_2330_);
return v_res_2331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_div(lean_object* v_p_2332_, lean_object* v_k_2333_){
_start:
{
if (!lean_is_scalar(v_p_2332_))
{
lean_object* v_k_2334_; lean_object* v_v_2335_; lean_object* v_p_2336_; lean_object* v___x_2338_; uint8_t v_isShared_2339_; uint8_t v_isSharedCheck_2345_; 
v_k_2334_ = lean_ctor_get(v_p_2332_, 0);
v_v_2335_ = lean_ctor_get(v_p_2332_, 1);
v_p_2336_ = lean_ctor_get(v_p_2332_, 2);
v_isSharedCheck_2345_ = !lean_is_exclusive(v_p_2332_);
if (v_isSharedCheck_2345_ == 0)
{
v___x_2338_ = v_p_2332_;
v_isShared_2339_ = v_isSharedCheck_2345_;
goto v_resetjp_2337_;
}
else
{
lean_inc(v_p_2336_);
lean_inc(v_v_2335_);
lean_inc(v_k_2334_);
lean_dec(v_p_2332_);
v___x_2338_ = lean_box(0);
v_isShared_2339_ = v_isSharedCheck_2345_;
goto v_resetjp_2337_;
}
v_resetjp_2337_:
{
lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2343_; 
v___x_2340_ = lean_int_ediv(v_k_2334_, v_k_2333_);
lean_dec(v_k_2334_);
v___x_2341_ = l_Lean_Grind_Linarith_Poly_div(v_p_2336_, v_k_2333_);
if (v_isShared_2339_ == 0)
{
lean_ctor_set(v___x_2338_, 2, v___x_2341_);
lean_ctor_set(v___x_2338_, 0, v___x_2340_);
v___x_2343_ = v___x_2338_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v___x_2340_);
lean_ctor_set(v_reuseFailAlloc_2344_, 1, v_v_2335_);
lean_ctor_set(v_reuseFailAlloc_2344_, 2, v___x_2341_);
v___x_2343_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
return v___x_2343_;
}
}
}
else
{
return v_p_2332_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_div___boxed(lean_object* v_p_2346_, lean_object* v_k_2347_){
_start:
{
lean_object* v_res_2348_; 
v_res_2348_ = l_Lean_Grind_Linarith_Poly_div(v_p_2346_, v_k_2347_);
lean_dec(v_k_2347_);
return v_res_2348_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0(void){
_start:
{
lean_object* v___x_2349_; lean_object* v___x_2350_; 
v___x_2349_ = lean_unsigned_to_nat(1u);
v___x_2350_ = lean_nat_to_int(v___x_2349_);
return v___x_2350_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1(void){
_start:
{
lean_object* v___x_2351_; lean_object* v___x_2352_; 
v___x_2351_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0);
v___x_2352_ = lean_int_neg(v___x_2351_);
return v___x_2352_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go(lean_object* v_k_2353_, lean_object* v_x_2354_, lean_object* v_p_2355_){
_start:
{
lean_object* v___x_2356_; uint8_t v___x_2357_; 
v___x_2356_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__0);
v___x_2357_ = lean_int_dec_eq(v_k_2353_, v___x_2356_);
if (v___x_2357_ == 0)
{
lean_object* v___x_2358_; uint8_t v___x_2359_; 
v___x_2358_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go___closed__1);
v___x_2359_ = lean_int_dec_eq(v_k_2353_, v___x_2358_);
if (v___x_2359_ == 0)
{
if (!lean_is_scalar(v_p_2355_))
{
lean_object* v_k_2361_; lean_object* v_v_2362_; lean_object* v_p_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; uint8_t v___x_2366_; 
v_k_2361_ = lean_ctor_get(v_p_2355_, 0);
lean_inc(v_k_2361_);
v_v_2362_ = lean_ctor_get(v_p_2355_, 1);
lean_inc(v_v_2362_);
v_p_2363_ = lean_ctor_get(v_p_2355_, 2);
lean_inc(v_p_2363_);
lean_dec_ref_known(v_p_2355_, 3);
v___x_2364_ = lean_nat_abs(v_k_2361_);
v___x_2365_ = lean_nat_abs(v_k_2353_);
v___x_2366_ = lean_nat_dec_lt(v___x_2364_, v___x_2365_);
lean_dec(v___x_2365_);
lean_dec(v___x_2364_);
if (v___x_2366_ == 0)
{
lean_dec(v_v_2362_);
lean_dec(v_k_2361_);
v_p_2355_ = v_p_2363_;
goto _start;
}
else
{
lean_dec(v_x_2354_);
lean_dec(v_k_2353_);
v_k_2353_ = v_k_2361_;
v_x_2354_ = v_v_2362_;
v_p_2355_ = v_p_2363_;
goto _start;
}
}
else
{
lean_object* v___x_2360_; 
v___x_2360_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2360_, 0, v_k_2353_);
lean_ctor_set(v___x_2360_, 1, v_x_2354_);
return v___x_2360_;
}
}
else
{
lean_object* v___x_2369_; 
lean_dec(v_p_2355_);
v___x_2369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2369_, 0, v_k_2353_);
lean_ctor_set(v___x_2369_, 1, v_x_2354_);
return v___x_2369_;
}
}
else
{
lean_object* v___x_2370_; 
lean_dec(v_p_2355_);
v___x_2370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2370_, 0, v_k_2353_);
lean_ctor_set(v___x_2370_, 1, v_x_2354_);
return v___x_2370_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Grind_Linarith_Poly_pickVarToElim_x3f(lean_object* v_p_2371_){
_start:
{
if (!lean_is_scalar(v_p_2371_))
{
lean_object* v_k_2373_; lean_object* v_v_2374_; lean_object* v_p_2375_; lean_object* v___x_2376_; lean_object* v___x_2377_; 
v_k_2373_ = lean_ctor_get(v_p_2371_, 0);
lean_inc(v_k_2373_);
v_v_2374_ = lean_ctor_get(v_p_2371_, 1);
lean_inc(v_v_2374_);
v_p_2375_ = lean_ctor_get(v_p_2371_, 2);
lean_inc(v_p_2375_);
lean_dec_ref_known(v_p_2371_, 3);
v___x_2376_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_Util_0__Lean_Grind_Linarith_Poly_pickVarToElim_x3f_go(v_k_2373_, v_v_2374_, v_p_2375_);
v___x_2377_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2377_, 0, v___x_2376_);
return v___x_2377_;
}
else
{
lean_object* v___x_2372_; 
v___x_2372_ = lean_box(0);
return v___x_2372_;
}
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Util(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Gcd(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Util(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Gcd(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Util(builtin);
}
#ifdef __cplusplus
}
#endif
