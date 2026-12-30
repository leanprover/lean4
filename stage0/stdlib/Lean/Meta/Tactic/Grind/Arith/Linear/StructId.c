// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Linear.StructId
// Imports: public import Lean.Meta.Tactic.Grind.Types import Lean.Meta.Tactic.Grind.Arith.Cutsat.Util import Lean.Meta.Tactic.Grind.Arith.CommRing.RingId import Lean.Meta.Tactic.Grind.Arith.Linear.Var import Lean.Meta.Sym.Arith.Insts import Init.Grind.Module.Envelope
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
size_t lean_ptr_addr(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
extern lean_object* l_Lean_Nat_mkType;
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_synthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Int_mkType;
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_Meta_isDefEqD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_mkVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_shift_left(size_t, size_t);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Linear_linearExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getDecLevel_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkNumeral(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_getIsCharInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_registerInstance___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getDecLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeFn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeFn___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocessConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocessConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeConst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeConst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "`grind linarith` expected"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "\nto be definitionally equal to"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_isNonTrivialIsCharInst(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_isNonTrivialIsCharInst___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getCommRingInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getCommRingInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "CommRing"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "toRing"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(205, 3, 54, 198, 92, 149, 38, 227)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(247, 129, 99, 43, 16, 237, 154, 169)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Ring"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "toIntModule"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(69, 160, 55, 74, 32, 205, 206, 212)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "IntModule"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "toSemiring"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(196, 225, 111, 69, 82, 38, 249, 149)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 231, 134, 53, 190, 181, 242, 194)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Semiring"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(246, 150, 10, 46, 185, 54, 59, 167)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "One"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 85, 184, 168, 121, 55, 74, 19)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "one"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(19, 85, 184, 168, 121, 55, 74, 19)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(31, 134, 200, 93, 163, 253, 252, 128)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "OrderedRing"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(245, 123, 155, 51, 122, 17, 247, 247)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 92, .m_capacity = 92, .m_length = 91, .m_data = "type has a `Preorder` and is a `Semiring`, but is not an ordered ring, failed to synthesize"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "NatModule"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(134, 252, 171, 186, 15, 174, 251, 179)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "NoNatZeroDivisors"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(78, 29, 6, 12, 7, 77, 98, 78)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "HSMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(226, 107, 25, 48, 80, 144, 236, 217)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatInst___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatInst___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_checkToFieldDefEq_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_checkToFieldDefEq_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_checkToFieldDefEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_checkToFieldDefEq_x3f___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToFieldDefEq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToFieldDefEq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToFieldDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToFieldDefEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToHomoFieldDefEq___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToHomoFieldDefEq___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToHomoFieldDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToHomoFieldDefEq___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "hSMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(226, 107, 25, 48, 80, 144, 236, 217)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(23, 127, 6, 115, 121, 139, 223, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatFn_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatFn_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatFn_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatFn_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___lam__0(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___lam__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___lam__1(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LE"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "LT"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__4;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__5;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__6;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__7_value),LEAN_SCALAR_PTR_LITERAL(254, 113, 255, 140, 142, 9, 169, 40)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__9_value),LEAN_SCALAR_PTR_LITERAL(248, 227, 200, 215, 229, 255, 92, 22)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "lt"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__12_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(71, 235, 154, 184, 62, 135, 30, 248)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__12_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__11_value),LEAN_SCALAR_PTR_LITERAL(54, 235, 251, 9, 4, 74, 57, 164)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Zero"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__13_value),LEAN_SCALAR_PTR_LITERAL(192, 171, 244, 106, 217, 72, 118, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zero"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__13_value),LEAN_SCALAR_PTR_LITERAL(192, 171, 244, 106, 217, 72, 118, 253)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__16_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(172, 37, 33, 120, 251, 36, 203, 36)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__16_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__17_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__17_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__18_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__19;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__20_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__17_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__21_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__20_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__21_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__22 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__22_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__22_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__23 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__23_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__24 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__24_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__25_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__22_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__25_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__24_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__25 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__25_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__26 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__26_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__26_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__27 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__27_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__28 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__28_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__29_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__26_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__29_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__28_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__29 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__29_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "AddCommMonoid"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__30 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__30_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "toZero"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__31 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__31_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__32 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__32_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__33 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__33_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__33_value),LEAN_SCALAR_PTR_LITERAL(229, 81, 239, 34, 203, 244, 36, 133)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__34 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__34_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__35 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__35_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHSub"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__36 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__36_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__36_value),LEAN_SCALAR_PTR_LITERAL(32, 225, 92, 14, 170, 61, 170, 140)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__37 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__37_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toNeg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__38 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__38_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "zsmul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__39 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__39_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instHSMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__40 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__40_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__40_value),LEAN_SCALAR_PTR_LITERAL(131, 168, 246, 170, 1, 89, 173, 16)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__41 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__41_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__42;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "nsmul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__43 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__43_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__44;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "le"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__45 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__45_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__46_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(216, 149, 183, 186, 191, 145, 216, 115)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__46_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__45_value),LEAN_SCALAR_PTR_LITERAL(109, 14, 90, 172, 72, 170, 136, 101)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__46 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__46_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Std"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__47 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__47_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "IsPartialOrder"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__48 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__48_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "toIsPreorder"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__49 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__49_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__50_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__47_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__50_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__50_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__48_value),LEAN_SCALAR_PTR_LITERAL(196, 84, 36, 174, 137, 182, 135, 55)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__50_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__49_value),LEAN_SCALAR_PTR_LITERAL(75, 224, 25, 76, 51, 82, 222, 202)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__50 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__50_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "IsLinearOrder"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__51 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__51_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "toIsPartialOrder"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__52 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__52_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__53_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__47_value),LEAN_SCALAR_PTR_LITERAL(48, 144, 193, 124, 159, 137, 91, 218)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__53_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__53_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__51_value),LEAN_SCALAR_PTR_LITERAL(111, 211, 224, 54, 22, 32, 255, 113)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__53_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__53_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__52_value),LEAN_SCALAR_PTR_LITERAL(83, 108, 214, 71, 226, 119, 72, 107)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__53 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__53_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "toAddCommGroup"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__54 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__54_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__55_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__55_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__55_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__55_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__55_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__55_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__54_value),LEAN_SCALAR_PTR_LITERAL(205, 72, 3, 192, 99, 106, 67, 167)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__55 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__55_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "AddCommGroup"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__56 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__56_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "toAddCommMonoid"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__57 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__57_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__58_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__58_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__58_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__58_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__58_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__56_value),LEAN_SCALAR_PTR_LITERAL(64, 158, 132, 153, 136, 140, 172, 182)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__58_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__57_value),LEAN_SCALAR_PTR_LITERAL(143, 195, 31, 215, 150, 195, 138, 195)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__58 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__58_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__59_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Field"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__59 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__59_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__60_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__60_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__60_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__60_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__59_value),LEAN_SCALAR_PTR_LITERAL(69, 164, 44, 189, 207, 226, 143, 119)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__60 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__60_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__61 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__61_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__61_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__62 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__62_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__63 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__63_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__64_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__61_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__64_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__63_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__64 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__64_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__65_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "OrderedAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__65 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__65_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__66_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__66_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__66_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__66_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__65_value),LEAN_SCALAR_PTR_LITERAL(93, 134, 71, 250, 19, 181, 172, 227)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__66 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__66_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "OfNatModule"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "ofNatModule"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 53, 51, 211, 82, 161, 6, 157)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__2_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(59, 244, 42, 211, 144, 181, 88, 194)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__30_value),LEAN_SCALAR_PTR_LITERAL(28, 233, 202, 97, 203, 184, 134, 106)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__31_value),LEAN_SCALAR_PTR_LITERAL(124, 125, 226, 15, 218, 207, 24, 84)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "toOfNat0"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__13_value),LEAN_SCALAR_PTR_LITERAL(192, 171, 244, 106, 217, 72, 118, 253)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__4_value),LEAN_SCALAR_PTR_LITERAL(208, 59, 186, 84, 178, 224, 2, 186)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__6_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__30_value),LEAN_SCALAR_PTR_LITERAL(28, 233, 202, 97, 203, 184, 134, 106)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__6_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__32_value),LEAN_SCALAR_PTR_LITERAL(85, 115, 161, 225, 76, 32, 159, 151)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__56_value),LEAN_SCALAR_PTR_LITERAL(64, 158, 132, 153, 136, 140, 172, 182)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__35_value),LEAN_SCALAR_PTR_LITERAL(220, 51, 153, 189, 12, 154, 25, 167)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__56_value),LEAN_SCALAR_PTR_LITERAL(64, 158, 132, 153, 136, 140, 172, 182)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__8_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__38_value),LEAN_SCALAR_PTR_LITERAL(144, 111, 86, 72, 218, 93, 29, 215)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__9_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__9_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__39_value),LEAN_SCALAR_PTR_LITERAL(245, 167, 193, 225, 213, 13, 125, 56)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__10_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__10_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__10_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__43_value),LEAN_SCALAR_PTR_LITERAL(168, 238, 174, 79, 173, 177, 80, 34)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__10_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Add"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__11_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__11_value),LEAN_SCALAR_PTR_LITERAL(123, 91, 0, 102, 155, 93, 69, 240)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "AddRightCancel"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__14_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__13_value),LEAN_SCALAR_PTR_LITERAL(33, 101, 175, 31, 110, 234, 168, 33)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "instNoNatZeroDivisorsQOfAddRightCancel"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__16_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__16_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__16_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__16_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 53, 51, 211, 82, 161, 6, 157)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__16_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__15_value),LEAN_SCALAR_PTR_LITERAL(89, 64, 142, 19, 104, 31, 117, 205)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__16_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "instIsLinearOrderQ"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__17_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__18_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__18_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__18_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__18_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__18_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__18_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__18_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 53, 51, 211, 82, 161, 6, 157)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__18_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__17_value),LEAN_SCALAR_PTR_LITERAL(230, 87, 230, 220, 201, 183, 231, 166)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__18_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "instLEQOfOrderedAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__19_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__20_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__20_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__20_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__20_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__20_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__20_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__20_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 53, 51, 211, 82, 161, 6, 157)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__20_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__19_value),LEAN_SCALAR_PTR_LITERAL(161, 134, 150, 210, 182, 168, 122, 167)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__20_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "instLTQOfOrderedAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__21_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__22_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__22_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__22_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__22_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__22_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__22_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 53, 51, 211, 82, 161, 6, 157)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__22_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__21_value),LEAN_SCALAR_PTR_LITERAL(159, 207, 2, 71, 208, 154, 4, 243)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__22 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__22_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "instIsPreorderQ"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__23 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__23_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__24_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__24_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__24_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__24_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__24_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__24_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__24_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 53, 51, 211, 82, 161, 6, 157)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__24_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__23_value),LEAN_SCALAR_PTR_LITERAL(189, 25, 119, 3, 206, 38, 180, 214)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__24 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__24_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "instOrderedAddQ"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__25 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__25_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__26_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__26_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__26_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__26_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__26_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__26_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__26_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 53, 51, 211, 82, 161, 6, 157)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__26_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__25_value),LEAN_SCALAR_PTR_LITERAL(120, 114, 202, 218, 72, 0, 10, 14)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__26 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__26_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Classical"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__27 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__27_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Order"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__28 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__28_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "instLawfulOrderLT"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__29 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__29_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__30_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__27_value),LEAN_SCALAR_PTR_LITERAL(40, 236, 220, 79, 38, 141, 161, 150)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__30_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__30_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__28_value),LEAN_SCALAR_PTR_LITERAL(161, 160, 205, 130, 233, 12, 158, 28)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__30_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__29_value),LEAN_SCALAR_PTR_LITERAL(64, 237, 13, 63, 87, 160, 117, 97)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__30 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__30_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "Q"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 53, 51, 211, 82, 161, 6, 157)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(148, 228, 118, 74, 233, 69, 129, 118)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getStructId_x3f___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getStructId_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getStructId_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNatModuleInst_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNatModuleInst_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNatModuleInst_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNatModuleInst_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___lam__0(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "toQ"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(74, 53, 51, 211, 82, 161, 6, 157)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(100, 80, 29, 215, 2, 174, 123, 91)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "refl"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__3_value),LEAN_SCALAR_PTR_LITERAL(72, 6, 107, 181, 0, 125, 21, 187)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 72, .m_capacity = 72, .m_length = 71, .m_data = "`grind` unexpected failure, failure to initialize auxiliary `IntModule`"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(lean_object* v_e_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_){
_start:
{
lean_object* v___y_9_; uint8_t v___y_10_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v_e_1_, v_a_2_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_);
v___y_9_ = _res.v0;
v___y_10_ = _res.v1;
}
if (v___y_10_ == 0)
{
return l_Lean_Meta_Sym_shareCommon(v___y_9_, v_a_2_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_);
}
else
{
struct lean_results_1 _res = {v___y_9_, v___y_10_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg___boxed(lean_object* v_e_13_, lean_object* v_a_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_){
_start:
{
lean_object* v_res_21_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v_e_13_, v_a_14_, v_a_15_, v_a_16_, v_a_17_, v_a_18_, v_a_19_);
v_res_21_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_21_, 0, _res.v0);
}
lean_dec(v_a_19_);
lean_dec_ref(v_a_18_);
lean_dec(v_a_17_);
lean_dec_ref(v_a_16_);
lean_dec(v_a_15_);
lean_dec_ref(v_a_14_);
return v_res_21_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess(lean_object* v_e_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v_e_22_, v_a_27_, v_a_28_, v_a_29_, v_a_30_, v_a_31_, v_a_32_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___boxed(lean_object* v_e_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_){
_start:
{
lean_object* v_res_48_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess(v_e_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_);
v_res_48_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_48_, 0, _res.v0);
}
lean_dec(v_a_46_);
lean_dec_ref(v_a_45_);
lean_dec(v_a_44_);
lean_dec_ref(v_a_43_);
lean_dec(v_a_42_);
lean_dec_ref(v_a_41_);
lean_dec(v_a_40_);
lean_dec_ref(v_a_39_);
lean_dec(v_a_38_);
lean_dec(v_a_37_);
return v_res_48_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeFn___redArg(lean_object* v_fn_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v_fn_49_, v_a_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeFn___redArg___boxed(lean_object* v_fn_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_){
_start:
{
lean_object* v_res_67_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeFn___redArg(v_fn_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_);
v_res_67_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_67_, 0, _res.v0);
}
lean_dec(v_a_65_);
lean_dec_ref(v_a_64_);
lean_dec(v_a_63_);
lean_dec_ref(v_a_62_);
lean_dec(v_a_61_);
lean_dec_ref(v_a_60_);
return v_res_67_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeFn(lean_object* v_fn_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v_fn_68_, v_a_73_, v_a_74_, v_a_75_, v_a_76_, v_a_77_, v_a_78_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeFn___boxed(lean_object* v_fn_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_){
_start:
{
lean_object* v_res_94_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeFn(v_fn_82_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_, v_a_89_, v_a_90_, v_a_91_, v_a_92_);
v_res_94_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_94_, 0, _res.v0);
}
lean_dec(v_a_92_);
lean_dec_ref(v_a_91_);
lean_dec(v_a_90_);
lean_dec_ref(v_a_89_);
lean_dec(v_a_88_);
lean_dec_ref(v_a_87_);
lean_dec(v_a_86_);
lean_dec_ref(v_a_85_);
lean_dec(v_a_84_);
lean_dec(v_a_83_);
return v_res_94_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocessConst(lean_object* v_c_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_){
_start:
{
lean_object* v___y_107_; uint8_t v___y_108_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v_c_95_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_);
v___y_107_ = _res.v0;
v___y_108_ = _res.v1;
}
if (v___y_108_ == 0)
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_111_; 
v___x_109_ = lean_unsigned_to_nat(0u);
v___x_110_ = lean_box(0);
lean_inc(v___y_107_);
v___x_111_ = lean_grind_internalize(v___y_107_, v___x_109_, v___x_110_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_);
if (lean_ptr_tag(v___x_111_) == 0)
{
uint8_t v_tag_112_; 
lean_dec_ref_known(v___x_111_, 1);
v_tag_112_ = 0;
struct lean_results_1 _res = {v___y_107_, v_tag_112_};
return _res;
}
else
{
lean_object* v_a_113_; uint8_t v_tag_114_; 
lean_dec(v___y_107_);
v_a_113_ = lean_ctor_get(v___x_111_, 0);
lean_inc(v_a_113_);
lean_dec_ref_known(v___x_111_, 1);
v_tag_114_ = 1;
struct lean_results_1 _res = {v_a_113_, v_tag_114_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_107_, v___y_108_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocessConst___boxed(lean_object* v_c_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_){
_start:
{
lean_object* v_res_127_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocessConst(v_c_115_, v_a_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_, v_a_124_, v_a_125_);
v_res_127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_127_, 0, _res.v0);
}
lean_dec(v_a_125_);
lean_dec_ref(v_a_124_);
lean_dec(v_a_123_);
lean_dec_ref(v_a_122_);
lean_dec(v_a_121_);
lean_dec_ref(v_a_120_);
lean_dec(v_a_119_);
lean_dec_ref(v_a_118_);
lean_dec(v_a_117_);
lean_dec(v_a_116_);
return v_res_127_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeConst(lean_object* v_c_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_, lean_object* v_a_137_, lean_object* v_a_138_){
_start:
{
lean_object* v___y_140_; uint8_t v___y_141_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v_c_128_, v_a_133_, v_a_134_, v_a_135_, v_a_136_, v_a_137_, v_a_138_);
v___y_140_ = _res.v0;
v___y_141_ = _res.v1;
}
if (v___y_141_ == 0)
{
lean_object* v___y_142_; uint8_t v___y_143_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_140_, v_a_133_, v_a_134_, v_a_135_, v_a_136_, v_a_137_, v_a_138_);
v___y_142_ = _res.v0;
v___y_143_ = _res.v1;
}
if (v___y_143_ == 0)
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; 
v___x_144_ = lean_unsigned_to_nat(0u);
v___x_145_ = lean_box(0);
lean_inc(v___y_142_);
v___x_146_ = lean_grind_internalize(v___y_142_, v___x_144_, v___x_145_, v_a_129_, v_a_130_, v_a_131_, v_a_132_, v_a_133_, v_a_134_, v_a_135_, v_a_136_, v_a_137_, v_a_138_);
if (lean_ptr_tag(v___x_146_) == 0)
{
uint8_t v_tag_147_; 
lean_dec_ref_known(v___x_146_, 1);
v_tag_147_ = 0;
struct lean_results_1 _res = {v___y_142_, v_tag_147_};
return _res;
}
else
{
lean_object* v_a_148_; uint8_t v_tag_149_; 
lean_dec(v___y_142_);
v_a_148_ = lean_ctor_get(v___x_146_, 0);
lean_inc(v_a_148_);
lean_dec_ref_known(v___x_146_, 1);
v_tag_149_ = 1;
struct lean_results_1 _res = {v_a_148_, v_tag_149_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_142_, v___y_143_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_140_, v___y_141_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeConst___boxed(lean_object* v_c_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_){
_start:
{
lean_object* v_res_162_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeConst(v_c_150_, v_a_151_, v_a_152_, v_a_153_, v_a_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_, v_a_159_, v_a_160_);
v_res_162_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_162_, 0, _res.v0);
}
lean_dec(v_a_160_);
lean_dec_ref(v_a_159_);
lean_dec(v_a_158_);
lean_dec_ref(v_a_157_);
lean_dec(v_a_156_);
lean_dec_ref(v_a_155_);
lean_dec(v_a_154_);
lean_dec_ref(v_a_153_);
lean_dec(v_a_152_);
lean_dec(v_a_151_);
return v_res_162_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__1(void){
_start:
{
lean_object* v___x_164_; lean_object* v___x_165_; 
v___x_164_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__0));
v___x_165_ = l_Lean_stringToMessageData(v___x_164_);
return v___x_165_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__3(void){
_start:
{
lean_object* v___x_167_; lean_object* v___x_168_; 
v___x_167_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__2));
v___x_168_ = l_Lean_stringToMessageData(v___x_167_);
return v___x_168_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg(lean_object* v_a_169_, lean_object* v_b_170_){
_start:
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; uint8_t v_tag_179_; 
v___x_172_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__1);
v___x_173_ = l_Lean_indentExpr(v_a_169_);
v___x_174_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_174_, 0, v___x_172_);
lean_ctor_set(v___x_174_, 1, v___x_173_);
v___x_175_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___closed__3);
v___x_176_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_176_, 0, v___x_174_);
lean_ctor_set(v___x_176_, 1, v___x_175_);
v___x_177_ = l_Lean_indentExpr(v_b_170_);
v___x_178_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_178_, 0, v___x_176_);
lean_ctor_set(v___x_178_, 1, v___x_177_);
v_tag_179_ = 0;
struct lean_results_1 _res = {v___x_178_, v_tag_179_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg___boxed(lean_object* v_a_180_, lean_object* v_b_181_, lean_object* v_a_182_){
_start:
{
lean_object* v_res_183_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg(v_a_180_, v_b_181_);
v_res_183_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_183_, 0, _res.v0);
}
return v_res_183_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg(lean_object* v_a_184_, lean_object* v_b_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg(v_a_184_, v_b_185_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___boxed(lean_object* v_a_193_, lean_object* v_b_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_){
_start:
{
lean_object* v_res_200_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg(v_a_193_, v_b_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_);
v_res_200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_200_, 0, _res.v0);
}
lean_dec(v_a_198_);
lean_dec_ref(v_a_197_);
lean_dec(v_a_196_);
lean_dec_ref(v_a_195_);
return v_res_200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0_spec__0(lean_object* v_msgData_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_){
_start:
{
lean_object* v___x_207_; lean_object* v_env_208_; uint8_t v___x_209_; lean_object* v_env_210_; lean_object* v___x_211_; lean_object* v_toCold_212_; lean_object* v_mctx_213_; lean_object* v_lctx_214_; lean_object* v_options_215_; lean_object* v___x_216_; lean_object* v___x_217_; uint8_t v_tag_218_; 
v___x_207_ = lean_st_ref_get(v___y_205_);
v_env_208_ = lean_ctor_get(v___x_207_, 0);
lean_inc_ref(v_env_208_);
lean_dec(v___x_207_);
v___x_209_ = 0;
v_env_210_ = l_Lean_Environment_setRecordingDeps(v_env_208_, v___x_209_);
v___x_211_ = lean_st_ref_get(v___y_203_);
v_toCold_212_ = lean_ctor_get(v___y_204_, 0);
v_mctx_213_ = lean_ctor_get(v___x_211_, 0);
lean_inc_ref(v_mctx_213_);
lean_dec(v___x_211_);
v_lctx_214_ = lean_ctor_get(v___y_202_, 2);
v_options_215_ = lean_ctor_get(v_toCold_212_, 2);
lean_inc_ref(v_options_215_);
lean_inc_ref(v_lctx_214_);
v___x_216_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_216_, 0, v_env_210_);
lean_ctor_set(v___x_216_, 1, v_mctx_213_);
lean_ctor_set(v___x_216_, 2, v_lctx_214_);
lean_ctor_set(v___x_216_, 3, v_options_215_);
v___x_217_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_217_, 0, v___x_216_);
lean_ctor_set(v___x_217_, 1, v_msgData_201_);
v_tag_218_ = 0;
struct lean_results_1 _res = {v___x_217_, v_tag_218_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0_spec__0___boxed(lean_object* v_msgData_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_){
_start:
{
lean_object* v_res_225_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0_spec__0(v_msgData_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_);
v_res_225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_225_, 0, _res.v0);
}
lean_dec(v___y_223_);
lean_dec_ref(v___y_222_);
lean_dec(v___y_221_);
lean_dec_ref(v___y_220_);
return v_res_225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0___redArg(lean_object* v_msg_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_){
_start:
{
lean_object* v_ref_232_; lean_object* v___y_233_; uint8_t v___y_234_; lean_object* v___x_235_; uint8_t v_tag_236_; 
v_ref_232_ = lean_ctor_get(v___y_229_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0_spec__0(v_msg_226_, v___y_227_, v___y_228_, v___y_229_, v___y_230_);
v___y_233_ = _res.v0;
v___y_234_ = _res.v1;
}
lean_inc(v_ref_232_);
v___x_235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_235_, 0, v_ref_232_);
lean_ctor_set(v___x_235_, 1, v___y_233_);
v_tag_236_ = 1;
struct lean_results_1 _res = {v___x_235_, v_tag_236_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0___redArg___boxed(lean_object* v_msg_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_, lean_object* v___y_242_){
_start:
{
lean_object* v_res_243_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0___redArg(v_msg_237_, v___y_238_, v___y_239_, v___y_240_, v___y_241_);
v_res_243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_243_, 0, _res.v0);
}
lean_dec(v___y_241_);
lean_dec_ref(v___y_240_);
lean_dec(v___y_239_);
lean_dec_ref(v___y_238_);
return v_res_243_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq(lean_object* v_a_244_, lean_object* v_b_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_){
_start:
{
lean_object* v___y_251_; uint8_t v___y_252_; 
lean_inc_ref(v_b_245_);
lean_inc_ref(v_a_244_);
{
struct lean_results_1 _res = l_Lean_Meta_isDefEqD(v_a_244_, v_b_245_, v_a_246_, v_a_247_, v_a_248_, v_a_249_);
v___y_251_ = _res.v0;
v___y_252_ = _res.v1;
}
if (v___y_252_ == 0)
{
uint8_t v___x_253_; 
v___x_253_ = lean_unbox(v___y_251_);
lean_dec(v___y_251_);
if (v___x_253_ == 0)
{
lean_object* v___y_254_; uint8_t v___y_255_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg(v_a_244_, v_b_245_);
v___y_254_ = _res.v0;
v___y_255_ = _res.v1;
}
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0___redArg(v___y_254_, v_a_246_, v_a_247_, v_a_248_, v_a_249_);
}
else
{
lean_object* v___x_258_; uint8_t v_tag_259_; 
lean_dec_ref(v_b_245_);
lean_dec_ref(v_a_244_);
v___x_258_ = lean_box(0);
v_tag_259_ = 0;
struct lean_results_1 _res = {v___x_258_, v_tag_259_};
return _res;
}
}
else
{
uint8_t v_tag_260_; 
lean_dec_ref(v_b_245_);
lean_dec_ref(v_a_244_);
v_tag_260_ = 1;
struct lean_results_1 _res = {v___y_251_, v_tag_260_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq___boxed(lean_object* v_a_261_, lean_object* v_b_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_){
_start:
{
lean_object* v_res_268_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq(v_a_261_, v_b_262_, v_a_263_, v_a_264_, v_a_265_, v_a_266_);
v_res_268_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_268_, 0, _res.v0);
}
lean_dec(v_a_266_);
lean_dec_ref(v_a_265_);
lean_dec(v_a_264_);
lean_dec_ref(v_a_263_);
return v_res_268_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0(lean_object* v_00_u03b1_269_, lean_object* v_msg_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0___redArg(v_msg_270_, v___y_271_, v___y_272_, v___y_273_, v___y_274_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0___boxed(lean_object* v_00_u03b1_278_, lean_object* v_msg_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_){
_start:
{
lean_object* v_res_285_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0(v_00_u03b1_278_, v_msg_279_, v___y_280_, v___y_281_, v___y_282_, v___y_283_);
v_res_285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_285_, 0, _res.v0);
}
lean_dec(v___y_283_);
lean_dec_ref(v___y_282_);
lean_dec(v___y_281_);
lean_dec_ref(v___y_280_);
return v_res_285_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne_spec__0_spec__0(lean_object* v_p_286_, lean_object* v___x_287_, lean_object* v___x_288_, lean_object* v_x_289_, size_t v_x_290_, size_t v_x_291_){
_start:
{
if (lean_ptr_tag(v_x_289_) == 0)
{
lean_object* v_cs_292_; size_t v_j_293_; lean_object* v___x_294_; lean_object* v___x_295_; uint8_t v___x_296_; 
v_cs_292_ = lean_ctor_get(v_x_289_, 0);
v_j_293_ = lean_usize_shift_right(v_x_290_, v_x_291_);
v___x_294_ = lean_usize_to_nat(v_j_293_);
v___x_295_ = lean_array_get_size(v_cs_292_);
v___x_296_ = lean_nat_dec_lt(v___x_294_, v___x_295_);
if (v___x_296_ == 0)
{
lean_dec(v___x_294_);
lean_dec(v_p_286_);
return v_x_289_;
}
else
{
lean_object* v___x_298_; uint8_t v_isShared_299_; uint8_t v_isSharedCheck_315_; 
lean_inc_ref(v_cs_292_);
v_isSharedCheck_315_ = !lean_is_exclusive(v_x_289_);
if (v_isSharedCheck_315_ == 0)
{
lean_object* v_unused_316_; 
v_unused_316_ = lean_ctor_get(v_x_289_, 0);
lean_dec(v_unused_316_);
v___x_298_ = v_x_289_;
v_isShared_299_ = v_isSharedCheck_315_;
goto v_resetjp_297_;
}
else
{
lean_dec(v_x_289_);
v___x_298_ = lean_box(0);
v_isShared_299_ = v_isSharedCheck_315_;
goto v_resetjp_297_;
}
v_resetjp_297_:
{
size_t v___x_300_; size_t v___x_301_; size_t v___x_302_; size_t v_i_303_; size_t v___x_304_; size_t v_shift_305_; lean_object* v_xs_306_; lean_object* v_v_307_; lean_object* v___x_308_; lean_object* v_xs_x27_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_313_; 
v___x_300_ = ((size_t)1ULL);
v___x_301_ = lean_usize_shift_left(v___x_300_, v_x_291_);
v___x_302_ = lean_usize_sub(v___x_301_, v___x_300_);
v_i_303_ = lean_usize_land(v_x_290_, v___x_302_);
v___x_304_ = ((size_t)5ULL);
v_shift_305_ = lean_usize_sub(v_x_291_, v___x_304_);
v_xs_306_ = lean_ensure_exclusive_array(v_cs_292_);
v_v_307_ = lean_array_fget_borrowed(v_xs_306_, v___x_294_);
v___x_308_ = lean_box(0);
v_xs_x27_309_ = lean_array_fset_exclusive_no_dec(v_xs_306_, v___x_294_, v___x_308_);
v___x_310_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne_spec__0_spec__0(v_p_286_, v___x_287_, v___x_288_, v_v_307_, v_i_303_, v_shift_305_);
v___x_311_ = lean_array_fset(v_xs_x27_309_, v___x_294_, v___x_310_);
lean_dec(v___x_294_);
if (v_isShared_299_ == 0)
{
lean_ctor_set(v___x_298_, 0, v___x_311_);
v___x_313_ = v___x_298_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_314_; 
v_reuseFailAlloc_314_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_314_, 0, v___x_311_);
v___x_313_ = v_reuseFailAlloc_314_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
return v___x_313_;
}
}
}
}
else
{
lean_object* v_vs_317_; lean_object* v___x_318_; lean_object* v___x_319_; uint8_t v___x_320_; 
v_vs_317_ = lean_ctor_get(v_x_289_, 0);
v___x_318_ = lean_usize_to_nat(v_x_290_);
v___x_319_ = lean_array_get_size(v_vs_317_);
v___x_320_ = lean_nat_dec_lt(v___x_318_, v___x_319_);
if (v___x_320_ == 0)
{
lean_dec(v___x_318_);
lean_dec(v_p_286_);
return v_x_289_;
}
else
{
lean_object* v___x_322_; uint8_t v_isShared_323_; uint8_t v_isSharedCheck_336_; 
lean_inc_ref(v_vs_317_);
v_isSharedCheck_336_ = !lean_is_exclusive(v_x_289_);
if (v_isSharedCheck_336_ == 0)
{
lean_object* v_unused_337_; 
v_unused_337_ = lean_ctor_get(v_x_289_, 0);
lean_dec(v_unused_337_);
v___x_322_ = v_x_289_;
v_isShared_323_ = v_isSharedCheck_336_;
goto v_resetjp_321_;
}
else
{
lean_dec(v_x_289_);
v___x_322_ = lean_box(0);
v_isShared_323_ = v_isSharedCheck_336_;
goto v_resetjp_321_;
}
v_resetjp_321_:
{
uint8_t v___x_324_; lean_object* v_xs_325_; lean_object* v_v_326_; lean_object* v___x_327_; lean_object* v_xs_x27_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_334_; 
v___x_324_ = lean_nat_dec_lt(v___x_287_, v___x_288_);
v_xs_325_ = lean_ensure_exclusive_array(v_vs_317_);
v_v_326_ = lean_array_fget_borrowed(v_xs_325_, v___x_318_);
v___x_327_ = lean_box(0);
v_xs_x27_328_ = lean_array_fset_exclusive_no_dec(v_xs_325_, v___x_318_, v___x_327_);
v___x_329_ = lean_box(9);
v___x_330_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_330_, 0, v_p_286_);
lean_ctor_set(v___x_330_, 1, v___x_329_);
lean_ctor_set_uint8(v___x_330_, sizeof(void*)*2, v___x_324_);
v___x_331_ = l_Lean_PersistentArray_push___redArg(v_v_326_, v___x_330_);
v___x_332_ = lean_array_fset(v_xs_x27_328_, v___x_318_, v___x_331_);
lean_dec(v___x_318_);
if (v_isShared_323_ == 0)
{
lean_ctor_set(v___x_322_, 0, v___x_332_);
v___x_334_ = v___x_322_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v___x_332_);
v___x_334_ = v_reuseFailAlloc_335_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
return v___x_334_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne_spec__0_spec__0___boxed(lean_object* v_p_338_, lean_object* v___x_339_, lean_object* v___x_340_, lean_object* v_x_341_, lean_object* v_x_342_, lean_object* v_x_343_){
_start:
{
size_t v_x_283__boxed_344_; size_t v_x_284__boxed_345_; lean_object* v_res_346_; 
v_x_283__boxed_344_ = lean_unbox_usize(v_x_342_);
lean_dec(v_x_342_);
v_x_284__boxed_345_ = lean_unbox_usize(v_x_343_);
lean_dec(v_x_343_);
v_res_346_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne_spec__0_spec__0(v_p_338_, v___x_339_, v___x_340_, v_x_341_, v_x_283__boxed_344_, v_x_284__boxed_345_);
lean_dec(v___x_340_);
lean_dec(v___x_339_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne_spec__0(lean_object* v_p_347_, lean_object* v___x_348_, lean_object* v___x_349_, lean_object* v_t_350_, lean_object* v_i_351_){
_start:
{
lean_object* v_root_352_; lean_object* v_tail_353_; lean_object* v_size_354_; size_t v_shift_355_; lean_object* v_tailOff_356_; lean_object* v___x_358_; uint8_t v_isShared_359_; uint8_t v_isSharedCheck_384_; 
v_root_352_ = lean_ctor_get(v_t_350_, 0);
v_tail_353_ = lean_ctor_get(v_t_350_, 1);
v_size_354_ = lean_ctor_get(v_t_350_, 2);
v_shift_355_ = lean_ctor_get_usize(v_t_350_, 4);
v_tailOff_356_ = lean_ctor_get(v_t_350_, 3);
v_isSharedCheck_384_ = !lean_is_exclusive(v_t_350_);
if (v_isSharedCheck_384_ == 0)
{
v___x_358_ = v_t_350_;
v_isShared_359_ = v_isSharedCheck_384_;
goto v_resetjp_357_;
}
else
{
lean_inc(v_tailOff_356_);
lean_inc(v_size_354_);
lean_inc(v_tail_353_);
lean_inc(v_root_352_);
lean_dec(v_t_350_);
v___x_358_ = lean_box(0);
v_isShared_359_ = v_isSharedCheck_384_;
goto v_resetjp_357_;
}
v_resetjp_357_:
{
uint8_t v___x_360_; 
v___x_360_ = lean_nat_dec_le(v_tailOff_356_, v_i_351_);
if (v___x_360_ == 0)
{
size_t v___x_361_; lean_object* v___x_362_; lean_object* v___x_364_; 
v___x_361_ = lean_usize_of_nat(v_i_351_);
v___x_362_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne_spec__0_spec__0(v_p_347_, v___x_348_, v___x_349_, v_root_352_, v___x_361_, v_shift_355_);
if (v_isShared_359_ == 0)
{
lean_ctor_set(v___x_358_, 0, v___x_362_);
v___x_364_ = v___x_358_;
goto v_reusejp_363_;
}
else
{
lean_object* v_reuseFailAlloc_365_; 
v_reuseFailAlloc_365_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_365_, 0, v___x_362_);
lean_ctor_set(v_reuseFailAlloc_365_, 1, v_tail_353_);
lean_ctor_set(v_reuseFailAlloc_365_, 2, v_size_354_);
lean_ctor_set(v_reuseFailAlloc_365_, 3, v_tailOff_356_);
lean_ctor_set_usize(v_reuseFailAlloc_365_, 4, v_shift_355_);
v___x_364_ = v_reuseFailAlloc_365_;
goto v_reusejp_363_;
}
v_reusejp_363_:
{
return v___x_364_;
}
}
else
{
lean_object* v___x_366_; lean_object* v___x_367_; uint8_t v___x_368_; 
v___x_366_ = lean_nat_sub(v_i_351_, v_tailOff_356_);
v___x_367_ = lean_array_get_size(v_tail_353_);
v___x_368_ = lean_nat_dec_lt(v___x_366_, v___x_367_);
if (v___x_368_ == 0)
{
lean_object* v___x_370_; 
lean_dec(v___x_366_);
lean_dec(v_p_347_);
if (v_isShared_359_ == 0)
{
v___x_370_ = v___x_358_;
goto v_reusejp_369_;
}
else
{
lean_object* v_reuseFailAlloc_371_; 
v_reuseFailAlloc_371_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_371_, 0, v_root_352_);
lean_ctor_set(v_reuseFailAlloc_371_, 1, v_tail_353_);
lean_ctor_set(v_reuseFailAlloc_371_, 2, v_size_354_);
lean_ctor_set(v_reuseFailAlloc_371_, 3, v_tailOff_356_);
lean_ctor_set_usize(v_reuseFailAlloc_371_, 4, v_shift_355_);
v___x_370_ = v_reuseFailAlloc_371_;
goto v_reusejp_369_;
}
v_reusejp_369_:
{
return v___x_370_;
}
}
else
{
uint8_t v___x_372_; lean_object* v_xs_373_; lean_object* v_v_374_; lean_object* v___x_375_; lean_object* v_xs_x27_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_382_; 
v___x_372_ = lean_nat_dec_lt(v___x_348_, v___x_349_);
v_xs_373_ = lean_ensure_exclusive_array(v_tail_353_);
v_v_374_ = lean_array_fget_borrowed(v_xs_373_, v___x_366_);
v___x_375_ = lean_box(0);
v_xs_x27_376_ = lean_array_fset_exclusive_no_dec(v_xs_373_, v___x_366_, v___x_375_);
v___x_377_ = lean_box(9);
v___x_378_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_378_, 0, v_p_347_);
lean_ctor_set(v___x_378_, 1, v___x_377_);
lean_ctor_set_uint8(v___x_378_, sizeof(void*)*2, v___x_372_);
v___x_379_ = l_Lean_PersistentArray_push___redArg(v_v_374_, v___x_378_);
v___x_380_ = lean_array_fset(v_xs_x27_376_, v___x_366_, v___x_379_);
lean_dec(v___x_366_);
if (v_isShared_359_ == 0)
{
lean_ctor_set(v___x_358_, 1, v___x_380_);
v___x_382_ = v___x_358_;
goto v_reusejp_381_;
}
else
{
lean_object* v_reuseFailAlloc_383_; 
v_reuseFailAlloc_383_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_383_, 0, v_root_352_);
lean_ctor_set(v_reuseFailAlloc_383_, 1, v___x_380_);
lean_ctor_set(v_reuseFailAlloc_383_, 2, v_size_354_);
lean_ctor_set(v_reuseFailAlloc_383_, 3, v_tailOff_356_);
lean_ctor_set_usize(v_reuseFailAlloc_383_, 4, v_shift_355_);
v___x_382_ = v_reuseFailAlloc_383_;
goto v_reusejp_381_;
}
v_reusejp_381_:
{
return v___x_382_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne_spec__0___boxed(lean_object* v_p_385_, lean_object* v___x_386_, lean_object* v___x_387_, lean_object* v_t_388_, lean_object* v_i_389_){
_start:
{
lean_object* v_res_390_; 
v_res_390_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne_spec__0(v_p_385_, v___x_386_, v___x_387_, v_t_388_, v_i_389_);
lean_dec(v_i_389_);
lean_dec(v___x_387_);
lean_dec(v___x_386_);
return v_res_390_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___lam__0(lean_object* v_a_391_, lean_object* v_p_392_, lean_object* v_one_393_, lean_object* v_s_394_){
_start:
{
lean_object* v_structs_395_; lean_object* v_typeIdOf_396_; lean_object* v_exprToStructId_397_; lean_object* v_exprToStructIdEntries_398_; lean_object* v_forbiddenNatModules_399_; lean_object* v_natStructs_400_; lean_object* v_natTypeIdOf_401_; lean_object* v_exprToNatStructId_402_; lean_object* v___x_403_; uint8_t v___x_404_; 
v_structs_395_ = lean_ctor_get(v_s_394_, 0);
v_typeIdOf_396_ = lean_ctor_get(v_s_394_, 1);
v_exprToStructId_397_ = lean_ctor_get(v_s_394_, 2);
v_exprToStructIdEntries_398_ = lean_ctor_get(v_s_394_, 3);
v_forbiddenNatModules_399_ = lean_ctor_get(v_s_394_, 4);
v_natStructs_400_ = lean_ctor_get(v_s_394_, 5);
v_natTypeIdOf_401_ = lean_ctor_get(v_s_394_, 6);
v_exprToNatStructId_402_ = lean_ctor_get(v_s_394_, 7);
v___x_403_ = lean_array_get_size(v_structs_395_);
v___x_404_ = lean_nat_dec_lt(v_a_391_, v___x_403_);
if (v___x_404_ == 0)
{
lean_dec(v_p_392_);
return v_s_394_;
}
else
{
lean_object* v___x_406_; uint8_t v_isShared_407_; uint8_t v_isSharedCheck_466_; 
lean_inc_ref(v_exprToNatStructId_402_);
lean_inc_ref(v_natTypeIdOf_401_);
lean_inc_ref(v_natStructs_400_);
lean_inc_ref(v_forbiddenNatModules_399_);
lean_inc_ref(v_exprToStructIdEntries_398_);
lean_inc_ref(v_exprToStructId_397_);
lean_inc_ref(v_typeIdOf_396_);
lean_inc_ref(v_structs_395_);
v_isSharedCheck_466_ = !lean_is_exclusive(v_s_394_);
if (v_isSharedCheck_466_ == 0)
{
lean_object* v_unused_467_; lean_object* v_unused_468_; lean_object* v_unused_469_; lean_object* v_unused_470_; lean_object* v_unused_471_; lean_object* v_unused_472_; lean_object* v_unused_473_; lean_object* v_unused_474_; 
v_unused_467_ = lean_ctor_get(v_s_394_, 7);
lean_dec(v_unused_467_);
v_unused_468_ = lean_ctor_get(v_s_394_, 6);
lean_dec(v_unused_468_);
v_unused_469_ = lean_ctor_get(v_s_394_, 5);
lean_dec(v_unused_469_);
v_unused_470_ = lean_ctor_get(v_s_394_, 4);
lean_dec(v_unused_470_);
v_unused_471_ = lean_ctor_get(v_s_394_, 3);
lean_dec(v_unused_471_);
v_unused_472_ = lean_ctor_get(v_s_394_, 2);
lean_dec(v_unused_472_);
v_unused_473_ = lean_ctor_get(v_s_394_, 1);
lean_dec(v_unused_473_);
v_unused_474_ = lean_ctor_get(v_s_394_, 0);
lean_dec(v_unused_474_);
v___x_406_ = v_s_394_;
v_isShared_407_ = v_isSharedCheck_466_;
goto v_resetjp_405_;
}
else
{
lean_dec(v_s_394_);
v___x_406_ = lean_box(0);
v_isShared_407_ = v_isSharedCheck_466_;
goto v_resetjp_405_;
}
v_resetjp_405_:
{
lean_object* v_v_408_; lean_object* v_id_409_; lean_object* v_ringId_x3f_410_; lean_object* v_type_411_; lean_object* v_u_412_; lean_object* v_intModuleInst_413_; lean_object* v_leInst_x3f_414_; lean_object* v_ltInst_x3f_415_; lean_object* v_lawfulOrderLTInst_x3f_416_; lean_object* v_isPreorderInst_x3f_417_; lean_object* v_orderedAddInst_x3f_418_; lean_object* v_isLinearInst_x3f_419_; lean_object* v_noNatDivInst_x3f_420_; lean_object* v_ringInst_x3f_421_; lean_object* v_commRingInst_x3f_422_; lean_object* v_orderedRingInst_x3f_423_; lean_object* v_fieldInst_x3f_424_; lean_object* v_charInst_x3f_425_; lean_object* v_zero_426_; lean_object* v_ofNatZero_427_; lean_object* v_one_x3f_428_; lean_object* v_leFn_x3f_429_; lean_object* v_ltFn_x3f_430_; lean_object* v_addFn_431_; lean_object* v_zsmulFn_432_; lean_object* v_nsmulFn_433_; lean_object* v_zsmulFn_x3f_434_; lean_object* v_nsmulFn_x3f_435_; lean_object* v_homomulFn_x3f_436_; lean_object* v_subFn_437_; lean_object* v_negFn_438_; lean_object* v_vars_439_; lean_object* v_varMap_440_; lean_object* v_lowers_441_; lean_object* v_uppers_442_; lean_object* v_diseqs_443_; lean_object* v_assignment_444_; uint8_t v_caseSplits_445_; lean_object* v_conflict_x3f_446_; lean_object* v_diseqSplits_447_; lean_object* v_elimEqs_448_; lean_object* v_elimStack_449_; lean_object* v_occurs_450_; lean_object* v_ignored_451_; lean_object* v___x_453_; uint8_t v_isShared_454_; uint8_t v_isSharedCheck_465_; 
v_v_408_ = lean_array_fget(v_structs_395_, v_a_391_);
v_id_409_ = lean_ctor_get(v_v_408_, 0);
v_ringId_x3f_410_ = lean_ctor_get(v_v_408_, 1);
v_type_411_ = lean_ctor_get(v_v_408_, 2);
v_u_412_ = lean_ctor_get(v_v_408_, 3);
v_intModuleInst_413_ = lean_ctor_get(v_v_408_, 4);
v_leInst_x3f_414_ = lean_ctor_get(v_v_408_, 5);
v_ltInst_x3f_415_ = lean_ctor_get(v_v_408_, 6);
v_lawfulOrderLTInst_x3f_416_ = lean_ctor_get(v_v_408_, 7);
v_isPreorderInst_x3f_417_ = lean_ctor_get(v_v_408_, 8);
v_orderedAddInst_x3f_418_ = lean_ctor_get(v_v_408_, 9);
v_isLinearInst_x3f_419_ = lean_ctor_get(v_v_408_, 10);
v_noNatDivInst_x3f_420_ = lean_ctor_get(v_v_408_, 11);
v_ringInst_x3f_421_ = lean_ctor_get(v_v_408_, 12);
v_commRingInst_x3f_422_ = lean_ctor_get(v_v_408_, 13);
v_orderedRingInst_x3f_423_ = lean_ctor_get(v_v_408_, 14);
v_fieldInst_x3f_424_ = lean_ctor_get(v_v_408_, 15);
v_charInst_x3f_425_ = lean_ctor_get(v_v_408_, 16);
v_zero_426_ = lean_ctor_get(v_v_408_, 17);
v_ofNatZero_427_ = lean_ctor_get(v_v_408_, 18);
v_one_x3f_428_ = lean_ctor_get(v_v_408_, 19);
v_leFn_x3f_429_ = lean_ctor_get(v_v_408_, 20);
v_ltFn_x3f_430_ = lean_ctor_get(v_v_408_, 21);
v_addFn_431_ = lean_ctor_get(v_v_408_, 22);
v_zsmulFn_432_ = lean_ctor_get(v_v_408_, 23);
v_nsmulFn_433_ = lean_ctor_get(v_v_408_, 24);
v_zsmulFn_x3f_434_ = lean_ctor_get(v_v_408_, 25);
v_nsmulFn_x3f_435_ = lean_ctor_get(v_v_408_, 26);
v_homomulFn_x3f_436_ = lean_ctor_get(v_v_408_, 27);
v_subFn_437_ = lean_ctor_get(v_v_408_, 28);
v_negFn_438_ = lean_ctor_get(v_v_408_, 29);
v_vars_439_ = lean_ctor_get(v_v_408_, 30);
v_varMap_440_ = lean_ctor_get(v_v_408_, 31);
v_lowers_441_ = lean_ctor_get(v_v_408_, 32);
v_uppers_442_ = lean_ctor_get(v_v_408_, 33);
v_diseqs_443_ = lean_ctor_get(v_v_408_, 34);
v_assignment_444_ = lean_ctor_get(v_v_408_, 35);
v_caseSplits_445_ = lean_ctor_get_uint8(v_v_408_, sizeof(void*)*42);
v_conflict_x3f_446_ = lean_ctor_get(v_v_408_, 36);
v_diseqSplits_447_ = lean_ctor_get(v_v_408_, 37);
v_elimEqs_448_ = lean_ctor_get(v_v_408_, 38);
v_elimStack_449_ = lean_ctor_get(v_v_408_, 39);
v_occurs_450_ = lean_ctor_get(v_v_408_, 40);
v_ignored_451_ = lean_ctor_get(v_v_408_, 41);
v_isSharedCheck_465_ = !lean_is_exclusive(v_v_408_);
if (v_isSharedCheck_465_ == 0)
{
v___x_453_ = v_v_408_;
v_isShared_454_ = v_isSharedCheck_465_;
goto v_resetjp_452_;
}
else
{
lean_inc(v_ignored_451_);
lean_inc(v_occurs_450_);
lean_inc(v_elimStack_449_);
lean_inc(v_elimEqs_448_);
lean_inc(v_diseqSplits_447_);
lean_inc(v_conflict_x3f_446_);
lean_inc(v_assignment_444_);
lean_inc(v_diseqs_443_);
lean_inc(v_uppers_442_);
lean_inc(v_lowers_441_);
lean_inc(v_varMap_440_);
lean_inc(v_vars_439_);
lean_inc(v_negFn_438_);
lean_inc(v_subFn_437_);
lean_inc(v_homomulFn_x3f_436_);
lean_inc(v_nsmulFn_x3f_435_);
lean_inc(v_zsmulFn_x3f_434_);
lean_inc(v_nsmulFn_433_);
lean_inc(v_zsmulFn_432_);
lean_inc(v_addFn_431_);
lean_inc(v_ltFn_x3f_430_);
lean_inc(v_leFn_x3f_429_);
lean_inc(v_one_x3f_428_);
lean_inc(v_ofNatZero_427_);
lean_inc(v_zero_426_);
lean_inc(v_charInst_x3f_425_);
lean_inc(v_fieldInst_x3f_424_);
lean_inc(v_orderedRingInst_x3f_423_);
lean_inc(v_commRingInst_x3f_422_);
lean_inc(v_ringInst_x3f_421_);
lean_inc(v_noNatDivInst_x3f_420_);
lean_inc(v_isLinearInst_x3f_419_);
lean_inc(v_orderedAddInst_x3f_418_);
lean_inc(v_isPreorderInst_x3f_417_);
lean_inc(v_lawfulOrderLTInst_x3f_416_);
lean_inc(v_ltInst_x3f_415_);
lean_inc(v_leInst_x3f_414_);
lean_inc(v_intModuleInst_413_);
lean_inc(v_u_412_);
lean_inc(v_type_411_);
lean_inc(v_ringId_x3f_410_);
lean_inc(v_id_409_);
lean_dec(v_v_408_);
v___x_453_ = lean_box(0);
v_isShared_454_ = v_isSharedCheck_465_;
goto v_resetjp_452_;
}
v_resetjp_452_:
{
lean_object* v___x_455_; lean_object* v_xs_x27_456_; lean_object* v___x_457_; lean_object* v___x_459_; 
v___x_455_ = lean_box(0);
v_xs_x27_456_ = lean_array_fset(v_structs_395_, v_a_391_, v___x_455_);
v___x_457_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne_spec__0(v_p_392_, v_a_391_, v___x_403_, v_lowers_441_, v_one_393_);
if (v_isShared_454_ == 0)
{
lean_ctor_set(v___x_453_, 32, v___x_457_);
v___x_459_ = v___x_453_;
goto v_reusejp_458_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v_id_409_);
lean_ctor_set(v_reuseFailAlloc_464_, 1, v_ringId_x3f_410_);
lean_ctor_set(v_reuseFailAlloc_464_, 2, v_type_411_);
lean_ctor_set(v_reuseFailAlloc_464_, 3, v_u_412_);
lean_ctor_set(v_reuseFailAlloc_464_, 4, v_intModuleInst_413_);
lean_ctor_set(v_reuseFailAlloc_464_, 5, v_leInst_x3f_414_);
lean_ctor_set(v_reuseFailAlloc_464_, 6, v_ltInst_x3f_415_);
lean_ctor_set(v_reuseFailAlloc_464_, 7, v_lawfulOrderLTInst_x3f_416_);
lean_ctor_set(v_reuseFailAlloc_464_, 8, v_isPreorderInst_x3f_417_);
lean_ctor_set(v_reuseFailAlloc_464_, 9, v_orderedAddInst_x3f_418_);
lean_ctor_set(v_reuseFailAlloc_464_, 10, v_isLinearInst_x3f_419_);
lean_ctor_set(v_reuseFailAlloc_464_, 11, v_noNatDivInst_x3f_420_);
lean_ctor_set(v_reuseFailAlloc_464_, 12, v_ringInst_x3f_421_);
lean_ctor_set(v_reuseFailAlloc_464_, 13, v_commRingInst_x3f_422_);
lean_ctor_set(v_reuseFailAlloc_464_, 14, v_orderedRingInst_x3f_423_);
lean_ctor_set(v_reuseFailAlloc_464_, 15, v_fieldInst_x3f_424_);
lean_ctor_set(v_reuseFailAlloc_464_, 16, v_charInst_x3f_425_);
lean_ctor_set(v_reuseFailAlloc_464_, 17, v_zero_426_);
lean_ctor_set(v_reuseFailAlloc_464_, 18, v_ofNatZero_427_);
lean_ctor_set(v_reuseFailAlloc_464_, 19, v_one_x3f_428_);
lean_ctor_set(v_reuseFailAlloc_464_, 20, v_leFn_x3f_429_);
lean_ctor_set(v_reuseFailAlloc_464_, 21, v_ltFn_x3f_430_);
lean_ctor_set(v_reuseFailAlloc_464_, 22, v_addFn_431_);
lean_ctor_set(v_reuseFailAlloc_464_, 23, v_zsmulFn_432_);
lean_ctor_set(v_reuseFailAlloc_464_, 24, v_nsmulFn_433_);
lean_ctor_set(v_reuseFailAlloc_464_, 25, v_zsmulFn_x3f_434_);
lean_ctor_set(v_reuseFailAlloc_464_, 26, v_nsmulFn_x3f_435_);
lean_ctor_set(v_reuseFailAlloc_464_, 27, v_homomulFn_x3f_436_);
lean_ctor_set(v_reuseFailAlloc_464_, 28, v_subFn_437_);
lean_ctor_set(v_reuseFailAlloc_464_, 29, v_negFn_438_);
lean_ctor_set(v_reuseFailAlloc_464_, 30, v_vars_439_);
lean_ctor_set(v_reuseFailAlloc_464_, 31, v_varMap_440_);
lean_ctor_set(v_reuseFailAlloc_464_, 32, v___x_457_);
lean_ctor_set(v_reuseFailAlloc_464_, 33, v_uppers_442_);
lean_ctor_set(v_reuseFailAlloc_464_, 34, v_diseqs_443_);
lean_ctor_set(v_reuseFailAlloc_464_, 35, v_assignment_444_);
lean_ctor_set(v_reuseFailAlloc_464_, 36, v_conflict_x3f_446_);
lean_ctor_set(v_reuseFailAlloc_464_, 37, v_diseqSplits_447_);
lean_ctor_set(v_reuseFailAlloc_464_, 38, v_elimEqs_448_);
lean_ctor_set(v_reuseFailAlloc_464_, 39, v_elimStack_449_);
lean_ctor_set(v_reuseFailAlloc_464_, 40, v_occurs_450_);
lean_ctor_set(v_reuseFailAlloc_464_, 41, v_ignored_451_);
lean_ctor_set_uint8(v_reuseFailAlloc_464_, sizeof(void*)*42, v_caseSplits_445_);
v___x_459_ = v_reuseFailAlloc_464_;
goto v_reusejp_458_;
}
v_reusejp_458_:
{
lean_object* v___x_460_; lean_object* v___x_462_; 
v___x_460_ = lean_array_fset(v_xs_x27_456_, v_a_391_, v___x_459_);
if (v_isShared_407_ == 0)
{
lean_ctor_set(v___x_406_, 0, v___x_460_);
v___x_462_ = v___x_406_;
goto v_reusejp_461_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v___x_460_);
lean_ctor_set(v_reuseFailAlloc_463_, 1, v_typeIdOf_396_);
lean_ctor_set(v_reuseFailAlloc_463_, 2, v_exprToStructId_397_);
lean_ctor_set(v_reuseFailAlloc_463_, 3, v_exprToStructIdEntries_398_);
lean_ctor_set(v_reuseFailAlloc_463_, 4, v_forbiddenNatModules_399_);
lean_ctor_set(v_reuseFailAlloc_463_, 5, v_natStructs_400_);
lean_ctor_set(v_reuseFailAlloc_463_, 6, v_natTypeIdOf_401_);
lean_ctor_set(v_reuseFailAlloc_463_, 7, v_exprToNatStructId_402_);
v___x_462_ = v_reuseFailAlloc_463_;
goto v_reusejp_461_;
}
v_reusejp_461_:
{
return v___x_462_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___lam__0___boxed(lean_object* v_a_475_, lean_object* v_p_476_, lean_object* v_one_477_, lean_object* v_s_478_){
_start:
{
lean_object* v_res_479_; 
v_res_479_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___lam__0(v_a_475_, v_p_476_, v_one_477_, v_s_478_);
lean_dec(v_one_477_);
lean_dec(v_a_475_);
return v_res_479_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___closed__0(void){
_start:
{
lean_object* v___x_480_; lean_object* v___x_481_; 
v___x_480_ = lean_unsigned_to_nat(1u);
v___x_481_ = lean_nat_to_int(v___x_480_);
return v___x_481_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___closed__1(void){
_start:
{
lean_object* v___x_482_; lean_object* v___x_483_; 
v___x_482_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___closed__0);
v___x_483_ = lean_int_neg(v___x_482_);
return v___x_483_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg(lean_object* v_one_484_, lean_object* v_a_485_, lean_object* v_a_486_){
_start:
{
lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v_p_490_; lean_object* v___f_491_; lean_object* v___x_492_; 
v___x_488_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___closed__1);
v___x_489_ = lean_box(0);
lean_inc(v_one_484_);
v_p_490_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_p_490_, 0, v___x_488_);
lean_ctor_set(v_p_490_, 1, v_one_484_);
lean_ctor_set(v_p_490_, 2, v___x_489_);
lean_inc(v_a_485_);
v___f_491_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_491_, 0, v_a_485_);
lean_closure_set(v___f_491_, 1, v_p_490_);
lean_closure_set(v___f_491_, 2, v_one_484_);
v___x_492_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_492_, v___f_491_, v_a_486_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___boxed(lean_object* v_one_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_){
_start:
{
lean_object* v_res_499_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg(v_one_495_, v_a_496_, v_a_497_);
v_res_499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_499_, 0, _res.v0);
}
lean_dec(v_a_497_);
lean_dec(v_a_496_);
return v_res_499_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne(lean_object* v_one_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg(v_one_500_, v_a_501_, v_a_502_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___boxed(lean_object* v_one_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_){
_start:
{
lean_object* v_res_528_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne(v_one_515_, v_a_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_);
v_res_528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_528_, 0, _res.v0);
}
lean_dec(v_a_526_);
lean_dec_ref(v_a_525_);
lean_dec(v_a_524_);
lean_dec_ref(v_a_523_);
lean_dec(v_a_522_);
lean_dec_ref(v_a_521_);
lean_dec(v_a_520_);
lean_dec_ref(v_a_519_);
lean_dec(v_a_518_);
lean_dec(v_a_517_);
lean_dec(v_a_516_);
return v_res_528_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne_spec__0_spec__0(lean_object* v_p_529_, lean_object* v_x_530_, size_t v_x_531_, size_t v_x_532_){
_start:
{
if (lean_ptr_tag(v_x_530_) == 0)
{
lean_object* v_cs_533_; size_t v_j_534_; lean_object* v___x_535_; lean_object* v___x_536_; uint8_t v___x_537_; 
v_cs_533_ = lean_ctor_get(v_x_530_, 0);
v_j_534_ = lean_usize_shift_right(v_x_531_, v_x_532_);
v___x_535_ = lean_usize_to_nat(v_j_534_);
v___x_536_ = lean_array_get_size(v_cs_533_);
v___x_537_ = lean_nat_dec_lt(v___x_535_, v___x_536_);
if (v___x_537_ == 0)
{
lean_dec(v___x_535_);
lean_dec(v_p_529_);
return v_x_530_;
}
else
{
lean_object* v___x_539_; uint8_t v_isShared_540_; uint8_t v_isSharedCheck_556_; 
lean_inc_ref(v_cs_533_);
v_isSharedCheck_556_ = !lean_is_exclusive(v_x_530_);
if (v_isSharedCheck_556_ == 0)
{
lean_object* v_unused_557_; 
v_unused_557_ = lean_ctor_get(v_x_530_, 0);
lean_dec(v_unused_557_);
v___x_539_ = v_x_530_;
v_isShared_540_ = v_isSharedCheck_556_;
goto v_resetjp_538_;
}
else
{
lean_dec(v_x_530_);
v___x_539_ = lean_box(0);
v_isShared_540_ = v_isSharedCheck_556_;
goto v_resetjp_538_;
}
v_resetjp_538_:
{
size_t v___x_541_; size_t v___x_542_; size_t v___x_543_; size_t v_i_544_; size_t v___x_545_; size_t v_shift_546_; lean_object* v_xs_547_; lean_object* v_v_548_; lean_object* v___x_549_; lean_object* v_xs_x27_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_554_; 
v___x_541_ = ((size_t)1ULL);
v___x_542_ = lean_usize_shift_left(v___x_541_, v_x_532_);
v___x_543_ = lean_usize_sub(v___x_542_, v___x_541_);
v_i_544_ = lean_usize_land(v_x_531_, v___x_543_);
v___x_545_ = ((size_t)5ULL);
v_shift_546_ = lean_usize_sub(v_x_532_, v___x_545_);
v_xs_547_ = lean_ensure_exclusive_array(v_cs_533_);
v_v_548_ = lean_array_fget_borrowed(v_xs_547_, v___x_535_);
v___x_549_ = lean_box(0);
v_xs_x27_550_ = lean_array_fset_exclusive_no_dec(v_xs_547_, v___x_535_, v___x_549_);
v___x_551_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne_spec__0_spec__0(v_p_529_, v_v_548_, v_i_544_, v_shift_546_);
v___x_552_ = lean_array_fset(v_xs_x27_550_, v___x_535_, v___x_551_);
lean_dec(v___x_535_);
if (v_isShared_540_ == 0)
{
lean_ctor_set(v___x_539_, 0, v___x_552_);
v___x_554_ = v___x_539_;
goto v_reusejp_553_;
}
else
{
lean_object* v_reuseFailAlloc_555_; 
v_reuseFailAlloc_555_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_555_, 0, v___x_552_);
v___x_554_ = v_reuseFailAlloc_555_;
goto v_reusejp_553_;
}
v_reusejp_553_:
{
return v___x_554_;
}
}
}
}
else
{
lean_object* v_vs_558_; lean_object* v___x_559_; lean_object* v___x_560_; uint8_t v___x_561_; 
v_vs_558_ = lean_ctor_get(v_x_530_, 0);
v___x_559_ = lean_usize_to_nat(v_x_531_);
v___x_560_ = lean_array_get_size(v_vs_558_);
v___x_561_ = lean_nat_dec_lt(v___x_559_, v___x_560_);
if (v___x_561_ == 0)
{
lean_dec(v___x_559_);
lean_dec(v_p_529_);
return v_x_530_;
}
else
{
lean_object* v___x_563_; uint8_t v_isShared_564_; uint8_t v_isSharedCheck_576_; 
lean_inc_ref(v_vs_558_);
v_isSharedCheck_576_ = !lean_is_exclusive(v_x_530_);
if (v_isSharedCheck_576_ == 0)
{
lean_object* v_unused_577_; 
v_unused_577_ = lean_ctor_get(v_x_530_, 0);
lean_dec(v_unused_577_);
v___x_563_ = v_x_530_;
v_isShared_564_ = v_isSharedCheck_576_;
goto v_resetjp_562_;
}
else
{
lean_dec(v_x_530_);
v___x_563_ = lean_box(0);
v_isShared_564_ = v_isSharedCheck_576_;
goto v_resetjp_562_;
}
v_resetjp_562_:
{
lean_object* v_xs_565_; lean_object* v_v_566_; lean_object* v___x_567_; lean_object* v_xs_x27_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_574_; 
v_xs_565_ = lean_ensure_exclusive_array(v_vs_558_);
v_v_566_ = lean_array_fget_borrowed(v_xs_565_, v___x_559_);
v___x_567_ = lean_box(0);
v_xs_x27_568_ = lean_array_fset_exclusive_no_dec(v_xs_565_, v___x_559_, v___x_567_);
v___x_569_ = lean_box(6);
v___x_570_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_570_, 0, v_p_529_);
lean_ctor_set(v___x_570_, 1, v___x_569_);
v___x_571_ = l_Lean_PersistentArray_push___redArg(v_v_566_, v___x_570_);
v___x_572_ = lean_array_fset(v_xs_x27_568_, v___x_559_, v___x_571_);
lean_dec(v___x_559_);
if (v_isShared_564_ == 0)
{
lean_ctor_set(v___x_563_, 0, v___x_572_);
v___x_574_ = v___x_563_;
goto v_reusejp_573_;
}
else
{
lean_object* v_reuseFailAlloc_575_; 
v_reuseFailAlloc_575_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_575_, 0, v___x_572_);
v___x_574_ = v_reuseFailAlloc_575_;
goto v_reusejp_573_;
}
v_reusejp_573_:
{
return v___x_574_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne_spec__0_spec__0___boxed(lean_object* v_p_578_, lean_object* v_x_579_, lean_object* v_x_580_, lean_object* v_x_581_){
_start:
{
size_t v_x_266__boxed_582_; size_t v_x_267__boxed_583_; lean_object* v_res_584_; 
v_x_266__boxed_582_ = lean_unbox_usize(v_x_580_);
lean_dec(v_x_580_);
v_x_267__boxed_583_ = lean_unbox_usize(v_x_581_);
lean_dec(v_x_581_);
v_res_584_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne_spec__0_spec__0(v_p_578_, v_x_579_, v_x_266__boxed_582_, v_x_267__boxed_583_);
return v_res_584_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne_spec__0(lean_object* v_p_585_, lean_object* v_t_586_, lean_object* v_i_587_){
_start:
{
lean_object* v_root_588_; lean_object* v_tail_589_; lean_object* v_size_590_; size_t v_shift_591_; lean_object* v_tailOff_592_; lean_object* v___x_594_; uint8_t v_isShared_595_; uint8_t v_isSharedCheck_619_; 
v_root_588_ = lean_ctor_get(v_t_586_, 0);
v_tail_589_ = lean_ctor_get(v_t_586_, 1);
v_size_590_ = lean_ctor_get(v_t_586_, 2);
v_shift_591_ = lean_ctor_get_usize(v_t_586_, 4);
v_tailOff_592_ = lean_ctor_get(v_t_586_, 3);
v_isSharedCheck_619_ = !lean_is_exclusive(v_t_586_);
if (v_isSharedCheck_619_ == 0)
{
v___x_594_ = v_t_586_;
v_isShared_595_ = v_isSharedCheck_619_;
goto v_resetjp_593_;
}
else
{
lean_inc(v_tailOff_592_);
lean_inc(v_size_590_);
lean_inc(v_tail_589_);
lean_inc(v_root_588_);
lean_dec(v_t_586_);
v___x_594_ = lean_box(0);
v_isShared_595_ = v_isSharedCheck_619_;
goto v_resetjp_593_;
}
v_resetjp_593_:
{
uint8_t v___x_596_; 
v___x_596_ = lean_nat_dec_le(v_tailOff_592_, v_i_587_);
if (v___x_596_ == 0)
{
size_t v___x_597_; lean_object* v___x_598_; lean_object* v___x_600_; 
v___x_597_ = lean_usize_of_nat(v_i_587_);
v___x_598_ = l_Lean_PersistentArray_modifyAux___at___00Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne_spec__0_spec__0(v_p_585_, v_root_588_, v___x_597_, v_shift_591_);
if (v_isShared_595_ == 0)
{
lean_ctor_set(v___x_594_, 0, v___x_598_);
v___x_600_ = v___x_594_;
goto v_reusejp_599_;
}
else
{
lean_object* v_reuseFailAlloc_601_; 
v_reuseFailAlloc_601_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_601_, 0, v___x_598_);
lean_ctor_set(v_reuseFailAlloc_601_, 1, v_tail_589_);
lean_ctor_set(v_reuseFailAlloc_601_, 2, v_size_590_);
lean_ctor_set(v_reuseFailAlloc_601_, 3, v_tailOff_592_);
lean_ctor_set_usize(v_reuseFailAlloc_601_, 4, v_shift_591_);
v___x_600_ = v_reuseFailAlloc_601_;
goto v_reusejp_599_;
}
v_reusejp_599_:
{
return v___x_600_;
}
}
else
{
lean_object* v___x_602_; lean_object* v___x_603_; uint8_t v___x_604_; 
v___x_602_ = lean_nat_sub(v_i_587_, v_tailOff_592_);
v___x_603_ = lean_array_get_size(v_tail_589_);
v___x_604_ = lean_nat_dec_lt(v___x_602_, v___x_603_);
if (v___x_604_ == 0)
{
lean_object* v___x_606_; 
lean_dec(v___x_602_);
lean_dec(v_p_585_);
if (v_isShared_595_ == 0)
{
v___x_606_ = v___x_594_;
goto v_reusejp_605_;
}
else
{
lean_object* v_reuseFailAlloc_607_; 
v_reuseFailAlloc_607_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_607_, 0, v_root_588_);
lean_ctor_set(v_reuseFailAlloc_607_, 1, v_tail_589_);
lean_ctor_set(v_reuseFailAlloc_607_, 2, v_size_590_);
lean_ctor_set(v_reuseFailAlloc_607_, 3, v_tailOff_592_);
lean_ctor_set_usize(v_reuseFailAlloc_607_, 4, v_shift_591_);
v___x_606_ = v_reuseFailAlloc_607_;
goto v_reusejp_605_;
}
v_reusejp_605_:
{
return v___x_606_;
}
}
else
{
lean_object* v_xs_608_; lean_object* v_v_609_; lean_object* v___x_610_; lean_object* v_xs_x27_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_617_; 
v_xs_608_ = lean_ensure_exclusive_array(v_tail_589_);
v_v_609_ = lean_array_fget_borrowed(v_xs_608_, v___x_602_);
v___x_610_ = lean_box(0);
v_xs_x27_611_ = lean_array_fset_exclusive_no_dec(v_xs_608_, v___x_602_, v___x_610_);
v___x_612_ = lean_box(6);
v___x_613_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_613_, 0, v_p_585_);
lean_ctor_set(v___x_613_, 1, v___x_612_);
v___x_614_ = l_Lean_PersistentArray_push___redArg(v_v_609_, v___x_613_);
v___x_615_ = lean_array_fset(v_xs_x27_611_, v___x_602_, v___x_614_);
lean_dec(v___x_602_);
if (v_isShared_595_ == 0)
{
lean_ctor_set(v___x_594_, 1, v___x_615_);
v___x_617_ = v___x_594_;
goto v_reusejp_616_;
}
else
{
lean_object* v_reuseFailAlloc_618_; 
v_reuseFailAlloc_618_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v_reuseFailAlloc_618_, 0, v_root_588_);
lean_ctor_set(v_reuseFailAlloc_618_, 1, v___x_615_);
lean_ctor_set(v_reuseFailAlloc_618_, 2, v_size_590_);
lean_ctor_set(v_reuseFailAlloc_618_, 3, v_tailOff_592_);
lean_ctor_set_usize(v_reuseFailAlloc_618_, 4, v_shift_591_);
v___x_617_ = v_reuseFailAlloc_618_;
goto v_reusejp_616_;
}
v_reusejp_616_:
{
return v___x_617_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne_spec__0___boxed(lean_object* v_p_620_, lean_object* v_t_621_, lean_object* v_i_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne_spec__0(v_p_620_, v_t_621_, v_i_622_);
lean_dec(v_i_622_);
return v_res_623_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___redArg___lam__0(lean_object* v_a_624_, lean_object* v_p_625_, lean_object* v_one_626_, lean_object* v_s_627_){
_start:
{
lean_object* v_structs_628_; lean_object* v_typeIdOf_629_; lean_object* v_exprToStructId_630_; lean_object* v_exprToStructIdEntries_631_; lean_object* v_forbiddenNatModules_632_; lean_object* v_natStructs_633_; lean_object* v_natTypeIdOf_634_; lean_object* v_exprToNatStructId_635_; lean_object* v___x_636_; uint8_t v___x_637_; 
v_structs_628_ = lean_ctor_get(v_s_627_, 0);
v_typeIdOf_629_ = lean_ctor_get(v_s_627_, 1);
v_exprToStructId_630_ = lean_ctor_get(v_s_627_, 2);
v_exprToStructIdEntries_631_ = lean_ctor_get(v_s_627_, 3);
v_forbiddenNatModules_632_ = lean_ctor_get(v_s_627_, 4);
v_natStructs_633_ = lean_ctor_get(v_s_627_, 5);
v_natTypeIdOf_634_ = lean_ctor_get(v_s_627_, 6);
v_exprToNatStructId_635_ = lean_ctor_get(v_s_627_, 7);
v___x_636_ = lean_array_get_size(v_structs_628_);
v___x_637_ = lean_nat_dec_lt(v_a_624_, v___x_636_);
if (v___x_637_ == 0)
{
lean_dec(v_p_625_);
return v_s_627_;
}
else
{
lean_object* v___x_639_; uint8_t v_isShared_640_; uint8_t v_isSharedCheck_699_; 
lean_inc_ref(v_exprToNatStructId_635_);
lean_inc_ref(v_natTypeIdOf_634_);
lean_inc_ref(v_natStructs_633_);
lean_inc_ref(v_forbiddenNatModules_632_);
lean_inc_ref(v_exprToStructIdEntries_631_);
lean_inc_ref(v_exprToStructId_630_);
lean_inc_ref(v_typeIdOf_629_);
lean_inc_ref(v_structs_628_);
v_isSharedCheck_699_ = !lean_is_exclusive(v_s_627_);
if (v_isSharedCheck_699_ == 0)
{
lean_object* v_unused_700_; lean_object* v_unused_701_; lean_object* v_unused_702_; lean_object* v_unused_703_; lean_object* v_unused_704_; lean_object* v_unused_705_; lean_object* v_unused_706_; lean_object* v_unused_707_; 
v_unused_700_ = lean_ctor_get(v_s_627_, 7);
lean_dec(v_unused_700_);
v_unused_701_ = lean_ctor_get(v_s_627_, 6);
lean_dec(v_unused_701_);
v_unused_702_ = lean_ctor_get(v_s_627_, 5);
lean_dec(v_unused_702_);
v_unused_703_ = lean_ctor_get(v_s_627_, 4);
lean_dec(v_unused_703_);
v_unused_704_ = lean_ctor_get(v_s_627_, 3);
lean_dec(v_unused_704_);
v_unused_705_ = lean_ctor_get(v_s_627_, 2);
lean_dec(v_unused_705_);
v_unused_706_ = lean_ctor_get(v_s_627_, 1);
lean_dec(v_unused_706_);
v_unused_707_ = lean_ctor_get(v_s_627_, 0);
lean_dec(v_unused_707_);
v___x_639_ = v_s_627_;
v_isShared_640_ = v_isSharedCheck_699_;
goto v_resetjp_638_;
}
else
{
lean_dec(v_s_627_);
v___x_639_ = lean_box(0);
v_isShared_640_ = v_isSharedCheck_699_;
goto v_resetjp_638_;
}
v_resetjp_638_:
{
lean_object* v_v_641_; lean_object* v_id_642_; lean_object* v_ringId_x3f_643_; lean_object* v_type_644_; lean_object* v_u_645_; lean_object* v_intModuleInst_646_; lean_object* v_leInst_x3f_647_; lean_object* v_ltInst_x3f_648_; lean_object* v_lawfulOrderLTInst_x3f_649_; lean_object* v_isPreorderInst_x3f_650_; lean_object* v_orderedAddInst_x3f_651_; lean_object* v_isLinearInst_x3f_652_; lean_object* v_noNatDivInst_x3f_653_; lean_object* v_ringInst_x3f_654_; lean_object* v_commRingInst_x3f_655_; lean_object* v_orderedRingInst_x3f_656_; lean_object* v_fieldInst_x3f_657_; lean_object* v_charInst_x3f_658_; lean_object* v_zero_659_; lean_object* v_ofNatZero_660_; lean_object* v_one_x3f_661_; lean_object* v_leFn_x3f_662_; lean_object* v_ltFn_x3f_663_; lean_object* v_addFn_664_; lean_object* v_zsmulFn_665_; lean_object* v_nsmulFn_666_; lean_object* v_zsmulFn_x3f_667_; lean_object* v_nsmulFn_x3f_668_; lean_object* v_homomulFn_x3f_669_; lean_object* v_subFn_670_; lean_object* v_negFn_671_; lean_object* v_vars_672_; lean_object* v_varMap_673_; lean_object* v_lowers_674_; lean_object* v_uppers_675_; lean_object* v_diseqs_676_; lean_object* v_assignment_677_; uint8_t v_caseSplits_678_; lean_object* v_conflict_x3f_679_; lean_object* v_diseqSplits_680_; lean_object* v_elimEqs_681_; lean_object* v_elimStack_682_; lean_object* v_occurs_683_; lean_object* v_ignored_684_; lean_object* v___x_686_; uint8_t v_isShared_687_; uint8_t v_isSharedCheck_698_; 
v_v_641_ = lean_array_fget(v_structs_628_, v_a_624_);
v_id_642_ = lean_ctor_get(v_v_641_, 0);
v_ringId_x3f_643_ = lean_ctor_get(v_v_641_, 1);
v_type_644_ = lean_ctor_get(v_v_641_, 2);
v_u_645_ = lean_ctor_get(v_v_641_, 3);
v_intModuleInst_646_ = lean_ctor_get(v_v_641_, 4);
v_leInst_x3f_647_ = lean_ctor_get(v_v_641_, 5);
v_ltInst_x3f_648_ = lean_ctor_get(v_v_641_, 6);
v_lawfulOrderLTInst_x3f_649_ = lean_ctor_get(v_v_641_, 7);
v_isPreorderInst_x3f_650_ = lean_ctor_get(v_v_641_, 8);
v_orderedAddInst_x3f_651_ = lean_ctor_get(v_v_641_, 9);
v_isLinearInst_x3f_652_ = lean_ctor_get(v_v_641_, 10);
v_noNatDivInst_x3f_653_ = lean_ctor_get(v_v_641_, 11);
v_ringInst_x3f_654_ = lean_ctor_get(v_v_641_, 12);
v_commRingInst_x3f_655_ = lean_ctor_get(v_v_641_, 13);
v_orderedRingInst_x3f_656_ = lean_ctor_get(v_v_641_, 14);
v_fieldInst_x3f_657_ = lean_ctor_get(v_v_641_, 15);
v_charInst_x3f_658_ = lean_ctor_get(v_v_641_, 16);
v_zero_659_ = lean_ctor_get(v_v_641_, 17);
v_ofNatZero_660_ = lean_ctor_get(v_v_641_, 18);
v_one_x3f_661_ = lean_ctor_get(v_v_641_, 19);
v_leFn_x3f_662_ = lean_ctor_get(v_v_641_, 20);
v_ltFn_x3f_663_ = lean_ctor_get(v_v_641_, 21);
v_addFn_664_ = lean_ctor_get(v_v_641_, 22);
v_zsmulFn_665_ = lean_ctor_get(v_v_641_, 23);
v_nsmulFn_666_ = lean_ctor_get(v_v_641_, 24);
v_zsmulFn_x3f_667_ = lean_ctor_get(v_v_641_, 25);
v_nsmulFn_x3f_668_ = lean_ctor_get(v_v_641_, 26);
v_homomulFn_x3f_669_ = lean_ctor_get(v_v_641_, 27);
v_subFn_670_ = lean_ctor_get(v_v_641_, 28);
v_negFn_671_ = lean_ctor_get(v_v_641_, 29);
v_vars_672_ = lean_ctor_get(v_v_641_, 30);
v_varMap_673_ = lean_ctor_get(v_v_641_, 31);
v_lowers_674_ = lean_ctor_get(v_v_641_, 32);
v_uppers_675_ = lean_ctor_get(v_v_641_, 33);
v_diseqs_676_ = lean_ctor_get(v_v_641_, 34);
v_assignment_677_ = lean_ctor_get(v_v_641_, 35);
v_caseSplits_678_ = lean_ctor_get_uint8(v_v_641_, sizeof(void*)*42);
v_conflict_x3f_679_ = lean_ctor_get(v_v_641_, 36);
v_diseqSplits_680_ = lean_ctor_get(v_v_641_, 37);
v_elimEqs_681_ = lean_ctor_get(v_v_641_, 38);
v_elimStack_682_ = lean_ctor_get(v_v_641_, 39);
v_occurs_683_ = lean_ctor_get(v_v_641_, 40);
v_ignored_684_ = lean_ctor_get(v_v_641_, 41);
v_isSharedCheck_698_ = !lean_is_exclusive(v_v_641_);
if (v_isSharedCheck_698_ == 0)
{
v___x_686_ = v_v_641_;
v_isShared_687_ = v_isSharedCheck_698_;
goto v_resetjp_685_;
}
else
{
lean_inc(v_ignored_684_);
lean_inc(v_occurs_683_);
lean_inc(v_elimStack_682_);
lean_inc(v_elimEqs_681_);
lean_inc(v_diseqSplits_680_);
lean_inc(v_conflict_x3f_679_);
lean_inc(v_assignment_677_);
lean_inc(v_diseqs_676_);
lean_inc(v_uppers_675_);
lean_inc(v_lowers_674_);
lean_inc(v_varMap_673_);
lean_inc(v_vars_672_);
lean_inc(v_negFn_671_);
lean_inc(v_subFn_670_);
lean_inc(v_homomulFn_x3f_669_);
lean_inc(v_nsmulFn_x3f_668_);
lean_inc(v_zsmulFn_x3f_667_);
lean_inc(v_nsmulFn_666_);
lean_inc(v_zsmulFn_665_);
lean_inc(v_addFn_664_);
lean_inc(v_ltFn_x3f_663_);
lean_inc(v_leFn_x3f_662_);
lean_inc(v_one_x3f_661_);
lean_inc(v_ofNatZero_660_);
lean_inc(v_zero_659_);
lean_inc(v_charInst_x3f_658_);
lean_inc(v_fieldInst_x3f_657_);
lean_inc(v_orderedRingInst_x3f_656_);
lean_inc(v_commRingInst_x3f_655_);
lean_inc(v_ringInst_x3f_654_);
lean_inc(v_noNatDivInst_x3f_653_);
lean_inc(v_isLinearInst_x3f_652_);
lean_inc(v_orderedAddInst_x3f_651_);
lean_inc(v_isPreorderInst_x3f_650_);
lean_inc(v_lawfulOrderLTInst_x3f_649_);
lean_inc(v_ltInst_x3f_648_);
lean_inc(v_leInst_x3f_647_);
lean_inc(v_intModuleInst_646_);
lean_inc(v_u_645_);
lean_inc(v_type_644_);
lean_inc(v_ringId_x3f_643_);
lean_inc(v_id_642_);
lean_dec(v_v_641_);
v___x_686_ = lean_box(0);
v_isShared_687_ = v_isSharedCheck_698_;
goto v_resetjp_685_;
}
v_resetjp_685_:
{
lean_object* v___x_688_; lean_object* v_xs_x27_689_; lean_object* v___x_690_; lean_object* v___x_692_; 
v___x_688_ = lean_box(0);
v_xs_x27_689_ = lean_array_fset(v_structs_628_, v_a_624_, v___x_688_);
v___x_690_ = l_Lean_PersistentArray_modify___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne_spec__0(v_p_625_, v_diseqs_676_, v_one_626_);
if (v_isShared_687_ == 0)
{
lean_ctor_set(v___x_686_, 34, v___x_690_);
v___x_692_ = v___x_686_;
goto v_reusejp_691_;
}
else
{
lean_object* v_reuseFailAlloc_697_; 
v_reuseFailAlloc_697_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v_reuseFailAlloc_697_, 0, v_id_642_);
lean_ctor_set(v_reuseFailAlloc_697_, 1, v_ringId_x3f_643_);
lean_ctor_set(v_reuseFailAlloc_697_, 2, v_type_644_);
lean_ctor_set(v_reuseFailAlloc_697_, 3, v_u_645_);
lean_ctor_set(v_reuseFailAlloc_697_, 4, v_intModuleInst_646_);
lean_ctor_set(v_reuseFailAlloc_697_, 5, v_leInst_x3f_647_);
lean_ctor_set(v_reuseFailAlloc_697_, 6, v_ltInst_x3f_648_);
lean_ctor_set(v_reuseFailAlloc_697_, 7, v_lawfulOrderLTInst_x3f_649_);
lean_ctor_set(v_reuseFailAlloc_697_, 8, v_isPreorderInst_x3f_650_);
lean_ctor_set(v_reuseFailAlloc_697_, 9, v_orderedAddInst_x3f_651_);
lean_ctor_set(v_reuseFailAlloc_697_, 10, v_isLinearInst_x3f_652_);
lean_ctor_set(v_reuseFailAlloc_697_, 11, v_noNatDivInst_x3f_653_);
lean_ctor_set(v_reuseFailAlloc_697_, 12, v_ringInst_x3f_654_);
lean_ctor_set(v_reuseFailAlloc_697_, 13, v_commRingInst_x3f_655_);
lean_ctor_set(v_reuseFailAlloc_697_, 14, v_orderedRingInst_x3f_656_);
lean_ctor_set(v_reuseFailAlloc_697_, 15, v_fieldInst_x3f_657_);
lean_ctor_set(v_reuseFailAlloc_697_, 16, v_charInst_x3f_658_);
lean_ctor_set(v_reuseFailAlloc_697_, 17, v_zero_659_);
lean_ctor_set(v_reuseFailAlloc_697_, 18, v_ofNatZero_660_);
lean_ctor_set(v_reuseFailAlloc_697_, 19, v_one_x3f_661_);
lean_ctor_set(v_reuseFailAlloc_697_, 20, v_leFn_x3f_662_);
lean_ctor_set(v_reuseFailAlloc_697_, 21, v_ltFn_x3f_663_);
lean_ctor_set(v_reuseFailAlloc_697_, 22, v_addFn_664_);
lean_ctor_set(v_reuseFailAlloc_697_, 23, v_zsmulFn_665_);
lean_ctor_set(v_reuseFailAlloc_697_, 24, v_nsmulFn_666_);
lean_ctor_set(v_reuseFailAlloc_697_, 25, v_zsmulFn_x3f_667_);
lean_ctor_set(v_reuseFailAlloc_697_, 26, v_nsmulFn_x3f_668_);
lean_ctor_set(v_reuseFailAlloc_697_, 27, v_homomulFn_x3f_669_);
lean_ctor_set(v_reuseFailAlloc_697_, 28, v_subFn_670_);
lean_ctor_set(v_reuseFailAlloc_697_, 29, v_negFn_671_);
lean_ctor_set(v_reuseFailAlloc_697_, 30, v_vars_672_);
lean_ctor_set(v_reuseFailAlloc_697_, 31, v_varMap_673_);
lean_ctor_set(v_reuseFailAlloc_697_, 32, v_lowers_674_);
lean_ctor_set(v_reuseFailAlloc_697_, 33, v_uppers_675_);
lean_ctor_set(v_reuseFailAlloc_697_, 34, v___x_690_);
lean_ctor_set(v_reuseFailAlloc_697_, 35, v_assignment_677_);
lean_ctor_set(v_reuseFailAlloc_697_, 36, v_conflict_x3f_679_);
lean_ctor_set(v_reuseFailAlloc_697_, 37, v_diseqSplits_680_);
lean_ctor_set(v_reuseFailAlloc_697_, 38, v_elimEqs_681_);
lean_ctor_set(v_reuseFailAlloc_697_, 39, v_elimStack_682_);
lean_ctor_set(v_reuseFailAlloc_697_, 40, v_occurs_683_);
lean_ctor_set(v_reuseFailAlloc_697_, 41, v_ignored_684_);
lean_ctor_set_uint8(v_reuseFailAlloc_697_, sizeof(void*)*42, v_caseSplits_678_);
v___x_692_ = v_reuseFailAlloc_697_;
goto v_reusejp_691_;
}
v_reusejp_691_:
{
lean_object* v___x_693_; lean_object* v___x_695_; 
v___x_693_ = lean_array_fset(v_xs_x27_689_, v_a_624_, v___x_692_);
if (v_isShared_640_ == 0)
{
lean_ctor_set(v___x_639_, 0, v___x_693_);
v___x_695_ = v___x_639_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_696_; 
v_reuseFailAlloc_696_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_696_, 0, v___x_693_);
lean_ctor_set(v_reuseFailAlloc_696_, 1, v_typeIdOf_629_);
lean_ctor_set(v_reuseFailAlloc_696_, 2, v_exprToStructId_630_);
lean_ctor_set(v_reuseFailAlloc_696_, 3, v_exprToStructIdEntries_631_);
lean_ctor_set(v_reuseFailAlloc_696_, 4, v_forbiddenNatModules_632_);
lean_ctor_set(v_reuseFailAlloc_696_, 5, v_natStructs_633_);
lean_ctor_set(v_reuseFailAlloc_696_, 6, v_natTypeIdOf_634_);
lean_ctor_set(v_reuseFailAlloc_696_, 7, v_exprToNatStructId_635_);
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
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___redArg___lam__0___boxed(lean_object* v_a_708_, lean_object* v_p_709_, lean_object* v_one_710_, lean_object* v_s_711_){
_start:
{
lean_object* v_res_712_; 
v_res_712_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___redArg___lam__0(v_a_708_, v_p_709_, v_one_710_, v_s_711_);
lean_dec(v_one_710_);
lean_dec(v_a_708_);
return v_res_712_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___redArg(lean_object* v_one_713_, lean_object* v_a_714_, lean_object* v_a_715_){
_start:
{
lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v_p_719_; lean_object* v___f_720_; lean_object* v___x_721_; 
v___x_717_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg___closed__0);
v___x_718_ = lean_box(0);
lean_inc(v_one_713_);
v_p_719_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_p_719_, 0, v___x_717_);
lean_ctor_set(v_p_719_, 1, v_one_713_);
lean_ctor_set(v_p_719_, 2, v___x_718_);
lean_inc(v_a_714_);
v___f_720_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_720_, 0, v_a_714_);
lean_closure_set(v___f_720_, 1, v_p_719_);
lean_closure_set(v___f_720_, 2, v_one_713_);
v___x_721_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_721_, v___f_720_, v_a_715_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___redArg___boxed(lean_object* v_one_724_, lean_object* v_a_725_, lean_object* v_a_726_, lean_object* v_a_727_){
_start:
{
lean_object* v_res_728_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___redArg(v_one_724_, v_a_725_, v_a_726_);
v_res_728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_728_, 0, _res.v0);
}
lean_dec(v_a_726_);
lean_dec(v_a_725_);
return v_res_728_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne(lean_object* v_one_729_, lean_object* v_a_730_, lean_object* v_a_731_, lean_object* v_a_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___redArg(v_one_729_, v_a_730_, v_a_731_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___boxed(lean_object* v_one_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_, lean_object* v_a_755_, lean_object* v_a_756_){
_start:
{
lean_object* v_res_757_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne(v_one_744_, v_a_745_, v_a_746_, v_a_747_, v_a_748_, v_a_749_, v_a_750_, v_a_751_, v_a_752_, v_a_753_, v_a_754_, v_a_755_);
v_res_757_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_757_, 0, _res.v0);
}
lean_dec(v_a_755_);
lean_dec_ref(v_a_754_);
lean_dec(v_a_753_);
lean_dec_ref(v_a_752_);
lean_dec(v_a_751_);
lean_dec_ref(v_a_750_);
lean_dec(v_a_749_);
lean_dec_ref(v_a_748_);
lean_dec(v_a_747_);
lean_dec(v_a_746_);
lean_dec(v_a_745_);
return v_res_757_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_isNonTrivialIsCharInst(lean_object* v_isCharInst_x3f_758_){
_start:
{
if (!lean_is_scalar(v_isCharInst_x3f_758_))
{
lean_object* v_val_760_; lean_object* v_snd_761_; lean_object* v___x_762_; uint8_t v___x_763_; 
v_val_760_ = lean_ctor_get(v_isCharInst_x3f_758_, 0);
v_snd_761_ = lean_ctor_get(v_val_760_, 1);
v___x_762_ = lean_unsigned_to_nat(1u);
v___x_763_ = lean_nat_dec_eq(v_snd_761_, v___x_762_);
if (v___x_763_ == 0)
{
uint8_t v___x_764_; 
v___x_764_ = 1;
return v___x_764_;
}
else
{
uint8_t v___x_765_; 
v___x_765_ = 0;
return v___x_765_;
}
}
else
{
uint8_t v___x_759_; 
v___x_759_ = 0;
return v___x_759_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_isNonTrivialIsCharInst___boxed(lean_object* v_isCharInst_x3f_766_){
_start:
{
uint8_t v_res_767_; lean_object* v_r_768_; 
v_res_767_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_isNonTrivialIsCharInst(v_isCharInst_x3f_766_);
lean_dec(v_isCharInst_x3f_766_);
v_r_768_ = lean_box(v_res_767_);
return v_r_768_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getCommRingInst_x3f(lean_object* v_ringId_x3f_769_, lean_object* v_a_770_, lean_object* v_a_771_, lean_object* v_a_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_, lean_object* v_a_779_){
_start:
{
if (lean_obj_tag(v_ringId_x3f_769_) == 1)
{
lean_object* v_val_781_; lean_object* v___x_783_; uint8_t v_isShared_784_; uint8_t v_isSharedCheck_795_; 
v_val_781_ = lean_ctor_get(v_ringId_x3f_769_, 0);
v_isSharedCheck_795_ = !lean_is_exclusive(v_ringId_x3f_769_);
if (v_isSharedCheck_795_ == 0)
{
v___x_783_ = v_ringId_x3f_769_;
v_isShared_784_ = v_isSharedCheck_795_;
goto v_resetjp_782_;
}
else
{
lean_inc(v_val_781_);
lean_dec(v_ringId_x3f_769_);
v___x_783_ = lean_box(0);
v_isShared_784_ = v_isSharedCheck_795_;
goto v_resetjp_782_;
}
v_resetjp_782_:
{
uint8_t v___x_785_; lean_object* v___x_786_; lean_object* v___y_787_; uint8_t v___y_788_; 
v___x_785_ = 0;
v___x_786_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_786_, 0, v_val_781_);
lean_ctor_set_uint8(v___x_786_, sizeof(void*)*1, v___x_785_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_RingM_getCommRing(v___x_786_, v_a_770_, v_a_771_, v_a_772_, v_a_773_, v_a_774_, v_a_775_, v_a_776_, v_a_777_, v_a_778_, v_a_779_);
v___y_787_ = _res.v0;
v___y_788_ = _res.v1;
}
lean_dec_ref_known(v___x_786_, 1);
if (v___y_788_ == 0)
{
lean_object* v_commRingInst_789_; lean_object* v___x_791_; 
v_commRingInst_789_ = lean_ctor_get(v___y_787_, 6);
lean_inc_ref(v_commRingInst_789_);
lean_dec(v___y_787_);
if (v_isShared_784_ == 0)
{
lean_ctor_set(v___x_783_, 0, v_commRingInst_789_);
v___x_791_ = v___x_783_;
goto v_reusejp_790_;
}
else
{
lean_object* v_reuseFailAlloc_793_; 
v_reuseFailAlloc_793_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_793_, 0, v_commRingInst_789_);
v___x_791_ = v_reuseFailAlloc_793_;
goto v_reusejp_790_;
}
v_reusejp_790_:
{
uint8_t v_tag_792_; 
v_tag_792_ = 0;
struct lean_results_1 _res = {v___x_791_, v_tag_792_};
return _res;
}
}
else
{
uint8_t v_tag_794_; 
lean_del_object(v___x_783_);
v_tag_794_ = 1;
struct lean_results_1 _res = {v___y_787_, v_tag_794_};
return _res;
}
}
}
else
{
lean_object* v___x_796_; uint8_t v_tag_797_; 
lean_dec(v_ringId_x3f_769_);
v___x_796_ = lean_box(0);
v_tag_797_ = 0;
struct lean_results_1 _res = {v___x_796_, v_tag_797_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getCommRingInst_x3f___boxed(lean_object* v_ringId_x3f_798_, lean_object* v_a_799_, lean_object* v_a_800_, lean_object* v_a_801_, lean_object* v_a_802_, lean_object* v_a_803_, lean_object* v_a_804_, lean_object* v_a_805_, lean_object* v_a_806_, lean_object* v_a_807_, lean_object* v_a_808_, lean_object* v_a_809_){
_start:
{
lean_object* v_res_810_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getCommRingInst_x3f(v_ringId_x3f_798_, v_a_799_, v_a_800_, v_a_801_, v_a_802_, v_a_803_, v_a_804_, v_a_805_, v_a_806_, v_a_807_, v_a_808_);
v_res_810_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_810_, 0, _res.v0);
}
lean_dec(v_a_808_);
lean_dec_ref(v_a_807_);
lean_dec(v_a_806_);
lean_dec_ref(v_a_805_);
lean_dec(v_a_804_);
lean_dec_ref(v_a_803_);
lean_dec(v_a_802_);
lean_dec_ref(v_a_801_);
lean_dec(v_a_800_);
lean_dec(v_a_799_);
return v_res_810_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg(lean_object* v_u_825_, lean_object* v_type_826_, lean_object* v_commRingInst_x3f_827_, lean_object* v_a_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_){
_start:
{
if (lean_obj_tag(v_commRingInst_x3f_827_) == 1)
{
lean_object* v_val_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_847_; 
v_val_834_ = lean_ctor_get(v_commRingInst_x3f_827_, 0);
v_isSharedCheck_847_ = !lean_is_exclusive(v_commRingInst_x3f_827_);
if (v_isSharedCheck_847_ == 0)
{
v___x_836_ = v_commRingInst_x3f_827_;
v_isShared_837_ = v_isSharedCheck_847_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_val_834_);
lean_dec(v_commRingInst_x3f_827_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_847_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v___x_838_; lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; lean_object* v___x_844_; 
v___x_838_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__4));
v___x_839_ = lean_box(0);
v___x_840_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_840_, 0, v_u_825_);
lean_ctor_set(v___x_840_, 1, v___x_839_);
v___x_841_ = l_Lean_mkConst(v___x_838_, v___x_840_);
v___x_842_ = l_Lean_mkAppB(v___x_841_, v_type_826_, v_val_834_);
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 0, v___x_842_);
v___x_844_ = v___x_836_;
goto v_reusejp_843_;
}
else
{
lean_object* v_reuseFailAlloc_846_; 
v_reuseFailAlloc_846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_846_, 0, v___x_842_);
v___x_844_ = v_reuseFailAlloc_846_;
goto v_reusejp_843_;
}
v_reusejp_843_:
{
uint8_t v_tag_845_; 
v_tag_845_ = 0;
struct lean_results_1 _res = {v___x_844_, v_tag_845_};
return _res;
}
}
}
else
{
lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
lean_dec(v_commRingInst_x3f_827_);
v___x_848_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__6));
v___x_849_ = lean_box(0);
v___x_850_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_850_, 0, v_u_825_);
lean_ctor_set(v___x_850_, 1, v___x_849_);
v___x_851_ = l_Lean_mkConst(v___x_848_, v___x_850_);
v___x_852_ = l_Lean_Expr_app___override(v___x_851_, v_type_826_);
return l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_852_, v_a_828_, v_a_829_, v_a_830_, v_a_831_, v_a_832_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___boxed(lean_object* v_u_855_, lean_object* v_type_856_, lean_object* v_commRingInst_x3f_857_, lean_object* v_a_858_, lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_){
_start:
{
lean_object* v_res_864_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg(v_u_855_, v_type_856_, v_commRingInst_x3f_857_, v_a_858_, v_a_859_, v_a_860_, v_a_861_, v_a_862_);
v_res_864_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_864_, 0, _res.v0);
}
lean_dec(v_a_862_);
lean_dec_ref(v_a_861_);
lean_dec(v_a_860_);
lean_dec_ref(v_a_859_);
lean_dec(v_a_858_);
return v_res_864_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f(lean_object* v_u_865_, lean_object* v_type_866_, lean_object* v_commRingInst_x3f_867_, lean_object* v_a_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_, lean_object* v_a_875_, lean_object* v_a_876_, lean_object* v_a_877_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg(v_u_865_, v_type_866_, v_commRingInst_x3f_867_, v_a_873_, v_a_874_, v_a_875_, v_a_876_, v_a_877_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___boxed(lean_object* v_u_881_, lean_object* v_type_882_, lean_object* v_commRingInst_x3f_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_){
_start:
{
lean_object* v_res_895_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f(v_u_881_, v_type_882_, v_commRingInst_x3f_883_, v_a_884_, v_a_885_, v_a_886_, v_a_887_, v_a_888_, v_a_889_, v_a_890_, v_a_891_, v_a_892_, v_a_893_);
v_res_895_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_895_, 0, _res.v0);
}
lean_dec(v_a_893_);
lean_dec_ref(v_a_892_);
lean_dec(v_a_891_);
lean_dec_ref(v_a_890_);
lean_dec(v_a_889_);
lean_dec_ref(v_a_888_);
lean_dec(v_a_887_);
lean_dec_ref(v_a_886_);
lean_dec(v_a_885_);
lean_dec(v_a_884_);
return v_res_895_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg(lean_object* v_u_907_, lean_object* v_type_908_, lean_object* v_ringInst_x3f_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_){
_start:
{
if (lean_obj_tag(v_ringInst_x3f_909_) == 1)
{
lean_object* v_val_916_; lean_object* v___x_918_; uint8_t v_isShared_919_; uint8_t v_isSharedCheck_929_; 
v_val_916_ = lean_ctor_get(v_ringInst_x3f_909_, 0);
v_isSharedCheck_929_ = !lean_is_exclusive(v_ringInst_x3f_909_);
if (v_isSharedCheck_929_ == 0)
{
v___x_918_ = v_ringInst_x3f_909_;
v_isShared_919_ = v_isSharedCheck_929_;
goto v_resetjp_917_;
}
else
{
lean_inc(v_val_916_);
lean_dec(v_ringInst_x3f_909_);
v___x_918_ = lean_box(0);
v_isShared_919_ = v_isSharedCheck_929_;
goto v_resetjp_917_;
}
v_resetjp_917_:
{
lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_926_; 
v___x_920_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__1));
v___x_921_ = lean_box(0);
v___x_922_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_922_, 0, v_u_907_);
lean_ctor_set(v___x_922_, 1, v___x_921_);
v___x_923_ = l_Lean_mkConst(v___x_920_, v___x_922_);
v___x_924_ = l_Lean_mkAppB(v___x_923_, v_type_908_, v_val_916_);
if (v_isShared_919_ == 0)
{
lean_ctor_set(v___x_918_, 0, v___x_924_);
v___x_926_ = v___x_918_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_928_; 
v_reuseFailAlloc_928_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_928_, 0, v___x_924_);
v___x_926_ = v_reuseFailAlloc_928_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
uint8_t v_tag_927_; 
v_tag_927_ = 0;
struct lean_results_1 _res = {v___x_926_, v_tag_927_};
return _res;
}
}
}
else
{
lean_object* v___x_930_; lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; 
lean_dec(v_ringInst_x3f_909_);
v___x_930_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__3));
v___x_931_ = lean_box(0);
v___x_932_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_932_, 0, v_u_907_);
lean_ctor_set(v___x_932_, 1, v___x_931_);
v___x_933_ = l_Lean_mkConst(v___x_930_, v___x_932_);
v___x_934_ = l_Lean_Expr_app___override(v___x_933_, v_type_908_);
return l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_934_, v_a_910_, v_a_911_, v_a_912_, v_a_913_, v_a_914_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___boxed(lean_object* v_u_937_, lean_object* v_type_938_, lean_object* v_ringInst_x3f_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_){
_start:
{
lean_object* v_res_946_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg(v_u_937_, v_type_938_, v_ringInst_x3f_939_, v_a_940_, v_a_941_, v_a_942_, v_a_943_, v_a_944_);
v_res_946_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_946_, 0, _res.v0);
}
lean_dec(v_a_944_);
lean_dec_ref(v_a_943_);
lean_dec(v_a_942_);
lean_dec_ref(v_a_941_);
lean_dec(v_a_940_);
return v_res_946_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f(lean_object* v_u_947_, lean_object* v_type_948_, lean_object* v_ringInst_x3f_949_, lean_object* v_a_950_, lean_object* v_a_951_, lean_object* v_a_952_, lean_object* v_a_953_, lean_object* v_a_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg(v_u_947_, v_type_948_, v_ringInst_x3f_949_, v_a_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___boxed(lean_object* v_u_963_, lean_object* v_type_964_, lean_object* v_ringInst_x3f_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_, lean_object* v_a_972_, lean_object* v_a_973_, lean_object* v_a_974_, lean_object* v_a_975_, lean_object* v_a_976_){
_start:
{
lean_object* v_res_977_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f(v_u_963_, v_type_964_, v_ringInst_x3f_965_, v_a_966_, v_a_967_, v_a_968_, v_a_969_, v_a_970_, v_a_971_, v_a_972_, v_a_973_, v_a_974_, v_a_975_);
v_res_977_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_977_, 0, _res.v0);
}
lean_dec(v_a_975_);
lean_dec_ref(v_a_974_);
lean_dec(v_a_973_);
lean_dec_ref(v_a_972_);
lean_dec(v_a_971_);
lean_dec_ref(v_a_970_);
lean_dec(v_a_969_);
lean_dec_ref(v_a_968_);
lean_dec(v_a_967_);
lean_dec(v_a_966_);
return v_res_977_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg(lean_object* v_u_989_, lean_object* v_type_990_, lean_object* v_ringInst_x3f_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_, lean_object* v_a_995_, lean_object* v_a_996_){
_start:
{
if (lean_obj_tag(v_ringInst_x3f_991_) == 1)
{
lean_object* v_val_998_; lean_object* v___x_1000_; uint8_t v_isShared_1001_; uint8_t v_isSharedCheck_1011_; 
v_val_998_ = lean_ctor_get(v_ringInst_x3f_991_, 0);
v_isSharedCheck_1011_ = !lean_is_exclusive(v_ringInst_x3f_991_);
if (v_isSharedCheck_1011_ == 0)
{
v___x_1000_ = v_ringInst_x3f_991_;
v_isShared_1001_ = v_isSharedCheck_1011_;
goto v_resetjp_999_;
}
else
{
lean_inc(v_val_998_);
lean_dec(v_ringInst_x3f_991_);
v___x_1000_ = lean_box(0);
v_isShared_1001_ = v_isSharedCheck_1011_;
goto v_resetjp_999_;
}
v_resetjp_999_:
{
lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1008_; 
v___x_1002_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__1));
v___x_1003_ = lean_box(0);
v___x_1004_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1004_, 0, v_u_989_);
lean_ctor_set(v___x_1004_, 1, v___x_1003_);
v___x_1005_ = l_Lean_mkConst(v___x_1002_, v___x_1004_);
v___x_1006_ = l_Lean_mkAppB(v___x_1005_, v_type_990_, v_val_998_);
if (v_isShared_1001_ == 0)
{
lean_ctor_set(v___x_1000_, 0, v___x_1006_);
v___x_1008_ = v___x_1000_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v___x_1006_);
v___x_1008_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
uint8_t v_tag_1009_; 
v_tag_1009_ = 0;
struct lean_results_1 _res = {v___x_1008_, v_tag_1009_};
return _res;
}
}
}
else
{
lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; 
lean_dec(v_ringInst_x3f_991_);
v___x_1012_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___closed__3));
v___x_1013_ = lean_box(0);
v___x_1014_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1014_, 0, v_u_989_);
lean_ctor_set(v___x_1014_, 1, v___x_1013_);
v___x_1015_ = l_Lean_mkConst(v___x_1012_, v___x_1014_);
v___x_1016_ = l_Lean_Expr_app___override(v___x_1015_, v_type_990_);
return l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1016_, v_a_992_, v_a_993_, v_a_994_, v_a_995_, v_a_996_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg___boxed(lean_object* v_u_1019_, lean_object* v_type_1020_, lean_object* v_ringInst_x3f_1021_, lean_object* v_a_1022_, lean_object* v_a_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_, lean_object* v_a_1026_, lean_object* v_a_1027_){
_start:
{
lean_object* v_res_1028_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg(v_u_1019_, v_type_1020_, v_ringInst_x3f_1021_, v_a_1022_, v_a_1023_, v_a_1024_, v_a_1025_, v_a_1026_);
v_res_1028_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1028_, 0, _res.v0);
}
lean_dec(v_a_1026_);
lean_dec_ref(v_a_1025_);
lean_dec(v_a_1024_);
lean_dec_ref(v_a_1023_);
lean_dec(v_a_1022_);
return v_res_1028_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f(lean_object* v_u_1029_, lean_object* v_type_1030_, lean_object* v_ringInst_x3f_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg(v_u_1029_, v_type_1030_, v_ringInst_x3f_1031_, v_a_1037_, v_a_1038_, v_a_1039_, v_a_1040_, v_a_1041_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___boxed(lean_object* v_u_1045_, lean_object* v_type_1046_, lean_object* v_ringInst_x3f_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_){
_start:
{
lean_object* v_res_1059_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f(v_u_1045_, v_type_1046_, v_ringInst_x3f_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_);
v_res_1059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1059_, 0, _res.v0);
}
lean_dec(v_a_1057_);
lean_dec_ref(v_a_1056_);
lean_dec(v_a_1055_);
lean_dec_ref(v_a_1054_);
lean_dec(v_a_1053_);
lean_dec_ref(v_a_1052_);
lean_dec(v_a_1051_);
lean_dec_ref(v_a_1050_);
lean_dec(v_a_1049_);
lean_dec(v_a_1048_);
return v_res_1059_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f(lean_object* v_u_1067_, lean_object* v_type_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_){
_start:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___y_1085_; uint8_t v___y_1086_; 
v___x_1080_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__1));
v___x_1081_ = lean_box(0);
v___x_1082_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1082_, 0, v_u_1067_);
lean_ctor_set(v___x_1082_, 1, v___x_1081_);
lean_inc_ref(v___x_1082_);
v___x_1083_ = l_Lean_mkConst(v___x_1080_, v___x_1082_);
lean_inc_ref(v_type_1068_);
v___x_1084_ = l_Lean_Expr_app___override(v___x_1083_, v_type_1068_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1084_, v_a_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_);
v___y_1085_ = _res.v0;
v___y_1086_ = _res.v1;
}
if (v___y_1086_ == 0)
{
if (lean_obj_tag(v___y_1085_) == 1)
{
lean_object* v_val_1087_; lean_object* v___x_1089_; uint8_t v_isShared_1090_; uint8_t v_isSharedCheck_1119_; 
v_val_1087_ = lean_ctor_get(v___y_1085_, 0);
v_isSharedCheck_1119_ = !lean_is_exclusive(v___y_1085_);
if (v_isSharedCheck_1119_ == 0)
{
v___x_1089_ = v___y_1085_;
v_isShared_1090_ = v_isSharedCheck_1119_;
goto v_resetjp_1088_;
}
else
{
lean_inc(v_val_1087_);
lean_dec(v___y_1085_);
v___x_1089_ = lean_box(0);
v_isShared_1090_ = v_isSharedCheck_1119_;
goto v_resetjp_1088_;
}
v_resetjp_1088_:
{
lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___y_1094_; uint8_t v___y_1095_; 
v___x_1091_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___closed__3));
v___x_1092_ = l_Lean_mkConst(v___x_1091_, v___x_1082_);
lean_inc_ref(v_type_1068_);
v___x_1093_ = l_Lean_mkAppB(v___x_1092_, v_type_1068_, v_val_1087_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeConst(v___x_1093_, v_a_1069_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_, v_a_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_);
v___y_1094_ = _res.v0;
v___y_1095_ = _res.v1;
}
if (v___y_1095_ == 0)
{
lean_object* v___x_1101_; lean_object* v___y_1102_; uint8_t v___y_1103_; 
v___x_1101_ = lean_unsigned_to_nat(1u);
{
struct lean_results_1 _res = l_Lean_Meta_mkNumeral(v_type_1068_, v___x_1101_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_);
v___y_1102_ = _res.v0;
v___y_1103_ = _res.v1;
}
if (v___y_1103_ == 0)
{
lean_object* v___y_1104_; uint8_t v___y_1105_; 
lean_inc(v___y_1102_);
lean_inc(v___y_1094_);
{
struct lean_results_1 _res = l_Lean_Meta_isDefEqD(v___y_1094_, v___y_1102_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_);
v___y_1104_ = _res.v0;
v___y_1105_ = _res.v1;
}
if (v___y_1105_ == 0)
{
uint8_t v___x_1106_; 
v___x_1106_ = lean_unbox(v___y_1104_);
lean_dec(v___y_1104_);
if (v___x_1106_ == 0)
{
lean_object* v___y_1107_; uint8_t v___y_1108_; lean_object* v___y_1109_; uint8_t v___y_1110_; 
lean_inc(v___y_1094_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg(v___y_1094_, v___y_1102_);
v___y_1107_ = _res.v0;
v___y_1108_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_1073_);
v___y_1109_ = _res.v0;
v___y_1110_ = _res.v1;
}
if (v___y_1110_ == 0)
{
uint8_t v_verbose_1111_; 
v_verbose_1111_ = lean_ctor_get_uint8(v___y_1109_, 0);
lean_dec(v___y_1109_);
if (v_verbose_1111_ == 0)
{
lean_dec(v___y_1107_);
goto v___jp_1096_;
}
else
{
lean_object* v___y_1112_; uint8_t v___y_1113_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___y_1107_, v_a_1073_, v_a_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_);
v___y_1112_ = _res.v0;
v___y_1113_ = _res.v1;
}
if (v___y_1113_ == 0)
{
lean_dec(v___y_1112_);
goto v___jp_1096_;
}
else
{
uint8_t v_tag_1114_; 
lean_dec(v___y_1094_);
lean_del_object(v___x_1089_);
v_tag_1114_ = 1;
struct lean_results_1 _res = {v___y_1112_, v_tag_1114_};
return _res;
}
}
}
else
{
uint8_t v_tag_1115_; 
lean_dec(v___y_1107_);
lean_dec(v___y_1094_);
lean_del_object(v___x_1089_);
v_tag_1115_ = 1;
struct lean_results_1 _res = {v___y_1109_, v_tag_1115_};
return _res;
}
}
else
{
lean_dec(v___y_1102_);
goto v___jp_1096_;
}
}
else
{
uint8_t v_tag_1116_; 
lean_dec(v___y_1102_);
lean_dec(v___y_1094_);
lean_del_object(v___x_1089_);
v_tag_1116_ = 1;
struct lean_results_1 _res = {v___y_1104_, v_tag_1116_};
return _res;
}
}
else
{
uint8_t v_tag_1117_; 
lean_dec(v___y_1094_);
lean_del_object(v___x_1089_);
v_tag_1117_ = 1;
struct lean_results_1 _res = {v___y_1102_, v_tag_1117_};
return _res;
}
v___jp_1096_:
{
lean_object* v___x_1098_; 
if (v_isShared_1090_ == 0)
{
lean_ctor_set(v___x_1089_, 0, v___y_1094_);
v___x_1098_ = v___x_1089_;
goto v_reusejp_1097_;
}
else
{
lean_object* v_reuseFailAlloc_1100_; 
v_reuseFailAlloc_1100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1100_, 0, v___y_1094_);
v___x_1098_ = v_reuseFailAlloc_1100_;
goto v_reusejp_1097_;
}
v_reusejp_1097_:
{
uint8_t v_tag_1099_; 
v_tag_1099_ = 0;
struct lean_results_1 _res = {v___x_1098_, v_tag_1099_};
return _res;
}
}
}
else
{
uint8_t v_tag_1118_; 
lean_del_object(v___x_1089_);
lean_dec_ref(v_type_1068_);
v_tag_1118_ = 1;
struct lean_results_1 _res = {v___y_1094_, v_tag_1118_};
return _res;
}
}
}
else
{
lean_object* v___x_1120_; uint8_t v_tag_1121_; 
lean_dec(v___y_1085_);
lean_dec_ref_known(v___x_1082_, 2);
lean_dec_ref(v_type_1068_);
v___x_1120_ = lean_box(0);
v_tag_1121_ = 0;
struct lean_results_1 _res = {v___x_1120_, v_tag_1121_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_1082_, 2);
lean_dec_ref(v_type_1068_);
struct lean_results_1 _res = {v___y_1085_, v___y_1086_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f___boxed(lean_object* v_u_1122_, lean_object* v_type_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_){
_start:
{
lean_object* v_res_1135_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f(v_u_1122_, v_type_1123_, v_a_1124_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_, v_a_1133_);
v_res_1135_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1135_, 0, _res.v0);
}
lean_dec(v_a_1133_);
lean_dec_ref(v_a_1132_);
lean_dec(v_a_1131_);
lean_dec_ref(v_a_1130_);
lean_dec(v_a_1129_);
lean_dec_ref(v_a_1128_);
lean_dec(v_a_1127_);
lean_dec_ref(v_a_1126_);
lean_dec(v_a_1125_);
lean_dec(v_a_1124_);
return v_res_1135_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__3(void){
_start:
{
lean_object* v___x_1142_; lean_object* v___x_1143_; 
v___x_1142_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__2));
v___x_1143_ = l_Lean_stringToMessageData(v___x_1142_);
return v___x_1143_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg(lean_object* v_u_1144_, lean_object* v_type_1145_, lean_object* v_semiringInst_x3f_1146_, lean_object* v_leInst_x3f_1147_, lean_object* v_ltInst_x3f_1148_, lean_object* v_preorderInst_x3f_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_){
_start:
{
if (lean_obj_tag(v_semiringInst_x3f_1146_) == 1)
{
if (lean_obj_tag(v_leInst_x3f_1147_) == 1)
{
if (lean_obj_tag(v_ltInst_x3f_1148_) == 1)
{
if (lean_obj_tag(v_preorderInst_x3f_1149_) == 1)
{
lean_object* v_val_1160_; lean_object* v_val_1161_; lean_object* v_val_1162_; lean_object* v_val_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v_isOrdType_1168_; lean_object* v___y_1169_; uint8_t v___y_1170_; 
v_val_1160_ = lean_ctor_get(v_semiringInst_x3f_1146_, 0);
lean_inc(v_val_1160_);
lean_dec_ref_known(v_semiringInst_x3f_1146_, 1);
v_val_1161_ = lean_ctor_get(v_leInst_x3f_1147_, 0);
lean_inc(v_val_1161_);
lean_dec_ref_known(v_leInst_x3f_1147_, 1);
v_val_1162_ = lean_ctor_get(v_ltInst_x3f_1148_, 0);
lean_inc(v_val_1162_);
lean_dec_ref_known(v_ltInst_x3f_1148_, 1);
v_val_1163_ = lean_ctor_get(v_preorderInst_x3f_1149_, 0);
lean_inc(v_val_1163_);
lean_dec_ref_known(v_preorderInst_x3f_1149_, 1);
v___x_1164_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__1));
v___x_1165_ = lean_box(0);
v___x_1166_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1166_, 0, v_u_1144_);
lean_ctor_set(v___x_1166_, 1, v___x_1165_);
v___x_1167_ = l_Lean_mkConst(v___x_1164_, v___x_1166_);
v_isOrdType_1168_ = l_Lean_mkApp5(v___x_1167_, v_type_1145_, v_val_1160_, v_val_1161_, v_val_1162_, v_val_1163_);
lean_inc_ref(v_isOrdType_1168_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_isOrdType_1168_, v_a_1151_, v_a_1152_, v_a_1153_, v_a_1154_, v_a_1155_);
v___y_1169_ = _res.v0;
v___y_1170_ = _res.v1;
}
if (v___y_1170_ == 0)
{
if (lean_obj_tag(v___y_1169_) == 1)
{
lean_dec_ref(v_isOrdType_1168_);
struct lean_results_1 _res = {v___y_1169_, v___y_1170_};
return _res;
}
else
{
lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___y_1174_; uint8_t v___y_1175_; 
lean_dec(v___y_1169_);
v___x_1171_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___closed__3);
v___x_1172_ = l_Lean_indentExpr(v_isOrdType_1168_);
v___x_1173_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1173_, 0, v___x_1171_);
lean_ctor_set(v___x_1173_, 1, v___x_1172_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_1150_);
v___y_1174_ = _res.v0;
v___y_1175_ = _res.v1;
}
if (v___y_1175_ == 0)
{
uint8_t v_verbose_1176_; 
v_verbose_1176_ = lean_ctor_get_uint8(v___y_1174_, 0);
lean_dec(v___y_1174_);
if (v_verbose_1176_ == 0)
{
lean_dec_ref_known(v___x_1173_, 2);
goto v___jp_1157_;
}
else
{
lean_object* v___y_1177_; uint8_t v___y_1178_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_1173_, v_a_1150_, v_a_1151_, v_a_1152_, v_a_1153_, v_a_1154_, v_a_1155_);
v___y_1177_ = _res.v0;
v___y_1178_ = _res.v1;
}
if (v___y_1178_ == 0)
{
lean_dec(v___y_1177_);
goto v___jp_1157_;
}
else
{
uint8_t v_tag_1179_; 
v_tag_1179_ = 1;
struct lean_results_1 _res = {v___y_1177_, v_tag_1179_};
return _res;
}
}
}
else
{
uint8_t v_tag_1180_; 
lean_dec_ref_known(v___x_1173_, 2);
v_tag_1180_ = 1;
struct lean_results_1 _res = {v___y_1174_, v_tag_1180_};
return _res;
}
}
}
else
{
lean_dec_ref(v_isOrdType_1168_);
struct lean_results_1 _res = {v___y_1169_, v___y_1170_};
return _res;
}
}
else
{
lean_object* v___x_1181_; uint8_t v_tag_1182_; 
lean_dec_ref_known(v_ltInst_x3f_1148_, 1);
lean_dec_ref_known(v_leInst_x3f_1147_, 1);
lean_dec_ref_known(v_semiringInst_x3f_1146_, 1);
lean_dec(v_preorderInst_x3f_1149_);
lean_dec_ref(v_type_1145_);
lean_dec(v_u_1144_);
v___x_1181_ = lean_box(0);
v_tag_1182_ = 0;
struct lean_results_1 _res = {v___x_1181_, v_tag_1182_};
return _res;
}
}
else
{
lean_object* v___x_1183_; uint8_t v_tag_1184_; 
lean_dec_ref_known(v_leInst_x3f_1147_, 1);
lean_dec_ref_known(v_semiringInst_x3f_1146_, 1);
lean_dec(v_preorderInst_x3f_1149_);
lean_dec(v_ltInst_x3f_1148_);
lean_dec_ref(v_type_1145_);
lean_dec(v_u_1144_);
v___x_1183_ = lean_box(0);
v_tag_1184_ = 0;
struct lean_results_1 _res = {v___x_1183_, v_tag_1184_};
return _res;
}
}
else
{
lean_object* v___x_1185_; uint8_t v_tag_1186_; 
lean_dec_ref_known(v_semiringInst_x3f_1146_, 1);
lean_dec(v_preorderInst_x3f_1149_);
lean_dec(v_ltInst_x3f_1148_);
lean_dec(v_leInst_x3f_1147_);
lean_dec_ref(v_type_1145_);
lean_dec(v_u_1144_);
v___x_1185_ = lean_box(0);
v_tag_1186_ = 0;
struct lean_results_1 _res = {v___x_1185_, v_tag_1186_};
return _res;
}
}
else
{
lean_object* v___x_1187_; uint8_t v_tag_1188_; 
lean_dec(v_preorderInst_x3f_1149_);
lean_dec(v_ltInst_x3f_1148_);
lean_dec(v_leInst_x3f_1147_);
lean_dec(v_semiringInst_x3f_1146_);
lean_dec_ref(v_type_1145_);
lean_dec(v_u_1144_);
v___x_1187_ = lean_box(0);
v_tag_1188_ = 0;
struct lean_results_1 _res = {v___x_1187_, v_tag_1188_};
return _res;
}
v___jp_1157_:
{
lean_object* v___x_1158_; uint8_t v_tag_1159_; 
v___x_1158_ = lean_box(0);
v_tag_1159_ = 0;
struct lean_results_1 _res = {v___x_1158_, v_tag_1159_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg___boxed(lean_object* v_u_1189_, lean_object* v_type_1190_, lean_object* v_semiringInst_x3f_1191_, lean_object* v_leInst_x3f_1192_, lean_object* v_ltInst_x3f_1193_, lean_object* v_preorderInst_x3f_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_, lean_object* v_a_1198_, lean_object* v_a_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_){
_start:
{
lean_object* v_res_1202_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg(v_u_1189_, v_type_1190_, v_semiringInst_x3f_1191_, v_leInst_x3f_1192_, v_ltInst_x3f_1193_, v_preorderInst_x3f_1194_, v_a_1195_, v_a_1196_, v_a_1197_, v_a_1198_, v_a_1199_, v_a_1200_);
v_res_1202_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1202_, 0, _res.v0);
}
lean_dec(v_a_1200_);
lean_dec_ref(v_a_1199_);
lean_dec(v_a_1198_);
lean_dec_ref(v_a_1197_);
lean_dec(v_a_1196_);
lean_dec_ref(v_a_1195_);
return v_res_1202_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f(lean_object* v_u_1203_, lean_object* v_type_1204_, lean_object* v_semiringInst_x3f_1205_, lean_object* v_leInst_x3f_1206_, lean_object* v_ltInst_x3f_1207_, lean_object* v_preorderInst_x3f_1208_, lean_object* v_a_1209_, lean_object* v_a_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg(v_u_1203_, v_type_1204_, v_semiringInst_x3f_1205_, v_leInst_x3f_1206_, v_ltInst_x3f_1207_, v_preorderInst_x3f_1208_, v_a_1213_, v_a_1214_, v_a_1215_, v_a_1216_, v_a_1217_, v_a_1218_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___boxed(lean_object** _args){
lean_object* v_u_1222_ = _args[0];
lean_object* v_type_1223_ = _args[1];
lean_object* v_semiringInst_x3f_1224_ = _args[2];
lean_object* v_leInst_x3f_1225_ = _args[3];
lean_object* v_ltInst_x3f_1226_ = _args[4];
lean_object* v_preorderInst_x3f_1227_ = _args[5];
lean_object* v_a_1228_ = _args[6];
lean_object* v_a_1229_ = _args[7];
lean_object* v_a_1230_ = _args[8];
lean_object* v_a_1231_ = _args[9];
lean_object* v_a_1232_ = _args[10];
lean_object* v_a_1233_ = _args[11];
lean_object* v_a_1234_ = _args[12];
lean_object* v_a_1235_ = _args[13];
lean_object* v_a_1236_ = _args[14];
lean_object* v_a_1237_ = _args[15];
lean_object* v_a_1238_ = _args[16];
_start:
{
lean_object* v_res_1239_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f(v_u_1222_, v_type_1223_, v_semiringInst_x3f_1224_, v_leInst_x3f_1225_, v_ltInst_x3f_1226_, v_preorderInst_x3f_1227_, v_a_1228_, v_a_1229_, v_a_1230_, v_a_1231_, v_a_1232_, v_a_1233_, v_a_1234_, v_a_1235_, v_a_1236_, v_a_1237_);
v_res_1239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1239_, 0, _res.v0);
}
lean_dec(v_a_1237_);
lean_dec_ref(v_a_1236_);
lean_dec(v_a_1235_);
lean_dec_ref(v_a_1234_);
lean_dec(v_a_1233_);
lean_dec_ref(v_a_1232_);
lean_dec(v_a_1231_);
lean_dec_ref(v_a_1230_);
lean_dec(v_a_1229_);
lean_dec(v_a_1228_);
return v_res_1239_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg(lean_object* v_u_1250_, lean_object* v_type_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_){
_start:
{
lean_object* v___x_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v_natModuleType_1262_; lean_object* v___y_1263_; uint8_t v___y_1264_; 
v___x_1258_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__1));
v___x_1259_ = lean_box(0);
v___x_1260_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1260_, 0, v_u_1250_);
lean_ctor_set(v___x_1260_, 1, v___x_1259_);
lean_inc_ref(v___x_1260_);
v___x_1261_ = l_Lean_mkConst(v___x_1258_, v___x_1260_);
lean_inc_ref(v_type_1251_);
v_natModuleType_1262_ = l_Lean_Expr_app___override(v___x_1261_, v_type_1251_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_natModuleType_1262_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_, v_a_1256_);
v___y_1263_ = _res.v0;
v___y_1264_ = _res.v1;
}
if (v___y_1264_ == 0)
{
if (lean_obj_tag(v___y_1263_) == 1)
{
lean_object* v_val_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; 
v_val_1265_ = lean_ctor_get(v___y_1263_, 0);
lean_inc(v_val_1265_);
lean_dec_ref_known(v___y_1263_, 1);
v___x_1266_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__3));
v___x_1267_ = l_Lean_mkConst(v___x_1266_, v___x_1260_);
v___x_1268_ = l_Lean_mkAppB(v___x_1267_, v_type_1251_, v_val_1265_);
return l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1268_, v_a_1252_, v_a_1253_, v_a_1254_, v_a_1255_, v_a_1256_);
}
else
{
lean_object* v___x_1271_; uint8_t v_tag_1272_; 
lean_dec(v___y_1263_);
lean_dec_ref_known(v___x_1260_, 2);
lean_dec_ref(v_type_1251_);
v___x_1271_ = lean_box(0);
v_tag_1272_ = 0;
struct lean_results_1 _res = {v___x_1271_, v_tag_1272_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_1260_, 2);
lean_dec_ref(v_type_1251_);
struct lean_results_1 _res = {v___y_1263_, v___y_1264_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___boxed(lean_object* v_u_1273_, lean_object* v_type_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_){
_start:
{
lean_object* v_res_1281_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg(v_u_1273_, v_type_1274_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_, v_a_1279_);
v_res_1281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1281_, 0, _res.v0);
}
lean_dec(v_a_1279_);
lean_dec_ref(v_a_1278_);
lean_dec(v_a_1277_);
lean_dec_ref(v_a_1276_);
lean_dec(v_a_1275_);
return v_res_1281_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f(lean_object* v_u_1282_, lean_object* v_type_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_, lean_object* v_a_1293_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg(v_u_1282_, v_type_1283_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_, v_a_1293_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___boxed(lean_object* v_u_1297_, lean_object* v_type_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_, lean_object* v_a_1308_, lean_object* v_a_1309_){
_start:
{
lean_object* v_res_1310_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f(v_u_1297_, v_type_1298_, v_a_1299_, v_a_1300_, v_a_1301_, v_a_1302_, v_a_1303_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_, v_a_1308_);
v_res_1310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1310_, 0, _res.v0);
}
lean_dec(v_a_1308_);
lean_dec_ref(v_a_1307_);
lean_dec(v_a_1306_);
lean_dec_ref(v_a_1305_);
lean_dec(v_a_1304_);
lean_dec_ref(v_a_1303_);
lean_dec(v_a_1302_);
lean_dec_ref(v_a_1301_);
lean_dec(v_a_1300_);
lean_dec(v_a_1299_);
return v_res_1310_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f___redArg(lean_object* v_declName_1311_, lean_object* v_u_1312_, lean_object* v_type_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_){
_start:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; 
v___x_1320_ = lean_box(0);
v___x_1321_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1321_, 0, v_u_1312_);
lean_ctor_set(v___x_1321_, 1, v___x_1320_);
v___x_1322_ = l_Lean_mkConst(v_declName_1311_, v___x_1321_);
v___x_1323_ = l_Lean_Expr_app___override(v___x_1322_, v_type_1313_);
return l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_1323_, v_a_1314_, v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f___redArg___boxed(lean_object* v_declName_1326_, lean_object* v_u_1327_, lean_object* v_type_1328_, lean_object* v_a_1329_, lean_object* v_a_1330_, lean_object* v_a_1331_, lean_object* v_a_1332_, lean_object* v_a_1333_, lean_object* v_a_1334_){
_start:
{
lean_object* v_res_1335_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f___redArg(v_declName_1326_, v_u_1327_, v_type_1328_, v_a_1329_, v_a_1330_, v_a_1331_, v_a_1332_, v_a_1333_);
v_res_1335_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1335_, 0, _res.v0);
}
lean_dec(v_a_1333_);
lean_dec_ref(v_a_1332_);
lean_dec(v_a_1331_);
lean_dec_ref(v_a_1330_);
lean_dec(v_a_1329_);
return v_res_1335_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f(lean_object* v_declName_1336_, lean_object* v_u_1337_, lean_object* v_type_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_, lean_object* v_a_1347_, lean_object* v_a_1348_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f___redArg(v_declName_1336_, v_u_1337_, v_type_1338_, v_a_1344_, v_a_1345_, v_a_1346_, v_a_1347_, v_a_1348_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f___boxed(lean_object* v_declName_1352_, lean_object* v_u_1353_, lean_object* v_type_1354_, lean_object* v_a_1355_, lean_object* v_a_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_){
_start:
{
lean_object* v_res_1366_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f(v_declName_1352_, v_u_1353_, v_type_1354_, v_a_1355_, v_a_1356_, v_a_1357_, v_a_1358_, v_a_1359_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_);
v_res_1366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1366_, 0, _res.v0);
}
lean_dec(v_a_1364_);
lean_dec_ref(v_a_1363_);
lean_dec(v_a_1362_);
lean_dec_ref(v_a_1361_);
lean_dec(v_a_1360_);
lean_dec_ref(v_a_1359_);
lean_dec(v_a_1358_);
lean_dec_ref(v_a_1357_);
lean_dec(v_a_1356_);
lean_dec(v_a_1355_);
return v_res_1366_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst___redArg(lean_object* v_declName_1367_, lean_object* v_u_1368_, lean_object* v_type_1369_, lean_object* v_a_1370_, lean_object* v_a_1371_, lean_object* v_a_1372_, lean_object* v_a_1373_, lean_object* v_a_1374_, lean_object* v_a_1375_){
_start:
{
lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; 
v___x_1377_ = lean_box(0);
v___x_1378_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1378_, 0, v_u_1368_);
lean_ctor_set(v___x_1378_, 1, v___x_1377_);
v___x_1379_ = l_Lean_mkConst(v_declName_1367_, v___x_1378_);
v___x_1380_ = l_Lean_Expr_app___override(v___x_1379_, v_type_1369_);
return l_Lean_Meta_Sym_synthInstance(v___x_1380_, v_a_1370_, v_a_1371_, v_a_1372_, v_a_1373_, v_a_1374_, v_a_1375_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst___redArg___boxed(lean_object* v_declName_1383_, lean_object* v_u_1384_, lean_object* v_type_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_, lean_object* v_a_1388_, lean_object* v_a_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_){
_start:
{
lean_object* v_res_1393_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst___redArg(v_declName_1383_, v_u_1384_, v_type_1385_, v_a_1386_, v_a_1387_, v_a_1388_, v_a_1389_, v_a_1390_, v_a_1391_);
v_res_1393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1393_, 0, _res.v0);
}
lean_dec(v_a_1391_);
lean_dec_ref(v_a_1390_);
lean_dec(v_a_1389_);
lean_dec_ref(v_a_1388_);
lean_dec(v_a_1387_);
lean_dec_ref(v_a_1386_);
return v_res_1393_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst(lean_object* v_declName_1394_, lean_object* v_u_1395_, lean_object* v_type_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_, lean_object* v_a_1400_, lean_object* v_a_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_, lean_object* v_a_1405_, lean_object* v_a_1406_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst___redArg(v_declName_1394_, v_u_1395_, v_type_1396_, v_a_1401_, v_a_1402_, v_a_1403_, v_a_1404_, v_a_1405_, v_a_1406_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst___boxed(lean_object* v_declName_1410_, lean_object* v_u_1411_, lean_object* v_type_1412_, lean_object* v_a_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_, lean_object* v_a_1421_, lean_object* v_a_1422_, lean_object* v_a_1423_){
_start:
{
lean_object* v_res_1424_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst(v_declName_1410_, v_u_1411_, v_type_1412_, v_a_1413_, v_a_1414_, v_a_1415_, v_a_1416_, v_a_1417_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_, v_a_1422_);
v_res_1424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1424_, 0, _res.v0);
}
lean_dec(v_a_1422_);
lean_dec_ref(v_a_1421_);
lean_dec(v_a_1420_);
lean_dec_ref(v_a_1419_);
lean_dec(v_a_1418_);
lean_dec_ref(v_a_1417_);
lean_dec(v_a_1416_);
lean_dec_ref(v_a_1415_);
lean_dec(v_a_1414_);
lean_dec(v_a_1413_);
return v_res_1424_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst___redArg(lean_object* v_declName_1425_, lean_object* v_u_1426_, lean_object* v_type_1427_, lean_object* v_a_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_, lean_object* v_a_1431_, lean_object* v_a_1432_, lean_object* v_a_1433_){
_start:
{
lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; 
v___x_1435_ = lean_box(0);
lean_inc_n(v_u_1426_, 2);
v___x_1436_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1436_, 0, v_u_1426_);
lean_ctor_set(v___x_1436_, 1, v___x_1435_);
v___x_1437_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1437_, 0, v_u_1426_);
lean_ctor_set(v___x_1437_, 1, v___x_1436_);
v___x_1438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1438_, 0, v_u_1426_);
lean_ctor_set(v___x_1438_, 1, v___x_1437_);
v___x_1439_ = l_Lean_mkConst(v_declName_1425_, v___x_1438_);
lean_inc_ref_n(v_type_1427_, 2);
v___x_1440_ = l_Lean_mkApp3(v___x_1439_, v_type_1427_, v_type_1427_, v_type_1427_);
return l_Lean_Meta_Sym_synthInstance(v___x_1440_, v_a_1428_, v_a_1429_, v_a_1430_, v_a_1431_, v_a_1432_, v_a_1433_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst___redArg___boxed(lean_object* v_declName_1443_, lean_object* v_u_1444_, lean_object* v_type_1445_, lean_object* v_a_1446_, lean_object* v_a_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_){
_start:
{
lean_object* v_res_1453_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst___redArg(v_declName_1443_, v_u_1444_, v_type_1445_, v_a_1446_, v_a_1447_, v_a_1448_, v_a_1449_, v_a_1450_, v_a_1451_);
v_res_1453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1453_, 0, _res.v0);
}
lean_dec(v_a_1451_);
lean_dec_ref(v_a_1450_);
lean_dec(v_a_1449_);
lean_dec_ref(v_a_1448_);
lean_dec(v_a_1447_);
lean_dec_ref(v_a_1446_);
return v_res_1453_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst(lean_object* v_declName_1454_, lean_object* v_u_1455_, lean_object* v_type_1456_, lean_object* v_a_1457_, lean_object* v_a_1458_, lean_object* v_a_1459_, lean_object* v_a_1460_, lean_object* v_a_1461_, lean_object* v_a_1462_, lean_object* v_a_1463_, lean_object* v_a_1464_, lean_object* v_a_1465_, lean_object* v_a_1466_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst___redArg(v_declName_1454_, v_u_1455_, v_type_1456_, v_a_1461_, v_a_1462_, v_a_1463_, v_a_1464_, v_a_1465_, v_a_1466_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst___boxed(lean_object* v_declName_1470_, lean_object* v_u_1471_, lean_object* v_type_1472_, lean_object* v_a_1473_, lean_object* v_a_1474_, lean_object* v_a_1475_, lean_object* v_a_1476_, lean_object* v_a_1477_, lean_object* v_a_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_, lean_object* v_a_1483_){
_start:
{
lean_object* v_res_1484_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst(v_declName_1470_, v_u_1471_, v_type_1472_, v_a_1473_, v_a_1474_, v_a_1475_, v_a_1476_, v_a_1477_, v_a_1478_, v_a_1479_, v_a_1480_, v_a_1481_, v_a_1482_);
v_res_1484_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1484_, 0, _res.v0);
}
lean_dec(v_a_1482_);
lean_dec_ref(v_a_1481_);
lean_dec(v_a_1480_);
lean_dec_ref(v_a_1479_);
lean_dec(v_a_1478_);
lean_dec_ref(v_a_1477_);
lean_dec(v_a_1476_);
lean_dec_ref(v_a_1475_);
lean_dec(v_a_1474_);
lean_dec(v_a_1473_);
return v_res_1484_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2(void){
_start:
{
lean_object* v___x_1488_; lean_object* v___x_1489_; 
v___x_1488_ = lean_unsigned_to_nat(0u);
v___x_1489_ = l_Lean_Level_ofNat(v___x_1488_);
return v___x_1489_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg(lean_object* v_u_1490_, lean_object* v_type_1491_, lean_object* v_a_1492_, lean_object* v_a_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_){
_start:
{
lean_object* v___x_1499_; lean_object* v___x_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; 
v___x_1499_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__1));
v___x_1500_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2);
v___x_1501_ = lean_box(0);
lean_inc(v_u_1490_);
v___x_1502_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1502_, 0, v_u_1490_);
lean_ctor_set(v___x_1502_, 1, v___x_1501_);
v___x_1503_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1503_, 0, v_u_1490_);
lean_ctor_set(v___x_1503_, 1, v___x_1502_);
v___x_1504_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1504_, 0, v___x_1500_);
lean_ctor_set(v___x_1504_, 1, v___x_1503_);
v___x_1505_ = l_Lean_mkConst(v___x_1499_, v___x_1504_);
v___x_1506_ = l_Lean_Int_mkType;
lean_inc_ref(v_type_1491_);
v___x_1507_ = l_Lean_mkApp3(v___x_1505_, v___x_1506_, v_type_1491_, v_type_1491_);
return l_Lean_Meta_Sym_synthInstance(v___x_1507_, v_a_1492_, v_a_1493_, v_a_1494_, v_a_1495_, v_a_1496_, v_a_1497_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___boxed(lean_object* v_u_1510_, lean_object* v_type_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_, lean_object* v_a_1517_, lean_object* v_a_1518_){
_start:
{
lean_object* v_res_1519_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg(v_u_1510_, v_type_1511_, v_a_1512_, v_a_1513_, v_a_1514_, v_a_1515_, v_a_1516_, v_a_1517_);
v_res_1519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1519_, 0, _res.v0);
}
lean_dec(v_a_1517_);
lean_dec_ref(v_a_1516_);
lean_dec(v_a_1515_);
lean_dec_ref(v_a_1514_);
lean_dec(v_a_1513_);
lean_dec_ref(v_a_1512_);
return v_res_1519_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst(lean_object* v_u_1520_, lean_object* v_type_1521_, lean_object* v_a_1522_, lean_object* v_a_1523_, lean_object* v_a_1524_, lean_object* v_a_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_, lean_object* v_a_1528_, lean_object* v_a_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg(v_u_1520_, v_type_1521_, v_a_1526_, v_a_1527_, v_a_1528_, v_a_1529_, v_a_1530_, v_a_1531_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___boxed(lean_object* v_u_1535_, lean_object* v_type_1536_, lean_object* v_a_1537_, lean_object* v_a_1538_, lean_object* v_a_1539_, lean_object* v_a_1540_, lean_object* v_a_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_){
_start:
{
lean_object* v_res_1548_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst(v_u_1535_, v_type_1536_, v_a_1537_, v_a_1538_, v_a_1539_, v_a_1540_, v_a_1541_, v_a_1542_, v_a_1543_, v_a_1544_, v_a_1545_, v_a_1546_);
v_res_1548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1548_, 0, _res.v0);
}
lean_dec(v_a_1546_);
lean_dec_ref(v_a_1545_);
lean_dec(v_a_1544_);
lean_dec_ref(v_a_1543_);
lean_dec(v_a_1542_);
lean_dec_ref(v_a_1541_);
lean_dec(v_a_1540_);
lean_dec_ref(v_a_1539_);
lean_dec(v_a_1538_);
lean_dec(v_a_1537_);
return v_res_1548_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatInst___redArg(lean_object* v_u_1549_, lean_object* v_type_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_){
_start:
{
lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; 
v___x_1558_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__1));
v___x_1559_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2);
v___x_1560_ = lean_box(0);
lean_inc(v_u_1549_);
v___x_1561_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1561_, 0, v_u_1549_);
lean_ctor_set(v___x_1561_, 1, v___x_1560_);
v___x_1562_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1562_, 0, v_u_1549_);
lean_ctor_set(v___x_1562_, 1, v___x_1561_);
v___x_1563_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1563_, 0, v___x_1559_);
lean_ctor_set(v___x_1563_, 1, v___x_1562_);
v___x_1564_ = l_Lean_mkConst(v___x_1558_, v___x_1563_);
v___x_1565_ = l_Lean_Nat_mkType;
lean_inc_ref(v_type_1550_);
v___x_1566_ = l_Lean_mkApp3(v___x_1564_, v___x_1565_, v_type_1550_, v_type_1550_);
return l_Lean_Meta_Sym_synthInstance(v___x_1566_, v_a_1551_, v_a_1552_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatInst___redArg___boxed(lean_object* v_u_1569_, lean_object* v_type_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_, lean_object* v_a_1577_){
_start:
{
lean_object* v_res_1578_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatInst___redArg(v_u_1569_, v_type_1570_, v_a_1571_, v_a_1572_, v_a_1573_, v_a_1574_, v_a_1575_, v_a_1576_);
v_res_1578_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1578_, 0, _res.v0);
}
lean_dec(v_a_1576_);
lean_dec_ref(v_a_1575_);
lean_dec(v_a_1574_);
lean_dec_ref(v_a_1573_);
lean_dec(v_a_1572_);
lean_dec_ref(v_a_1571_);
return v_res_1578_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatInst(lean_object* v_u_1579_, lean_object* v_type_1580_, lean_object* v_a_1581_, lean_object* v_a_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_, lean_object* v_a_1586_, lean_object* v_a_1587_, lean_object* v_a_1588_, lean_object* v_a_1589_, lean_object* v_a_1590_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatInst___redArg(v_u_1579_, v_type_1580_, v_a_1585_, v_a_1586_, v_a_1587_, v_a_1588_, v_a_1589_, v_a_1590_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatInst___boxed(lean_object* v_u_1594_, lean_object* v_type_1595_, lean_object* v_a_1596_, lean_object* v_a_1597_, lean_object* v_a_1598_, lean_object* v_a_1599_, lean_object* v_a_1600_, lean_object* v_a_1601_, lean_object* v_a_1602_, lean_object* v_a_1603_, lean_object* v_a_1604_, lean_object* v_a_1605_, lean_object* v_a_1606_){
_start:
{
lean_object* v_res_1607_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatInst(v_u_1594_, v_type_1595_, v_a_1596_, v_a_1597_, v_a_1598_, v_a_1599_, v_a_1600_, v_a_1601_, v_a_1602_, v_a_1603_, v_a_1604_, v_a_1605_);
v_res_1607_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1607_, 0, _res.v0);
}
lean_dec(v_a_1605_);
lean_dec_ref(v_a_1604_);
lean_dec(v_a_1603_);
lean_dec_ref(v_a_1602_);
lean_dec(v_a_1601_);
lean_dec_ref(v_a_1600_);
lean_dec(v_a_1599_);
lean_dec_ref(v_a_1598_);
lean_dec(v_a_1597_);
lean_dec(v_a_1596_);
return v_res_1607_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_checkToFieldDefEq_x3f___redArg(lean_object* v_leInst_x3f_1608_, lean_object* v_parentInst_x3f_1609_, lean_object* v_childInst_x3f_1610_, lean_object* v_toFieldName_1611_, lean_object* v_u_1612_, lean_object* v_type_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_){
_start:
{
if (lean_obj_tag(v_leInst_x3f_1608_) == 1)
{
if (lean_obj_tag(v_parentInst_x3f_1609_) == 1)
{
if (lean_obj_tag(v_childInst_x3f_1610_) == 1)
{
lean_object* v_val_1624_; lean_object* v_val_1625_; lean_object* v_val_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v_toField_1630_; lean_object* v___y_1631_; uint8_t v___y_1632_; 
v_val_1624_ = lean_ctor_get(v_leInst_x3f_1608_, 0);
lean_inc(v_val_1624_);
lean_dec_ref_known(v_leInst_x3f_1608_, 1);
v_val_1625_ = lean_ctor_get(v_parentInst_x3f_1609_, 0);
lean_inc_n(v_val_1625_, 2);
lean_dec_ref_known(v_parentInst_x3f_1609_, 1);
v_val_1626_ = lean_ctor_get(v_childInst_x3f_1610_, 0);
v___x_1627_ = lean_box(0);
v___x_1628_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1628_, 0, v_u_1612_);
lean_ctor_set(v___x_1628_, 1, v___x_1627_);
v___x_1629_ = l_Lean_mkConst(v_toFieldName_1611_, v___x_1628_);
lean_inc(v_val_1626_);
v_toField_1630_ = l_Lean_mkApp3(v___x_1629_, v_type_1613_, v_val_1624_, v_val_1626_);
lean_inc_ref(v_toField_1630_);
{
struct lean_results_1 _res = l_Lean_Meta_isDefEqD(v_val_1625_, v_toField_1630_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_);
v___y_1631_ = _res.v0;
v___y_1632_ = _res.v1;
}
if (v___y_1632_ == 0)
{
uint8_t v___x_1633_; 
v___x_1633_ = lean_unbox(v___y_1631_);
lean_dec(v___y_1631_);
if (v___x_1633_ == 0)
{
lean_object* v___y_1634_; uint8_t v___y_1635_; lean_object* v___y_1636_; uint8_t v___y_1637_; 
lean_dec_ref_known(v_childInst_x3f_1610_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkExpectedDefEqMsg___redArg(v_val_1625_, v_toField_1630_);
v___y_1634_ = _res.v0;
v___y_1635_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_1614_);
v___y_1636_ = _res.v0;
v___y_1637_ = _res.v1;
}
if (v___y_1637_ == 0)
{
uint8_t v_verbose_1638_; 
v_verbose_1638_ = lean_ctor_get_uint8(v___y_1636_, 0);
lean_dec(v___y_1636_);
if (v_verbose_1638_ == 0)
{
lean_dec(v___y_1634_);
goto v___jp_1621_;
}
else
{
lean_object* v___y_1639_; uint8_t v___y_1640_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___y_1634_, v_a_1614_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_);
v___y_1639_ = _res.v0;
v___y_1640_ = _res.v1;
}
if (v___y_1640_ == 0)
{
lean_dec(v___y_1639_);
goto v___jp_1621_;
}
else
{
uint8_t v_tag_1641_; 
v_tag_1641_ = 1;
struct lean_results_1 _res = {v___y_1639_, v_tag_1641_};
return _res;
}
}
}
else
{
uint8_t v_tag_1642_; 
lean_dec(v___y_1634_);
v_tag_1642_ = 1;
struct lean_results_1 _res = {v___y_1636_, v_tag_1642_};
return _res;
}
}
else
{
uint8_t v_tag_1643_; 
lean_dec_ref(v_toField_1630_);
lean_dec(v_val_1625_);
v_tag_1643_ = 0;
struct lean_results_1 _res = {v_childInst_x3f_1610_, v_tag_1643_};
return _res;
}
}
else
{
uint8_t v_tag_1644_; 
lean_dec_ref(v_toField_1630_);
lean_dec(v_val_1625_);
lean_dec_ref_known(v_childInst_x3f_1610_, 1);
v_tag_1644_ = 1;
struct lean_results_1 _res = {v___y_1631_, v_tag_1644_};
return _res;
}
}
else
{
lean_object* v___x_1645_; uint8_t v_tag_1646_; 
lean_dec_ref_known(v_parentInst_x3f_1609_, 1);
lean_dec_ref_known(v_leInst_x3f_1608_, 1);
lean_dec_ref(v_type_1613_);
lean_dec(v_u_1612_);
lean_dec(v_toFieldName_1611_);
lean_dec(v_childInst_x3f_1610_);
v___x_1645_ = lean_box(0);
v_tag_1646_ = 0;
struct lean_results_1 _res = {v___x_1645_, v_tag_1646_};
return _res;
}
}
else
{
lean_object* v___x_1647_; uint8_t v_tag_1648_; 
lean_dec_ref_known(v_leInst_x3f_1608_, 1);
lean_dec_ref(v_type_1613_);
lean_dec(v_u_1612_);
lean_dec(v_toFieldName_1611_);
lean_dec(v_childInst_x3f_1610_);
lean_dec(v_parentInst_x3f_1609_);
v___x_1647_ = lean_box(0);
v_tag_1648_ = 0;
struct lean_results_1 _res = {v___x_1647_, v_tag_1648_};
return _res;
}
}
else
{
lean_object* v___x_1649_; uint8_t v_tag_1650_; 
lean_dec_ref(v_type_1613_);
lean_dec(v_u_1612_);
lean_dec(v_toFieldName_1611_);
lean_dec(v_childInst_x3f_1610_);
lean_dec(v_parentInst_x3f_1609_);
lean_dec(v_leInst_x3f_1608_);
v___x_1649_ = lean_box(0);
v_tag_1650_ = 0;
struct lean_results_1 _res = {v___x_1649_, v_tag_1650_};
return _res;
}
v___jp_1621_:
{
lean_object* v___x_1622_; uint8_t v_tag_1623_; 
v___x_1622_ = lean_box(0);
v_tag_1623_ = 0;
struct lean_results_1 _res = {v___x_1622_, v_tag_1623_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_checkToFieldDefEq_x3f___redArg___boxed(lean_object* v_leInst_x3f_1651_, lean_object* v_parentInst_x3f_1652_, lean_object* v_childInst_x3f_1653_, lean_object* v_toFieldName_1654_, lean_object* v_u_1655_, lean_object* v_type_1656_, lean_object* v_a_1657_, lean_object* v_a_1658_, lean_object* v_a_1659_, lean_object* v_a_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_, lean_object* v_a_1663_){
_start:
{
lean_object* v_res_1664_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_checkToFieldDefEq_x3f___redArg(v_leInst_x3f_1651_, v_parentInst_x3f_1652_, v_childInst_x3f_1653_, v_toFieldName_1654_, v_u_1655_, v_type_1656_, v_a_1657_, v_a_1658_, v_a_1659_, v_a_1660_, v_a_1661_, v_a_1662_);
v_res_1664_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1664_, 0, _res.v0);
}
lean_dec(v_a_1662_);
lean_dec_ref(v_a_1661_);
lean_dec(v_a_1660_);
lean_dec_ref(v_a_1659_);
lean_dec(v_a_1658_);
lean_dec_ref(v_a_1657_);
return v_res_1664_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_checkToFieldDefEq_x3f(lean_object* v_leInst_x3f_1665_, lean_object* v_parentInst_x3f_1666_, lean_object* v_childInst_x3f_1667_, lean_object* v_toFieldName_1668_, lean_object* v_u_1669_, lean_object* v_type_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_, lean_object* v_a_1675_, lean_object* v_a_1676_, lean_object* v_a_1677_, lean_object* v_a_1678_, lean_object* v_a_1679_, lean_object* v_a_1680_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_checkToFieldDefEq_x3f___redArg(v_leInst_x3f_1665_, v_parentInst_x3f_1666_, v_childInst_x3f_1667_, v_toFieldName_1668_, v_u_1669_, v_type_1670_, v_a_1675_, v_a_1676_, v_a_1677_, v_a_1678_, v_a_1679_, v_a_1680_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_checkToFieldDefEq_x3f___boxed(lean_object** _args){
lean_object* v_leInst_x3f_1684_ = _args[0];
lean_object* v_parentInst_x3f_1685_ = _args[1];
lean_object* v_childInst_x3f_1686_ = _args[2];
lean_object* v_toFieldName_1687_ = _args[3];
lean_object* v_u_1688_ = _args[4];
lean_object* v_type_1689_ = _args[5];
lean_object* v_a_1690_ = _args[6];
lean_object* v_a_1691_ = _args[7];
lean_object* v_a_1692_ = _args[8];
lean_object* v_a_1693_ = _args[9];
lean_object* v_a_1694_ = _args[10];
lean_object* v_a_1695_ = _args[11];
lean_object* v_a_1696_ = _args[12];
lean_object* v_a_1697_ = _args[13];
lean_object* v_a_1698_ = _args[14];
lean_object* v_a_1699_ = _args[15];
lean_object* v_a_1700_ = _args[16];
_start:
{
lean_object* v_res_1701_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_checkToFieldDefEq_x3f(v_leInst_x3f_1684_, v_parentInst_x3f_1685_, v_childInst_x3f_1686_, v_toFieldName_1687_, v_u_1688_, v_type_1689_, v_a_1690_, v_a_1691_, v_a_1692_, v_a_1693_, v_a_1694_, v_a_1695_, v_a_1696_, v_a_1697_, v_a_1698_, v_a_1699_);
v_res_1701_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1701_, 0, _res.v0);
}
lean_dec(v_a_1699_);
lean_dec_ref(v_a_1698_);
lean_dec(v_a_1697_);
lean_dec_ref(v_a_1696_);
lean_dec(v_a_1695_);
lean_dec_ref(v_a_1694_);
lean_dec(v_a_1693_);
lean_dec_ref(v_a_1692_);
lean_dec(v_a_1691_);
lean_dec(v_a_1690_);
return v_res_1701_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToFieldDefEq___redArg(lean_object* v_parentInst_1702_, lean_object* v_inst_1703_, lean_object* v_toFieldName_1704_, lean_object* v_u_1705_, lean_object* v_type_1706_, lean_object* v_a_1707_, lean_object* v_a_1708_, lean_object* v_a_1709_, lean_object* v_a_1710_){
_start:
{
lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v_toField_1715_; 
v___x_1712_ = lean_box(0);
v___x_1713_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1713_, 0, v_u_1705_);
lean_ctor_set(v___x_1713_, 1, v___x_1712_);
v___x_1714_ = l_Lean_mkConst(v_toFieldName_1704_, v___x_1713_);
v_toField_1715_ = l_Lean_mkAppB(v___x_1714_, v_type_1706_, v_inst_1703_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq(v_parentInst_1702_, v_toField_1715_, v_a_1707_, v_a_1708_, v_a_1709_, v_a_1710_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToFieldDefEq___redArg___boxed(lean_object* v_parentInst_1718_, lean_object* v_inst_1719_, lean_object* v_toFieldName_1720_, lean_object* v_u_1721_, lean_object* v_type_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_){
_start:
{
lean_object* v_res_1728_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToFieldDefEq___redArg(v_parentInst_1718_, v_inst_1719_, v_toFieldName_1720_, v_u_1721_, v_type_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_);
v_res_1728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1728_, 0, _res.v0);
}
lean_dec(v_a_1726_);
lean_dec_ref(v_a_1725_);
lean_dec(v_a_1724_);
lean_dec_ref(v_a_1723_);
return v_res_1728_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToFieldDefEq(lean_object* v_parentInst_1729_, lean_object* v_inst_1730_, lean_object* v_toFieldName_1731_, lean_object* v_u_1732_, lean_object* v_type_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToFieldDefEq___redArg(v_parentInst_1729_, v_inst_1730_, v_toFieldName_1731_, v_u_1732_, v_type_1733_, v_a_1740_, v_a_1741_, v_a_1742_, v_a_1743_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToFieldDefEq___boxed(lean_object* v_parentInst_1747_, lean_object* v_inst_1748_, lean_object* v_toFieldName_1749_, lean_object* v_u_1750_, lean_object* v_type_1751_, lean_object* v_a_1752_, lean_object* v_a_1753_, lean_object* v_a_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_, lean_object* v_a_1759_, lean_object* v_a_1760_, lean_object* v_a_1761_, lean_object* v_a_1762_){
_start:
{
lean_object* v_res_1763_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToFieldDefEq(v_parentInst_1747_, v_inst_1748_, v_toFieldName_1749_, v_u_1750_, v_type_1751_, v_a_1752_, v_a_1753_, v_a_1754_, v_a_1755_, v_a_1756_, v_a_1757_, v_a_1758_, v_a_1759_, v_a_1760_, v_a_1761_);
v_res_1763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1763_, 0, _res.v0);
}
lean_dec(v_a_1761_);
lean_dec_ref(v_a_1760_);
lean_dec(v_a_1759_);
lean_dec_ref(v_a_1758_);
lean_dec(v_a_1757_);
lean_dec_ref(v_a_1756_);
lean_dec(v_a_1755_);
lean_dec_ref(v_a_1754_);
lean_dec(v_a_1753_);
lean_dec(v_a_1752_);
return v_res_1763_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToHomoFieldDefEq___redArg(lean_object* v_parentInst_1764_, lean_object* v_inst_1765_, lean_object* v_toFieldName_1766_, lean_object* v_toHeteroName_1767_, lean_object* v_u_1768_, lean_object* v_type_1769_, lean_object* v_extraType_x3f_1770_, lean_object* v_a_1771_, lean_object* v_a_1772_, lean_object* v_a_1773_, lean_object* v_a_1774_){
_start:
{
lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v_toField_1779_; 
v___x_1776_ = lean_box(0);
v___x_1777_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1777_, 0, v_u_1768_);
lean_ctor_set(v___x_1777_, 1, v___x_1776_);
lean_inc_ref(v___x_1777_);
v___x_1778_ = l_Lean_mkConst(v_toFieldName_1766_, v___x_1777_);
lean_inc_ref(v_type_1769_);
v_toField_1779_ = l_Lean_mkAppB(v___x_1778_, v_type_1769_, v_inst_1765_);
if (!lean_is_scalar(v_extraType_x3f_1770_))
{
lean_object* v_val_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; 
v_val_1784_ = lean_ctor_get(v_extraType_x3f_1770_, 0);
lean_inc(v_val_1784_);
lean_dec_ref_known(v_extraType_x3f_1770_, 1);
v___x_1785_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2);
v___x_1786_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1786_, 0, v___x_1785_);
lean_ctor_set(v___x_1786_, 1, v___x_1777_);
v___x_1787_ = l_Lean_mkConst(v_toHeteroName_1767_, v___x_1786_);
v___x_1788_ = l_Lean_mkApp3(v___x_1787_, v_val_1784_, v_type_1769_, v_toField_1779_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq(v_parentInst_1764_, v___x_1788_, v_a_1771_, v_a_1772_, v_a_1773_, v_a_1774_);
}
else
{
lean_object* v___x_1780_; lean_object* v___x_1781_; 
v___x_1780_ = l_Lean_mkConst(v_toHeteroName_1767_, v___x_1777_);
v___x_1781_ = l_Lean_mkAppB(v___x_1780_, v_type_1769_, v_toField_1779_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq(v_parentInst_1764_, v___x_1781_, v_a_1771_, v_a_1772_, v_a_1773_, v_a_1774_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToHomoFieldDefEq___redArg___boxed(lean_object* v_parentInst_1791_, lean_object* v_inst_1792_, lean_object* v_toFieldName_1793_, lean_object* v_toHeteroName_1794_, lean_object* v_u_1795_, lean_object* v_type_1796_, lean_object* v_extraType_x3f_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_, lean_object* v_a_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_){
_start:
{
lean_object* v_res_1803_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToHomoFieldDefEq___redArg(v_parentInst_1791_, v_inst_1792_, v_toFieldName_1793_, v_toHeteroName_1794_, v_u_1795_, v_type_1796_, v_extraType_x3f_1797_, v_a_1798_, v_a_1799_, v_a_1800_, v_a_1801_);
v_res_1803_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1803_, 0, _res.v0);
}
lean_dec(v_a_1801_);
lean_dec_ref(v_a_1800_);
lean_dec(v_a_1799_);
lean_dec_ref(v_a_1798_);
return v_res_1803_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToHomoFieldDefEq(lean_object* v_parentInst_1804_, lean_object* v_inst_1805_, lean_object* v_toFieldName_1806_, lean_object* v_toHeteroName_1807_, lean_object* v_u_1808_, lean_object* v_type_1809_, lean_object* v_extraType_x3f_1810_, lean_object* v_a_1811_, lean_object* v_a_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToHomoFieldDefEq___redArg(v_parentInst_1804_, v_inst_1805_, v_toFieldName_1806_, v_toHeteroName_1807_, v_u_1808_, v_type_1809_, v_extraType_x3f_1810_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToHomoFieldDefEq___boxed(lean_object** _args){
lean_object* v_parentInst_1824_ = _args[0];
lean_object* v_inst_1825_ = _args[1];
lean_object* v_toFieldName_1826_ = _args[2];
lean_object* v_toHeteroName_1827_ = _args[3];
lean_object* v_u_1828_ = _args[4];
lean_object* v_type_1829_ = _args[5];
lean_object* v_extraType_x3f_1830_ = _args[6];
lean_object* v_a_1831_ = _args[7];
lean_object* v_a_1832_ = _args[8];
lean_object* v_a_1833_ = _args[9];
lean_object* v_a_1834_ = _args[10];
lean_object* v_a_1835_ = _args[11];
lean_object* v_a_1836_ = _args[12];
lean_object* v_a_1837_ = _args[13];
lean_object* v_a_1838_ = _args[14];
lean_object* v_a_1839_ = _args[15];
lean_object* v_a_1840_ = _args[16];
lean_object* v_a_1841_ = _args[17];
_start:
{
lean_object* v_res_1842_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToHomoFieldDefEq(v_parentInst_1824_, v_inst_1825_, v_toFieldName_1826_, v_toHeteroName_1827_, v_u_1828_, v_type_1829_, v_extraType_x3f_1830_, v_a_1831_, v_a_1832_, v_a_1833_, v_a_1834_, v_a_1835_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_);
v_res_1842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1842_, 0, _res.v0);
}
lean_dec(v_a_1840_);
lean_dec_ref(v_a_1839_);
lean_dec(v_a_1838_);
lean_dec_ref(v_a_1837_);
lean_dec(v_a_1836_);
lean_dec_ref(v_a_1835_);
lean_dec(v_a_1834_);
lean_dec_ref(v_a_1833_);
lean_dec(v_a_1832_);
lean_dec(v_a_1831_);
return v_res_1842_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg(lean_object* v_u_1847_, lean_object* v_type_1848_, lean_object* v_a_1849_, lean_object* v_a_1850_, lean_object* v_a_1851_, lean_object* v_a_1852_, lean_object* v_a_1853_, lean_object* v_a_1854_){
_start:
{
lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v_smulType_1864_; lean_object* v___y_1865_; uint8_t v___y_1866_; 
v___x_1856_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__1));
v___x_1857_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2);
v___x_1858_ = lean_box(0);
lean_inc(v_u_1847_);
v___x_1859_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1859_, 0, v_u_1847_);
lean_ctor_set(v___x_1859_, 1, v___x_1858_);
v___x_1860_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1860_, 0, v_u_1847_);
lean_ctor_set(v___x_1860_, 1, v___x_1859_);
v___x_1861_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1861_, 0, v___x_1857_);
lean_ctor_set(v___x_1861_, 1, v___x_1860_);
lean_inc_ref(v___x_1861_);
v___x_1862_ = l_Lean_mkConst(v___x_1856_, v___x_1861_);
v___x_1863_ = l_Lean_Int_mkType;
lean_inc_ref_n(v_type_1848_, 2);
v_smulType_1864_ = l_Lean_mkApp3(v___x_1862_, v___x_1863_, v_type_1848_, v_type_1848_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_smulType_1864_, v_a_1850_, v_a_1851_, v_a_1852_, v_a_1853_, v_a_1854_);
v___y_1865_ = _res.v0;
v___y_1866_ = _res.v1;
}
if (v___y_1866_ == 0)
{
if (lean_obj_tag(v___y_1865_) == 1)
{
lean_object* v_val_1867_; lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1881_; 
v_val_1867_ = lean_ctor_get(v___y_1865_, 0);
v_isSharedCheck_1881_ = !lean_is_exclusive(v___y_1865_);
if (v_isSharedCheck_1881_ == 0)
{
v___x_1869_ = v___y_1865_;
v_isShared_1870_ = v_isSharedCheck_1881_;
goto v_resetjp_1868_;
}
else
{
lean_inc(v_val_1867_);
lean_dec(v___y_1865_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1881_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; lean_object* v___y_1874_; uint8_t v___y_1875_; 
v___x_1871_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___closed__1));
v___x_1872_ = l_Lean_mkConst(v___x_1871_, v___x_1861_);
lean_inc_ref(v_type_1848_);
v___x_1873_ = l_Lean_mkApp4(v___x_1872_, v___x_1863_, v_type_1848_, v_type_1848_, v_val_1867_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_1873_, v_a_1849_, v_a_1850_, v_a_1851_, v_a_1852_, v_a_1853_, v_a_1854_);
v___y_1874_ = _res.v0;
v___y_1875_ = _res.v1;
}
if (v___y_1875_ == 0)
{
lean_object* v___x_1877_; 
if (v_isShared_1870_ == 0)
{
lean_ctor_set(v___x_1869_, 0, v___y_1874_);
v___x_1877_ = v___x_1869_;
goto v_reusejp_1876_;
}
else
{
lean_object* v_reuseFailAlloc_1879_; 
v_reuseFailAlloc_1879_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1879_, 0, v___y_1874_);
v___x_1877_ = v_reuseFailAlloc_1879_;
goto v_reusejp_1876_;
}
v_reusejp_1876_:
{
uint8_t v_tag_1878_; 
v_tag_1878_ = 0;
struct lean_results_1 _res = {v___x_1877_, v_tag_1878_};
return _res;
}
}
else
{
uint8_t v_tag_1880_; 
lean_del_object(v___x_1869_);
v_tag_1880_ = 1;
struct lean_results_1 _res = {v___y_1874_, v_tag_1880_};
return _res;
}
}
}
else
{
lean_object* v___x_1882_; uint8_t v_tag_1883_; 
lean_dec(v___y_1865_);
lean_dec_ref_known(v___x_1861_, 2);
lean_dec_ref(v_type_1848_);
v___x_1882_ = lean_box(0);
v_tag_1883_ = 0;
struct lean_results_1 _res = {v___x_1882_, v_tag_1883_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_1861_, 2);
lean_dec_ref(v_type_1848_);
struct lean_results_1 _res = {v___y_1865_, v___y_1866_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___boxed(lean_object* v_u_1884_, lean_object* v_type_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_){
_start:
{
lean_object* v_res_1893_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg(v_u_1884_, v_type_1885_, v_a_1886_, v_a_1887_, v_a_1888_, v_a_1889_, v_a_1890_, v_a_1891_);
v_res_1893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1893_, 0, _res.v0);
}
lean_dec(v_a_1891_);
lean_dec_ref(v_a_1890_);
lean_dec(v_a_1889_);
lean_dec_ref(v_a_1888_);
lean_dec(v_a_1887_);
lean_dec_ref(v_a_1886_);
return v_res_1893_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f(lean_object* v_u_1894_, lean_object* v_type_1895_, lean_object* v_a_1896_, lean_object* v_a_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_, lean_object* v_a_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg(v_u_1894_, v_type_1895_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___boxed(lean_object* v_u_1909_, lean_object* v_type_1910_, lean_object* v_a_1911_, lean_object* v_a_1912_, lean_object* v_a_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_, lean_object* v_a_1920_, lean_object* v_a_1921_){
_start:
{
lean_object* v_res_1922_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f(v_u_1909_, v_type_1910_, v_a_1911_, v_a_1912_, v_a_1913_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_, v_a_1918_, v_a_1919_, v_a_1920_);
v_res_1922_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1922_, 0, _res.v0);
}
lean_dec(v_a_1920_);
lean_dec_ref(v_a_1919_);
lean_dec(v_a_1918_);
lean_dec_ref(v_a_1917_);
lean_dec(v_a_1916_);
lean_dec_ref(v_a_1915_);
lean_dec(v_a_1914_);
lean_dec_ref(v_a_1913_);
lean_dec(v_a_1912_);
lean_dec(v_a_1911_);
return v_res_1922_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatFn_x3f___redArg(lean_object* v_u_1923_, lean_object* v_type_1924_, lean_object* v_a_1925_, lean_object* v_a_1926_, lean_object* v_a_1927_, lean_object* v_a_1928_, lean_object* v_a_1929_, lean_object* v_a_1930_){
_start:
{
lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v_smulType_1940_; lean_object* v___y_1941_; uint8_t v___y_1942_; 
v___x_1932_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__1));
v___x_1933_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2);
v___x_1934_ = lean_box(0);
lean_inc(v_u_1923_);
v___x_1935_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1935_, 0, v_u_1923_);
lean_ctor_set(v___x_1935_, 1, v___x_1934_);
v___x_1936_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1936_, 0, v_u_1923_);
lean_ctor_set(v___x_1936_, 1, v___x_1935_);
v___x_1937_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1937_, 0, v___x_1933_);
lean_ctor_set(v___x_1937_, 1, v___x_1936_);
lean_inc_ref(v___x_1937_);
v___x_1938_ = l_Lean_mkConst(v___x_1932_, v___x_1937_);
v___x_1939_ = l_Lean_Nat_mkType;
lean_inc_ref_n(v_type_1924_, 2);
v_smulType_1940_ = l_Lean_mkApp3(v___x_1938_, v___x_1939_, v_type_1924_, v_type_1924_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_smulType_1940_, v_a_1926_, v_a_1927_, v_a_1928_, v_a_1929_, v_a_1930_);
v___y_1941_ = _res.v0;
v___y_1942_ = _res.v1;
}
if (v___y_1942_ == 0)
{
if (lean_obj_tag(v___y_1941_) == 1)
{
lean_object* v_val_1943_; lean_object* v___x_1945_; uint8_t v_isShared_1946_; uint8_t v_isSharedCheck_1957_; 
v_val_1943_ = lean_ctor_get(v___y_1941_, 0);
v_isSharedCheck_1957_ = !lean_is_exclusive(v___y_1941_);
if (v_isSharedCheck_1957_ == 0)
{
v___x_1945_ = v___y_1941_;
v_isShared_1946_ = v_isSharedCheck_1957_;
goto v_resetjp_1944_;
}
else
{
lean_inc(v_val_1943_);
lean_dec(v___y_1941_);
v___x_1945_ = lean_box(0);
v_isShared_1946_ = v_isSharedCheck_1957_;
goto v_resetjp_1944_;
}
v_resetjp_1944_:
{
lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___y_1950_; uint8_t v___y_1951_; 
v___x_1947_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___closed__1));
v___x_1948_ = l_Lean_mkConst(v___x_1947_, v___x_1937_);
lean_inc_ref(v_type_1924_);
v___x_1949_ = l_Lean_mkApp4(v___x_1948_, v___x_1939_, v_type_1924_, v_type_1924_, v_val_1943_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_1949_, v_a_1925_, v_a_1926_, v_a_1927_, v_a_1928_, v_a_1929_, v_a_1930_);
v___y_1950_ = _res.v0;
v___y_1951_ = _res.v1;
}
if (v___y_1951_ == 0)
{
lean_object* v___x_1953_; 
if (v_isShared_1946_ == 0)
{
lean_ctor_set(v___x_1945_, 0, v___y_1950_);
v___x_1953_ = v___x_1945_;
goto v_reusejp_1952_;
}
else
{
lean_object* v_reuseFailAlloc_1955_; 
v_reuseFailAlloc_1955_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1955_, 0, v___y_1950_);
v___x_1953_ = v_reuseFailAlloc_1955_;
goto v_reusejp_1952_;
}
v_reusejp_1952_:
{
uint8_t v_tag_1954_; 
v_tag_1954_ = 0;
struct lean_results_1 _res = {v___x_1953_, v_tag_1954_};
return _res;
}
}
else
{
uint8_t v_tag_1956_; 
lean_del_object(v___x_1945_);
v_tag_1956_ = 1;
struct lean_results_1 _res = {v___y_1950_, v_tag_1956_};
return _res;
}
}
}
else
{
lean_object* v___x_1958_; uint8_t v_tag_1959_; 
lean_dec(v___y_1941_);
lean_dec_ref_known(v___x_1937_, 2);
lean_dec_ref(v_type_1924_);
v___x_1958_ = lean_box(0);
v_tag_1959_ = 0;
struct lean_results_1 _res = {v___x_1958_, v_tag_1959_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_1937_, 2);
lean_dec_ref(v_type_1924_);
struct lean_results_1 _res = {v___y_1941_, v___y_1942_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatFn_x3f___redArg___boxed(lean_object* v_u_1960_, lean_object* v_type_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_){
_start:
{
lean_object* v_res_1969_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatFn_x3f___redArg(v_u_1960_, v_type_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v_a_1966_, v_a_1967_);
v_res_1969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1969_, 0, _res.v0);
}
lean_dec(v_a_1967_);
lean_dec_ref(v_a_1966_);
lean_dec(v_a_1965_);
lean_dec_ref(v_a_1964_);
lean_dec(v_a_1963_);
lean_dec_ref(v_a_1962_);
return v_res_1969_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatFn_x3f(lean_object* v_u_1970_, lean_object* v_type_1971_, lean_object* v_a_1972_, lean_object* v_a_1973_, lean_object* v_a_1974_, lean_object* v_a_1975_, lean_object* v_a_1976_, lean_object* v_a_1977_, lean_object* v_a_1978_, lean_object* v_a_1979_, lean_object* v_a_1980_, lean_object* v_a_1981_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatFn_x3f___redArg(v_u_1970_, v_type_1971_, v_a_1976_, v_a_1977_, v_a_1978_, v_a_1979_, v_a_1980_, v_a_1981_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatFn_x3f___boxed(lean_object* v_u_1985_, lean_object* v_type_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_){
_start:
{
lean_object* v_res_1998_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatFn_x3f(v_u_1985_, v_type_1986_, v_a_1987_, v_a_1988_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_);
v_res_1998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1998_, 0, _res.v0);
}
lean_dec(v_a_1996_);
lean_dec_ref(v_a_1995_);
lean_dec(v_a_1994_);
lean_dec_ref(v_a_1993_);
lean_dec(v_a_1992_);
lean_dec_ref(v_a_1991_);
lean_dec(v_a_1990_);
lean_dec_ref(v_a_1989_);
lean_dec(v_a_1988_);
lean_dec(v_a_1987_);
return v_res_1998_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_1999_, lean_object* v_x_2000_, lean_object* v_x_2001_, lean_object* v_x_2002_){
_start:
{
lean_object* v_ks_2003_; lean_object* v_vs_2004_; lean_object* v___x_2006_; uint8_t v_isShared_2007_; uint8_t v_isSharedCheck_2030_; 
v_ks_2003_ = lean_ctor_get(v_x_1999_, 0);
v_vs_2004_ = lean_ctor_get(v_x_1999_, 1);
v_isSharedCheck_2030_ = !lean_is_exclusive(v_x_1999_);
if (v_isSharedCheck_2030_ == 0)
{
v___x_2006_ = v_x_1999_;
v_isShared_2007_ = v_isSharedCheck_2030_;
goto v_resetjp_2005_;
}
else
{
lean_inc(v_vs_2004_);
lean_inc(v_ks_2003_);
lean_dec(v_x_1999_);
v___x_2006_ = lean_box(0);
v_isShared_2007_ = v_isSharedCheck_2030_;
goto v_resetjp_2005_;
}
v_resetjp_2005_:
{
lean_object* v___x_2008_; uint8_t v___x_2009_; 
v___x_2008_ = lean_array_get_size(v_ks_2003_);
v___x_2009_ = lean_nat_dec_lt(v_x_2000_, v___x_2008_);
if (v___x_2009_ == 0)
{
lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2013_; 
lean_dec(v_x_2000_);
v___x_2010_ = lean_array_push(v_ks_2003_, v_x_2001_);
v___x_2011_ = lean_array_push(v_vs_2004_, v_x_2002_);
if (v_isShared_2007_ == 0)
{
lean_ctor_set(v___x_2006_, 1, v___x_2011_);
lean_ctor_set(v___x_2006_, 0, v___x_2010_);
v___x_2013_ = v___x_2006_;
goto v_reusejp_2012_;
}
else
{
lean_object* v_reuseFailAlloc_2014_; 
v_reuseFailAlloc_2014_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2014_, 0, v___x_2010_);
lean_ctor_set(v_reuseFailAlloc_2014_, 1, v___x_2011_);
v___x_2013_ = v_reuseFailAlloc_2014_;
goto v_reusejp_2012_;
}
v_reusejp_2012_:
{
return v___x_2013_;
}
}
else
{
lean_object* v_k_x27_2015_; size_t v___x_2016_; size_t v___x_2017_; uint8_t v___x_2018_; 
v_k_x27_2015_ = lean_array_fget_borrowed(v_ks_2003_, v_x_2000_);
v___x_2016_ = lean_ptr_addr(v_x_2001_);
v___x_2017_ = lean_ptr_addr(v_k_x27_2015_);
v___x_2018_ = lean_usize_dec_eq(v___x_2016_, v___x_2017_);
if (v___x_2018_ == 0)
{
lean_object* v___x_2020_; 
if (v_isShared_2007_ == 0)
{
v___x_2020_ = v___x_2006_;
goto v_reusejp_2019_;
}
else
{
lean_object* v_reuseFailAlloc_2024_; 
v_reuseFailAlloc_2024_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2024_, 0, v_ks_2003_);
lean_ctor_set(v_reuseFailAlloc_2024_, 1, v_vs_2004_);
v___x_2020_ = v_reuseFailAlloc_2024_;
goto v_reusejp_2019_;
}
v_reusejp_2019_:
{
lean_object* v___x_2021_; lean_object* v___x_2022_; 
v___x_2021_ = lean_unsigned_to_nat(1u);
v___x_2022_ = lean_nat_add(v_x_2000_, v___x_2021_);
lean_dec(v_x_2000_);
v_x_1999_ = v___x_2020_;
v_x_2000_ = v___x_2022_;
goto _start;
}
}
else
{
lean_object* v___x_2025_; lean_object* v___x_2026_; lean_object* v___x_2028_; 
v___x_2025_ = lean_array_fset(v_ks_2003_, v_x_2000_, v_x_2001_);
v___x_2026_ = lean_array_fset(v_vs_2004_, v_x_2000_, v_x_2002_);
lean_dec(v_x_2000_);
if (v_isShared_2007_ == 0)
{
lean_ctor_set(v___x_2006_, 1, v___x_2026_);
lean_ctor_set(v___x_2006_, 0, v___x_2025_);
v___x_2028_ = v___x_2006_;
goto v_reusejp_2027_;
}
else
{
lean_object* v_reuseFailAlloc_2029_; 
v_reuseFailAlloc_2029_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2029_, 0, v___x_2025_);
lean_ctor_set(v_reuseFailAlloc_2029_, 1, v___x_2026_);
v___x_2028_ = v_reuseFailAlloc_2029_;
goto v_reusejp_2027_;
}
v_reusejp_2027_:
{
return v___x_2028_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_n_2031_, lean_object* v_k_2032_, lean_object* v_v_2033_){
_start:
{
lean_object* v___x_2034_; lean_object* v___x_2035_; 
v___x_2034_ = lean_unsigned_to_nat(0u);
v___x_2035_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_n_2031_, v___x_2034_, v_k_2032_, v_v_2033_);
return v___x_2035_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_2036_; 
v___x_2036_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2036_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___redArg(lean_object* v_x_2037_, size_t v_x_2038_, size_t v_x_2039_, lean_object* v_x_2040_, lean_object* v_x_2041_){
_start:
{
if (lean_ptr_tag(v_x_2037_) == 0)
{
lean_object* v_es_2042_; size_t v___x_2043_; size_t v___x_2044_; lean_object* v_j_2045_; lean_object* v___x_2046_; uint8_t v___x_2047_; 
v_es_2042_ = lean_ctor_get(v_x_2037_, 0);
v___x_2043_ = ((size_t)31ULL);
v___x_2044_ = lean_usize_land(v_x_2038_, v___x_2043_);
v_j_2045_ = lean_usize_to_nat(v___x_2044_);
v___x_2046_ = lean_array_get_size(v_es_2042_);
v___x_2047_ = lean_nat_dec_lt(v_j_2045_, v___x_2046_);
if (v___x_2047_ == 0)
{
lean_dec(v_j_2045_);
lean_dec(v_x_2041_);
lean_dec_ref(v_x_2040_);
return v_x_2037_;
}
else
{
lean_object* v___x_2049_; uint8_t v_isShared_2050_; uint8_t v_isSharedCheck_2089_; 
lean_inc_ref(v_es_2042_);
v_isSharedCheck_2089_ = !lean_is_exclusive(v_x_2037_);
if (v_isSharedCheck_2089_ == 0)
{
lean_object* v_unused_2090_; 
v_unused_2090_ = lean_ctor_get(v_x_2037_, 0);
lean_dec(v_unused_2090_);
v___x_2049_ = v_x_2037_;
v_isShared_2050_ = v_isSharedCheck_2089_;
goto v_resetjp_2048_;
}
else
{
lean_dec(v_x_2037_);
v___x_2049_ = lean_box(0);
v_isShared_2050_ = v_isSharedCheck_2089_;
goto v_resetjp_2048_;
}
v_resetjp_2048_:
{
lean_object* v_xs_2051_; lean_object* v_v_2052_; lean_object* v___x_2053_; lean_object* v_xs_x27_2054_; lean_object* v___y_2056_; 
v_xs_2051_ = lean_ensure_exclusive_array(v_es_2042_);
v_v_2052_ = lean_array_fget_borrowed(v_xs_2051_, v_j_2045_);
v___x_2053_ = lean_box(0);
v_xs_x27_2054_ = lean_array_fset_exclusive_no_dec(v_xs_2051_, v_j_2045_, v___x_2053_);
switch(lean_obj_tag(v_v_2052_))
{
case 0:
{
lean_object* v_key_2061_; lean_object* v_val_2062_; lean_object* v___x_2064_; uint8_t v_isShared_2065_; uint8_t v_isSharedCheck_2074_; 
v_key_2061_ = lean_ctor_get(v_v_2052_, 0);
v_val_2062_ = lean_ctor_get(v_v_2052_, 1);
v_isSharedCheck_2074_ = !lean_is_exclusive(v_v_2052_);
if (v_isSharedCheck_2074_ == 0)
{
v___x_2064_ = v_v_2052_;
v_isShared_2065_ = v_isSharedCheck_2074_;
goto v_resetjp_2063_;
}
else
{
lean_inc(v_val_2062_);
lean_inc(v_key_2061_);
lean_dec(v_v_2052_);
v___x_2064_ = lean_box(0);
v_isShared_2065_ = v_isSharedCheck_2074_;
goto v_resetjp_2063_;
}
v_resetjp_2063_:
{
size_t v___x_2066_; size_t v___x_2067_; uint8_t v___x_2068_; 
v___x_2066_ = lean_ptr_addr(v_x_2040_);
v___x_2067_ = lean_ptr_addr(v_key_2061_);
v___x_2068_ = lean_usize_dec_eq(v___x_2066_, v___x_2067_);
if (v___x_2068_ == 0)
{
lean_object* v___x_2069_; lean_object* v___x_2070_; 
lean_del_object(v___x_2064_);
v___x_2069_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2061_, v_val_2062_, v_x_2040_, v_x_2041_);
v___x_2070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2070_, 0, v___x_2069_);
v___y_2056_ = v___x_2070_;
goto v___jp_2055_;
}
else
{
lean_object* v___x_2072_; 
lean_dec(v_val_2062_);
lean_dec(v_key_2061_);
if (v_isShared_2065_ == 0)
{
lean_ctor_set(v___x_2064_, 1, v_x_2041_);
lean_ctor_set(v___x_2064_, 0, v_x_2040_);
v___x_2072_ = v___x_2064_;
goto v_reusejp_2071_;
}
else
{
lean_object* v_reuseFailAlloc_2073_; 
v_reuseFailAlloc_2073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2073_, 0, v_x_2040_);
lean_ctor_set(v_reuseFailAlloc_2073_, 1, v_x_2041_);
v___x_2072_ = v_reuseFailAlloc_2073_;
goto v_reusejp_2071_;
}
v_reusejp_2071_:
{
v___y_2056_ = v___x_2072_;
goto v___jp_2055_;
}
}
}
}
case 1:
{
lean_object* v_node_2075_; lean_object* v___x_2077_; uint8_t v_isShared_2078_; uint8_t v_isSharedCheck_2087_; 
v_node_2075_ = lean_ctor_get(v_v_2052_, 0);
v_isSharedCheck_2087_ = !lean_is_exclusive(v_v_2052_);
if (v_isSharedCheck_2087_ == 0)
{
v___x_2077_ = v_v_2052_;
v_isShared_2078_ = v_isSharedCheck_2087_;
goto v_resetjp_2076_;
}
else
{
lean_inc(v_node_2075_);
lean_dec(v_v_2052_);
v___x_2077_ = lean_box(0);
v_isShared_2078_ = v_isSharedCheck_2087_;
goto v_resetjp_2076_;
}
v_resetjp_2076_:
{
size_t v___x_2079_; size_t v___x_2080_; size_t v___x_2081_; size_t v___x_2082_; lean_object* v___x_2083_; lean_object* v___x_2085_; 
v___x_2079_ = ((size_t)5ULL);
v___x_2080_ = lean_usize_shift_right(v_x_2038_, v___x_2079_);
v___x_2081_ = ((size_t)1ULL);
v___x_2082_ = lean_usize_add(v_x_2039_, v___x_2081_);
v___x_2083_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___redArg(v_node_2075_, v___x_2080_, v___x_2082_, v_x_2040_, v_x_2041_);
if (v_isShared_2078_ == 0)
{
lean_ctor_set(v___x_2077_, 0, v___x_2083_);
v___x_2085_ = v___x_2077_;
goto v_reusejp_2084_;
}
else
{
lean_object* v_reuseFailAlloc_2086_; 
v_reuseFailAlloc_2086_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2086_, 0, v___x_2083_);
v___x_2085_ = v_reuseFailAlloc_2086_;
goto v_reusejp_2084_;
}
v_reusejp_2084_:
{
v___y_2056_ = v___x_2085_;
goto v___jp_2055_;
}
}
}
case 2:
{
lean_object* v___x_2088_; 
v___x_2088_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2088_, 0, v_x_2040_);
lean_ctor_set(v___x_2088_, 1, v_x_2041_);
v___y_2056_ = v___x_2088_;
goto v___jp_2055_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2055_:
{
lean_object* v___x_2057_; lean_object* v___x_2059_; 
v___x_2057_ = lean_array_fset(v_xs_x27_2054_, v_j_2045_, v___y_2056_);
lean_dec(v_j_2045_);
if (v_isShared_2050_ == 0)
{
lean_ctor_set(v___x_2049_, 0, v___x_2057_);
v___x_2059_ = v___x_2049_;
goto v_reusejp_2058_;
}
else
{
lean_object* v_reuseFailAlloc_2060_; 
v_reuseFailAlloc_2060_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2060_, 0, v___x_2057_);
v___x_2059_ = v_reuseFailAlloc_2060_;
goto v_reusejp_2058_;
}
v_reusejp_2058_:
{
return v___x_2059_;
}
}
}
}
}
else
{
lean_object* v_ks_2091_; lean_object* v_vs_2092_; lean_object* v___x_2094_; uint8_t v_isShared_2095_; uint8_t v_isSharedCheck_2110_; 
v_ks_2091_ = lean_ctor_get(v_x_2037_, 0);
v_vs_2092_ = lean_ctor_get(v_x_2037_, 1);
v_isSharedCheck_2110_ = !lean_is_exclusive(v_x_2037_);
if (v_isSharedCheck_2110_ == 0)
{
v___x_2094_ = v_x_2037_;
v_isShared_2095_ = v_isSharedCheck_2110_;
goto v_resetjp_2093_;
}
else
{
lean_inc(v_vs_2092_);
lean_inc(v_ks_2091_);
lean_dec(v_x_2037_);
v___x_2094_ = lean_box(0);
v_isShared_2095_ = v_isSharedCheck_2110_;
goto v_resetjp_2093_;
}
v_resetjp_2093_:
{
lean_object* v___x_2097_; 
if (v_isShared_2095_ == 0)
{
v___x_2097_ = v___x_2094_;
goto v_reusejp_2096_;
}
else
{
lean_object* v_reuseFailAlloc_2109_; 
v_reuseFailAlloc_2109_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2109_, 0, v_ks_2091_);
lean_ctor_set(v_reuseFailAlloc_2109_, 1, v_vs_2092_);
v___x_2097_ = v_reuseFailAlloc_2109_;
goto v_reusejp_2096_;
}
v_reusejp_2096_:
{
lean_object* v_newNode_2098_; size_t v___x_2099_; uint8_t v___x_2100_; 
v_newNode_2098_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__1___redArg(v___x_2097_, v_x_2040_, v_x_2041_);
v___x_2099_ = ((size_t)7ULL);
v___x_2100_ = lean_usize_dec_le(v___x_2099_, v_x_2039_);
if (v___x_2100_ == 0)
{
lean_object* v___x_2101_; lean_object* v___x_2102_; uint8_t v___x_2103_; 
v___x_2101_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2098_);
v___x_2102_ = lean_unsigned_to_nat(4u);
v___x_2103_ = lean_nat_dec_lt(v___x_2101_, v___x_2102_);
lean_dec(v___x_2101_);
if (v___x_2103_ == 0)
{
lean_object* v_ks_2104_; lean_object* v_vs_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; 
v_ks_2104_ = lean_ctor_get(v_newNode_2098_, 0);
lean_inc_ref(v_ks_2104_);
v_vs_2105_ = lean_ctor_get(v_newNode_2098_, 1);
lean_inc_ref(v_vs_2105_);
lean_dec_ref(v_newNode_2098_);
v___x_2106_ = lean_unsigned_to_nat(0u);
v___x_2107_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___redArg___closed__0);
v___x_2108_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__2___redArg(v_x_2039_, v_ks_2104_, v_vs_2105_, v___x_2106_, v___x_2107_);
lean_dec_ref(v_vs_2105_);
lean_dec_ref(v_ks_2104_);
return v___x_2108_;
}
else
{
return v_newNode_2098_;
}
}
else
{
return v_newNode_2098_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__2___redArg(size_t v_depth_2111_, lean_object* v_keys_2112_, lean_object* v_vals_2113_, lean_object* v_i_2114_, lean_object* v_entries_2115_){
_start:
{
lean_object* v___x_2116_; uint8_t v___x_2117_; 
v___x_2116_ = lean_array_get_size(v_keys_2112_);
v___x_2117_ = lean_nat_dec_lt(v_i_2114_, v___x_2116_);
if (v___x_2117_ == 0)
{
lean_dec(v_i_2114_);
return v_entries_2115_;
}
else
{
lean_object* v_k_2118_; lean_object* v_v_2119_; size_t v___x_2120_; size_t v___x_2121_; size_t v___x_2122_; uint64_t v___x_2123_; size_t v_h_2124_; size_t v___x_2125_; lean_object* v___x_2126_; size_t v___x_2127_; size_t v___x_2128_; size_t v___x_2129_; size_t v_h_2130_; lean_object* v___x_2131_; lean_object* v___x_2132_; 
v_k_2118_ = lean_array_fget_borrowed(v_keys_2112_, v_i_2114_);
v_v_2119_ = lean_array_fget_borrowed(v_vals_2113_, v_i_2114_);
v___x_2120_ = lean_ptr_addr(v_k_2118_);
v___x_2121_ = ((size_t)3ULL);
v___x_2122_ = lean_usize_shift_right(v___x_2120_, v___x_2121_);
v___x_2123_ = lean_usize_to_uint64(v___x_2122_);
v_h_2124_ = lean_uint64_to_usize(v___x_2123_);
v___x_2125_ = ((size_t)5ULL);
v___x_2126_ = lean_unsigned_to_nat(1u);
v___x_2127_ = ((size_t)1ULL);
v___x_2128_ = lean_usize_sub(v_depth_2111_, v___x_2127_);
v___x_2129_ = lean_usize_mul(v___x_2125_, v___x_2128_);
v_h_2130_ = lean_usize_shift_right(v_h_2124_, v___x_2129_);
v___x_2131_ = lean_nat_add(v_i_2114_, v___x_2126_);
lean_dec(v_i_2114_);
lean_inc(v_v_2119_);
lean_inc(v_k_2118_);
v___x_2132_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___redArg(v_entries_2115_, v_h_2130_, v_depth_2111_, v_k_2118_, v_v_2119_);
v_i_2114_ = v___x_2131_;
v_entries_2115_ = v___x_2132_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_2134_, lean_object* v_keys_2135_, lean_object* v_vals_2136_, lean_object* v_i_2137_, lean_object* v_entries_2138_){
_start:
{
size_t v_depth_boxed_2139_; lean_object* v_res_2140_; 
v_depth_boxed_2139_ = lean_unbox_usize(v_depth_2134_);
lean_dec(v_depth_2134_);
v_res_2140_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__2___redArg(v_depth_boxed_2139_, v_keys_2135_, v_vals_2136_, v_i_2137_, v_entries_2138_);
lean_dec_ref(v_vals_2136_);
lean_dec_ref(v_keys_2135_);
return v_res_2140_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_2141_, lean_object* v_x_2142_, lean_object* v_x_2143_, lean_object* v_x_2144_, lean_object* v_x_2145_){
_start:
{
size_t v_x_525076__boxed_2146_; size_t v_x_525077__boxed_2147_; lean_object* v_res_2148_; 
v_x_525076__boxed_2146_ = lean_unbox_usize(v_x_2142_);
lean_dec(v_x_2142_);
v_x_525077__boxed_2147_ = lean_unbox_usize(v_x_2143_);
lean_dec(v_x_2143_);
v_res_2148_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___redArg(v_x_2141_, v_x_525076__boxed_2146_, v_x_525077__boxed_2147_, v_x_2144_, v_x_2145_);
return v_res_2148_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0___redArg(lean_object* v_x_2149_, lean_object* v_x_2150_, lean_object* v_x_2151_){
_start:
{
size_t v___x_2152_; size_t v___x_2153_; size_t v___x_2154_; uint64_t v___x_2155_; size_t v___x_2156_; size_t v___x_2157_; lean_object* v___x_2158_; 
v___x_2152_ = lean_ptr_addr(v_x_2150_);
v___x_2153_ = ((size_t)3ULL);
v___x_2154_ = lean_usize_shift_right(v___x_2152_, v___x_2153_);
v___x_2155_ = lean_usize_to_uint64(v___x_2154_);
v___x_2156_ = lean_uint64_to_usize(v___x_2155_);
v___x_2157_ = ((size_t)1ULL);
v___x_2158_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___redArg(v_x_2149_, v___x_2156_, v___x_2157_, v_x_2150_, v_x_2151_);
return v___x_2158_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___lam__0(lean_object* v_type_2159_, lean_object* v_s_2160_){
_start:
{
lean_object* v_structs_2161_; lean_object* v_typeIdOf_2162_; lean_object* v_exprToStructId_2163_; lean_object* v_exprToStructIdEntries_2164_; lean_object* v_forbiddenNatModules_2165_; lean_object* v_natStructs_2166_; lean_object* v_natTypeIdOf_2167_; lean_object* v_exprToNatStructId_2168_; lean_object* v___x_2170_; uint8_t v_isShared_2171_; uint8_t v_isSharedCheck_2177_; 
v_structs_2161_ = lean_ctor_get(v_s_2160_, 0);
v_typeIdOf_2162_ = lean_ctor_get(v_s_2160_, 1);
v_exprToStructId_2163_ = lean_ctor_get(v_s_2160_, 2);
v_exprToStructIdEntries_2164_ = lean_ctor_get(v_s_2160_, 3);
v_forbiddenNatModules_2165_ = lean_ctor_get(v_s_2160_, 4);
v_natStructs_2166_ = lean_ctor_get(v_s_2160_, 5);
v_natTypeIdOf_2167_ = lean_ctor_get(v_s_2160_, 6);
v_exprToNatStructId_2168_ = lean_ctor_get(v_s_2160_, 7);
v_isSharedCheck_2177_ = !lean_is_exclusive(v_s_2160_);
if (v_isSharedCheck_2177_ == 0)
{
v___x_2170_ = v_s_2160_;
v_isShared_2171_ = v_isSharedCheck_2177_;
goto v_resetjp_2169_;
}
else
{
lean_inc(v_exprToNatStructId_2168_);
lean_inc(v_natTypeIdOf_2167_);
lean_inc(v_natStructs_2166_);
lean_inc(v_forbiddenNatModules_2165_);
lean_inc(v_exprToStructIdEntries_2164_);
lean_inc(v_exprToStructId_2163_);
lean_inc(v_typeIdOf_2162_);
lean_inc(v_structs_2161_);
lean_dec(v_s_2160_);
v___x_2170_ = lean_box(0);
v_isShared_2171_ = v_isSharedCheck_2177_;
goto v_resetjp_2169_;
}
v_resetjp_2169_:
{
lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2175_; 
v___x_2172_ = lean_box(0);
v___x_2173_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0___redArg(v_forbiddenNatModules_2165_, v_type_2159_, v___x_2172_);
if (v_isShared_2171_ == 0)
{
lean_ctor_set(v___x_2170_, 4, v___x_2173_);
v___x_2175_ = v___x_2170_;
goto v_reusejp_2174_;
}
else
{
lean_object* v_reuseFailAlloc_2176_; 
v_reuseFailAlloc_2176_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2176_, 0, v_structs_2161_);
lean_ctor_set(v_reuseFailAlloc_2176_, 1, v_typeIdOf_2162_);
lean_ctor_set(v_reuseFailAlloc_2176_, 2, v_exprToStructId_2163_);
lean_ctor_set(v_reuseFailAlloc_2176_, 3, v_exprToStructIdEntries_2164_);
lean_ctor_set(v_reuseFailAlloc_2176_, 4, v___x_2173_);
lean_ctor_set(v_reuseFailAlloc_2176_, 5, v_natStructs_2166_);
lean_ctor_set(v_reuseFailAlloc_2176_, 6, v_natTypeIdOf_2167_);
lean_ctor_set(v_reuseFailAlloc_2176_, 7, v_exprToNatStructId_2168_);
v___x_2175_ = v_reuseFailAlloc_2176_;
goto v_reusejp_2174_;
}
v_reusejp_2174_:
{
return v___x_2175_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___lam__2(lean_object* v_a_2178_, lean_object* v_00___2179_){
_start:
{
if (!lean_is_scalar(v_a_2178_))
{
uint8_t v___x_2181_; 
v___x_2181_ = 1;
return v___x_2181_;
}
else
{
uint8_t v___x_2180_; 
v___x_2180_ = 0;
return v___x_2180_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___lam__2___boxed(lean_object* v_a_2182_, lean_object* v_00___2183_){
_start:
{
uint8_t v_res_2184_; lean_object* v_r_2185_; 
v_res_2184_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___lam__2(v_a_2182_, v_00___2183_);
lean_dec(v_a_2182_);
v_r_2185_ = lean_box(v_res_2184_);
return v_r_2185_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___lam__1(lean_object* v___x_2186_, lean_object* v_s_2187_){
_start:
{
lean_object* v_structs_2188_; lean_object* v_typeIdOf_2189_; lean_object* v_exprToStructId_2190_; lean_object* v_exprToStructIdEntries_2191_; lean_object* v_forbiddenNatModules_2192_; lean_object* v_natStructs_2193_; lean_object* v_natTypeIdOf_2194_; lean_object* v_exprToNatStructId_2195_; lean_object* v___x_2197_; uint8_t v_isShared_2198_; uint8_t v_isSharedCheck_2203_; 
v_structs_2188_ = lean_ctor_get(v_s_2187_, 0);
v_typeIdOf_2189_ = lean_ctor_get(v_s_2187_, 1);
v_exprToStructId_2190_ = lean_ctor_get(v_s_2187_, 2);
v_exprToStructIdEntries_2191_ = lean_ctor_get(v_s_2187_, 3);
v_forbiddenNatModules_2192_ = lean_ctor_get(v_s_2187_, 4);
v_natStructs_2193_ = lean_ctor_get(v_s_2187_, 5);
v_natTypeIdOf_2194_ = lean_ctor_get(v_s_2187_, 6);
v_exprToNatStructId_2195_ = lean_ctor_get(v_s_2187_, 7);
v_isSharedCheck_2203_ = !lean_is_exclusive(v_s_2187_);
if (v_isSharedCheck_2203_ == 0)
{
v___x_2197_ = v_s_2187_;
v_isShared_2198_ = v_isSharedCheck_2203_;
goto v_resetjp_2196_;
}
else
{
lean_inc(v_exprToNatStructId_2195_);
lean_inc(v_natTypeIdOf_2194_);
lean_inc(v_natStructs_2193_);
lean_inc(v_forbiddenNatModules_2192_);
lean_inc(v_exprToStructIdEntries_2191_);
lean_inc(v_exprToStructId_2190_);
lean_inc(v_typeIdOf_2189_);
lean_inc(v_structs_2188_);
lean_dec(v_s_2187_);
v___x_2197_ = lean_box(0);
v_isShared_2198_ = v_isSharedCheck_2203_;
goto v_resetjp_2196_;
}
v_resetjp_2196_:
{
lean_object* v___x_2199_; lean_object* v___x_2201_; 
v___x_2199_ = lean_array_push(v_structs_2188_, v___x_2186_);
if (v_isShared_2198_ == 0)
{
lean_ctor_set(v___x_2197_, 0, v___x_2199_);
v___x_2201_ = v___x_2197_;
goto v_reusejp_2200_;
}
else
{
lean_object* v_reuseFailAlloc_2202_; 
v_reuseFailAlloc_2202_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_2202_, 0, v___x_2199_);
lean_ctor_set(v_reuseFailAlloc_2202_, 1, v_typeIdOf_2189_);
lean_ctor_set(v_reuseFailAlloc_2202_, 2, v_exprToStructId_2190_);
lean_ctor_set(v_reuseFailAlloc_2202_, 3, v_exprToStructIdEntries_2191_);
lean_ctor_set(v_reuseFailAlloc_2202_, 4, v_forbiddenNatModules_2192_);
lean_ctor_set(v_reuseFailAlloc_2202_, 5, v_natStructs_2193_);
lean_ctor_set(v_reuseFailAlloc_2202_, 6, v_natTypeIdOf_2194_);
lean_ctor_set(v_reuseFailAlloc_2202_, 7, v_exprToNatStructId_2195_);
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
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__4(void){
_start:
{
lean_object* v___x_2210_; lean_object* v___x_2211_; lean_object* v___x_2212_; 
v___x_2210_ = lean_unsigned_to_nat(32u);
v___x_2211_ = lean_mk_empty_array_with_capacity(v___x_2210_);
v___x_2212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2212_, 0, v___x_2211_);
return v___x_2212_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__5(void){
_start:
{
lean_object* v___x_2213_; 
v___x_2213_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2213_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__6(void){
_start:
{
lean_object* v___x_2214_; lean_object* v___x_2215_; 
v___x_2214_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__5);
v___x_2215_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2215_, 0, v___x_2214_);
return v___x_2215_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__19(void){
_start:
{
lean_object* v___x_2237_; lean_object* v___x_2238_; 
v___x_2237_ = lean_unsigned_to_nat(0u);
v___x_2238_ = l_Lean_mkRawNatLit(v___x_2237_);
return v___x_2238_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__42(void){
_start:
{
lean_object* v___x_2272_; lean_object* v___x_2273_; 
v___x_2272_ = l_Lean_Int_mkType;
v___x_2273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2273_, 0, v___x_2272_);
return v___x_2273_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__44(void){
_start:
{
lean_object* v___x_2275_; lean_object* v___x_2276_; 
v___x_2275_ = l_Lean_Nat_mkType;
v___x_2276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2276_, 0, v___x_2275_);
return v___x_2276_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f(lean_object* v_type_2324_, lean_object* v_a_2325_, lean_object* v_a_2326_, lean_object* v_a_2327_, lean_object* v_a_2328_, lean_object* v_a_2329_, lean_object* v_a_2330_, lean_object* v_a_2331_, lean_object* v_a_2332_, lean_object* v_a_2333_, lean_object* v_a_2334_){
_start:
{
lean_object* v___y_2337_; lean_object* v___y_2341_; lean_object* v___y_2342_; lean_object* v___y_2346_; lean_object* v___y_2347_; uint8_t v___y_2348_; lean_object* v___y_2349_; lean_object* v___y_2350_; lean_object* v___y_2351_; lean_object* v___y_2352_; lean_object* v___y_2353_; lean_object* v___y_2354_; lean_object* v___y_2355_; lean_object* v___y_2356_; lean_object* v___y_2357_; lean_object* v___y_2358_; lean_object* v___y_2364_; lean_object* v___y_2365_; uint8_t v___y_2366_; lean_object* v___y_2367_; lean_object* v___y_2368_; lean_object* v___y_2369_; lean_object* v___y_2370_; lean_object* v___y_2371_; lean_object* v___y_2372_; lean_object* v___y_2373_; lean_object* v___y_2374_; lean_object* v___y_2375_; lean_object* v___y_2376_; lean_object* v___y_2377_; lean_object* v___y_2378_; lean_object* v___y_2381_; lean_object* v___y_2382_; uint8_t v___y_2383_; lean_object* v___y_2384_; lean_object* v___y_2385_; lean_object* v___y_2386_; lean_object* v___y_2387_; lean_object* v___y_2388_; lean_object* v___y_2389_; lean_object* v___y_2390_; lean_object* v___y_2391_; lean_object* v___y_2392_; lean_object* v___y_2393_; lean_object* v___y_2394_; lean_object* v___y_2395_; uint8_t v___y_2396_; lean_object* v___f_2404_; lean_object* v___y_2405_; uint8_t v___y_2406_; 
lean_inc_ref_n(v_type_2324_, 2);
v___f_2404_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___lam__0), 2, 1);
lean_closure_set(v___f_2404_, 0, v_type_2324_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel_x3f(v_type_2324_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_);
v___y_2405_ = _res.v0;
v___y_2406_ = _res.v1;
}
if (v___y_2406_ == 0)
{
if (lean_obj_tag(v___y_2405_) == 1)
{
lean_object* v_val_2407_; lean_object* v___x_2409_; uint8_t v_isShared_2410_; uint8_t v_isSharedCheck_2945_; 
v_val_2407_ = lean_ctor_get(v___y_2405_, 0);
v_isSharedCheck_2945_ = !lean_is_exclusive(v___y_2405_);
if (v_isSharedCheck_2945_ == 0)
{
v___x_2409_ = v___y_2405_;
v_isShared_2410_ = v_isSharedCheck_2945_;
goto v_resetjp_2408_;
}
else
{
lean_inc(v_val_2407_);
lean_dec(v___y_2405_);
v___x_2409_ = lean_box(0);
v_isShared_2410_ = v_isSharedCheck_2945_;
goto v_resetjp_2408_;
}
v_resetjp_2408_:
{
lean_object* v___y_2411_; uint8_t v___y_2412_; 
lean_inc_ref(v_type_2324_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getCommRingId_x3f___redArg(v_type_2324_, v_a_2329_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_);
v___y_2411_ = _res.v0;
v___y_2412_ = _res.v1;
}
if (v___y_2412_ == 0)
{
lean_object* v___x_2413_; lean_object* v___y_2414_; uint8_t v___y_2415_; 
v___x_2413_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__1));
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f___redArg(v___x_2413_, v_val_2407_, v_type_2324_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_);
v___y_2414_ = _res.v0;
v___y_2415_ = _res.v1;
}
if (v___y_2415_ == 0)
{
lean_object* v___x_2416_; lean_object* v___y_2417_; uint8_t v___y_2418_; 
v___x_2416_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__3));
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f___redArg(v___x_2416_, v_val_2407_, v_type_2324_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_);
v___y_2417_ = _res.v0;
v___y_2418_ = _res.v1;
}
if (v___y_2418_ == 0)
{
lean_object* v___y_2419_; uint8_t v___y_2420_; 
lean_inc(v___y_2414_);
lean_inc(v___y_2417_);
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f(v_val_2407_, v_type_2324_, v___y_2417_, v___y_2414_, v_a_2329_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_);
v___y_2419_ = _res.v0;
v___y_2420_ = _res.v1;
}
if (v___y_2420_ == 0)
{
lean_object* v___y_2422_; lean_object* v___y_2423_; uint8_t v___y_2424_; lean_object* v___y_2425_; lean_object* v___y_2426_; lean_object* v___y_2427_; lean_object* v___y_2428_; lean_object* v___y_2429_; lean_object* v___y_2430_; lean_object* v___y_2431_; lean_object* v___y_2432_; lean_object* v___y_2433_; lean_object* v___y_2434_; uint8_t v___y_2435_; lean_object* v___y_2436_; lean_object* v___y_2437_; lean_object* v___y_2439_; lean_object* v___y_2440_; uint8_t v___y_2441_; lean_object* v___y_2442_; lean_object* v___y_2443_; lean_object* v___y_2444_; lean_object* v___y_2445_; lean_object* v___y_2446_; lean_object* v___y_2447_; lean_object* v___y_2448_; lean_object* v___y_2449_; lean_object* v___y_2450_; lean_object* v___y_2451_; lean_object* v___y_2452_; lean_object* v___y_2453_; lean_object* v___y_2454_; lean_object* v___y_2455_; lean_object* v___y_2456_; lean_object* v___y_2457_; lean_object* v___y_2458_; lean_object* v___y_2459_; lean_object* v___y_2460_; lean_object* v___y_2461_; lean_object* v___y_2462_; lean_object* v_homomulFn_x3f_2463_; lean_object* v___y_2464_; lean_object* v___y_2465_; lean_object* v___y_2466_; lean_object* v___y_2467_; lean_object* v___y_2468_; lean_object* v___y_2469_; lean_object* v___y_2470_; lean_object* v___y_2471_; lean_object* v___y_2472_; lean_object* v___y_2473_; lean_object* v___y_2496_; lean_object* v___y_2497_; lean_object* v___y_2498_; uint8_t v___y_2499_; lean_object* v___y_2500_; lean_object* v___y_2501_; lean_object* v___y_2502_; lean_object* v___y_2503_; lean_object* v___y_2504_; lean_object* v___y_2505_; lean_object* v___y_2506_; lean_object* v___y_2507_; lean_object* v___y_2508_; lean_object* v___y_2509_; lean_object* v___y_2510_; lean_object* v___y_2511_; lean_object* v___y_2512_; lean_object* v___y_2513_; lean_object* v___y_2514_; lean_object* v___y_2515_; lean_object* v___y_2516_; lean_object* v___y_2517_; lean_object* v___y_2518_; lean_object* v_ltFn_x3f_2519_; lean_object* v___y_2520_; lean_object* v___y_2521_; lean_object* v___y_2522_; lean_object* v___y_2523_; lean_object* v___y_2524_; lean_object* v___y_2525_; lean_object* v___y_2526_; lean_object* v___y_2527_; lean_object* v___y_2528_; lean_object* v___y_2529_; lean_object* v___y_2550_; lean_object* v___y_2551_; lean_object* v___y_2552_; uint8_t v___y_2553_; lean_object* v___y_2554_; lean_object* v___y_2555_; lean_object* v___y_2556_; lean_object* v___y_2557_; lean_object* v___y_2558_; lean_object* v___y_2559_; lean_object* v___y_2560_; lean_object* v___y_2561_; lean_object* v___y_2562_; lean_object* v___y_2563_; lean_object* v___y_2564_; lean_object* v___y_2565_; lean_object* v___y_2566_; lean_object* v___y_2567_; lean_object* v___y_2568_; lean_object* v___y_2569_; lean_object* v___y_2570_; lean_object* v___y_2571_; lean_object* v___y_2572_; lean_object* v_leFn_x3f_2573_; lean_object* v___y_2574_; lean_object* v___y_2575_; lean_object* v___y_2576_; lean_object* v___y_2577_; lean_object* v___y_2578_; lean_object* v___y_2579_; lean_object* v___y_2580_; lean_object* v___y_2581_; lean_object* v___y_2582_; lean_object* v___y_2583_; lean_object* v___y_2593_; lean_object* v___y_2594_; uint8_t v___y_2595_; lean_object* v___y_2596_; lean_object* v___y_2597_; lean_object* v___y_2598_; lean_object* v___y_2599_; lean_object* v___y_2600_; lean_object* v___y_2601_; lean_object* v___y_2602_; lean_object* v___y_2603_; lean_object* v___y_2604_; lean_object* v___y_2605_; lean_object* v___y_2606_; lean_object* v___y_2607_; lean_object* v___y_2608_; lean_object* v___y_2609_; lean_object* v___y_2610_; lean_object* v___y_2611_; lean_object* v___y_2612_; lean_object* v___y_2613_; lean_object* v_charInst_x3f_2614_; lean_object* v___y_2615_; lean_object* v___y_2616_; lean_object* v___y_2617_; lean_object* v___y_2618_; lean_object* v___y_2619_; lean_object* v___y_2620_; lean_object* v___y_2621_; lean_object* v___y_2622_; lean_object* v___y_2623_; lean_object* v___y_2624_; lean_object* v___y_2749_; uint8_t v___y_2750_; 
lean_inc(v___y_2414_);
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f(v_val_2407_, v_type_2324_, v___y_2414_, v_a_2329_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_);
v___y_2749_ = _res.v0;
v___y_2750_ = _res.v1;
}
if (v___y_2750_ == 0)
{
lean_object* v___y_2751_; uint8_t v___y_2752_; 
lean_inc(v___y_2414_);
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkIsPartialOrderInst_x3f(v_val_2407_, v_type_2324_, v___y_2414_, v_a_2329_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_);
v___y_2751_ = _res.v0;
v___y_2752_ = _res.v1;
}
if (v___y_2752_ == 0)
{
lean_object* v___y_2753_; uint8_t v___y_2754_; 
lean_inc(v___y_2414_);
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f(v_val_2407_, v_type_2324_, v___y_2414_, v_a_2329_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_);
v___y_2753_ = _res.v0;
v___y_2754_ = _res.v1;
}
if (v___y_2754_ == 0)
{
lean_object* v___y_2756_; lean_object* v___y_2757_; lean_object* v___y_2758_; lean_object* v___y_2759_; lean_object* v___y_2760_; lean_object* v___y_2761_; lean_object* v___y_2762_; lean_object* v___y_2763_; lean_object* v___y_2764_; lean_object* v___y_2765_; lean_object* v___y_2766_; lean_object* v___y_2767_; lean_object* v___y_2768_; lean_object* v___y_2769_; lean_object* v___y_2770_; lean_object* v___y_2771_; lean_object* v___y_2772_; lean_object* v___y_2773_; lean_object* v___y_2774_; lean_object* v___y_2775_; uint8_t v___y_2776_; lean_object* v___y_2814_; lean_object* v___y_2815_; lean_object* v___y_2816_; lean_object* v___y_2817_; lean_object* v___y_2818_; lean_object* v___y_2819_; lean_object* v___y_2820_; lean_object* v___y_2821_; lean_object* v___y_2822_; lean_object* v___y_2823_; lean_object* v___y_2824_; lean_object* v___y_2825_; uint8_t v___y_2826_; lean_object* v___y_2827_; lean_object* v___y_2828_; lean_object* v___y_2829_; lean_object* v___y_2830_; lean_object* v___y_2831_; lean_object* v___y_2832_; lean_object* v___y_2833_; lean_object* v___y_2834_; lean_object* v___y_2848_; lean_object* v___y_2849_; lean_object* v___y_2850_; lean_object* v___y_2851_; lean_object* v___y_2852_; lean_object* v___y_2853_; lean_object* v___y_2854_; lean_object* v___y_2855_; lean_object* v___y_2856_; lean_object* v___y_2857_; lean_object* v___y_2858_; lean_object* v___y_2859_; uint8_t v___y_2860_; lean_object* v___y_2861_; lean_object* v___y_2862_; lean_object* v___y_2863_; lean_object* v___y_2864_; lean_object* v___y_2865_; lean_object* v___y_2866_; lean_object* v___y_2867_; lean_object* v___y_2870_; lean_object* v___y_2871_; lean_object* v___y_2872_; lean_object* v___y_2873_; lean_object* v___y_2874_; lean_object* v___y_2875_; uint8_t v___y_2876_; lean_object* v___y_2877_; lean_object* v___y_2878_; lean_object* v___y_2879_; lean_object* v___y_2880_; lean_object* v___y_2881_; lean_object* v___y_2882_; lean_object* v___y_2883_; lean_object* v___y_2884_; lean_object* v___y_2885_; lean_object* v___y_2886_; lean_object* v___y_2887_; lean_object* v___y_2888_; lean_object* v___y_2890_; uint8_t v___y_2891_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_2327_);
v___y_2890_ = _res.v0;
v___y_2891_ = _res.v1;
}
if (v___y_2891_ == 0)
{
uint8_t v___y_2893_; uint8_t v_ring_2928_; 
v_ring_2928_ = lean_ctor_get_uint8(v___y_2890_, sizeof(void*)*19 + 23);
lean_dec(v___y_2890_);
if (v_ring_2928_ == 0)
{
v___y_2893_ = v_ring_2928_;
goto v___jp_2892_;
}
else
{
lean_object* v___x_2929_; uint8_t v___x_2930_; 
v___x_2929_ = lean_box(0);
v___x_2930_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___lam__2(v___y_2411_, v___x_2929_);
if (v___x_2930_ == 0)
{
v___y_2893_ = v___x_2930_;
goto v___jp_2892_;
}
else
{
if (!lean_is_scalar(v___y_2749_))
{
uint8_t v___x_2937_; 
v___x_2937_ = 0;
v___y_2893_ = v___x_2937_;
goto v___jp_2892_;
}
else
{
lean_object* v___x_2931_; lean_object* v___y_2932_; uint8_t v___y_2933_; 
lean_dec(v___y_2753_);
lean_dec(v___y_2751_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v___x_2931_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2931_, v___f_2404_, v_a_2325_);
v___y_2932_ = _res.v0;
v___y_2933_ = _res.v1;
}
if (v___y_2933_ == 0)
{
lean_object* v___x_2934_; uint8_t v_tag_2935_; 
lean_dec(v___y_2932_);
v___x_2934_ = lean_box(0);
v_tag_2935_ = 0;
struct lean_results_1 _res = {v___x_2934_, v_tag_2935_};
return _res;
}
else
{
uint8_t v_tag_2936_; 
v_tag_2936_ = 1;
struct lean_results_1 _res = {v___y_2932_, v_tag_2936_};
return _res;
}
}
}
}
v___jp_2892_:
{
lean_object* v___y_2894_; uint8_t v___y_2895_; 
lean_inc(v___y_2411_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getCommRingInst_x3f(v___y_2411_, v_a_2325_, v_a_2326_, v_a_2327_, v_a_2328_, v_a_2329_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_);
v___y_2894_ = _res.v0;
v___y_2895_ = _res.v1;
}
if (v___y_2895_ == 0)
{
lean_object* v___y_2896_; uint8_t v___y_2897_; 
lean_inc(v___y_2894_);
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg(v_val_2407_, v_type_2324_, v___y_2894_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_);
v___y_2896_ = _res.v0;
v___y_2897_ = _res.v1;
}
if (v___y_2897_ == 0)
{
lean_object* v___y_2898_; uint8_t v___y_2899_; 
lean_inc(v___y_2896_);
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg(v_val_2407_, v_type_2324_, v___y_2896_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_);
v___y_2898_ = _res.v0;
v___y_2899_ = _res.v1;
}
if (v___y_2899_ == 0)
{
if (lean_obj_tag(v___y_2898_) == 1)
{
lean_object* v_val_2900_; lean_object* v___x_2901_; lean_object* v___y_2902_; uint8_t v___y_2903_; 
v_val_2900_ = lean_ctor_get(v___y_2898_, 0);
lean_inc(v_val_2900_);
lean_dec_ref_known(v___y_2898_, 1);
v___x_2901_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__62));
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst___redArg(v___x_2901_, v_val_2407_, v_type_2324_, v_a_2329_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_);
v___y_2902_ = _res.v0;
v___y_2903_ = _res.v1;
}
if (v___y_2903_ == 0)
{
lean_object* v___x_2904_; lean_object* v___x_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; lean_object* v___y_2911_; uint8_t v___y_2912_; 
v___x_2904_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__64));
v___x_2905_ = lean_box(0);
lean_inc_n(v_val_2407_, 3);
v___x_2906_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2906_, 0, v_val_2407_);
lean_ctor_set(v___x_2906_, 1, v___x_2905_);
lean_inc_ref(v___x_2906_);
v___x_2907_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2907_, 0, v_val_2407_);
lean_ctor_set(v___x_2907_, 1, v___x_2906_);
lean_inc_ref(v___x_2907_);
v___x_2908_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2908_, 0, v_val_2407_);
lean_ctor_set(v___x_2908_, 1, v___x_2907_);
lean_inc_ref(v___x_2908_);
v___x_2909_ = l_Lean_mkConst(v___x_2904_, v___x_2908_);
lean_inc(v___y_2902_);
lean_inc_ref_n(v_type_2324_, 3);
v___x_2910_ = l_Lean_mkApp4(v___x_2909_, v_type_2324_, v_type_2324_, v_type_2324_, v___y_2902_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_2910_, v_a_2329_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_);
v___y_2911_ = _res.v0;
v___y_2912_ = _res.v1;
}
if (v___y_2912_ == 0)
{
if (lean_obj_tag(v___y_2414_) == 1)
{
if (lean_obj_tag(v___y_2749_) == 1)
{
lean_object* v_val_2913_; lean_object* v_val_2914_; lean_object* v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; lean_object* v___y_2918_; uint8_t v___y_2919_; 
v_val_2913_ = lean_ctor_get(v___y_2414_, 0);
v_val_2914_ = lean_ctor_get(v___y_2749_, 0);
v___x_2915_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__66));
lean_inc_ref(v___x_2906_);
v___x_2916_ = l_Lean_mkConst(v___x_2915_, v___x_2906_);
lean_inc(v_val_2914_);
lean_inc(v_val_2913_);
lean_inc(v___y_2902_);
lean_inc_ref(v_type_2324_);
v___x_2917_ = l_Lean_mkApp4(v___x_2916_, v_type_2324_, v___y_2902_, v_val_2913_, v_val_2914_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_2917_, v_a_2330_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_);
v___y_2918_ = _res.v0;
v___y_2919_ = _res.v1;
}
if (v___y_2919_ == 0)
{
if (!lean_is_scalar(v___y_2918_))
{
if (v___y_2893_ == 0)
{
v___y_2814_ = v_a_2328_;
v___y_2815_ = v___y_2894_;
v___y_2816_ = v___x_2908_;
v___y_2817_ = v_a_2334_;
v___y_2818_ = v_a_2330_;
v___y_2819_ = v_val_2900_;
v___y_2820_ = v_a_2327_;
v___y_2821_ = v_a_2326_;
v___y_2822_ = v_a_2329_;
v___y_2823_ = v___y_2902_;
v___y_2824_ = v_a_2332_;
v___y_2825_ = v_a_2325_;
v___y_2826_ = v___y_2893_;
v___y_2827_ = v_a_2333_;
v___y_2828_ = v___y_2911_;
v___y_2829_ = v___y_2918_;
v___y_2830_ = v___x_2907_;
v___y_2831_ = v_a_2331_;
v___y_2832_ = v___y_2896_;
v___y_2833_ = v___x_2906_;
v___y_2834_ = v___y_2749_;
goto v___jp_2813_;
}
else
{
lean_dec_ref_known(v___y_2749_, 1);
v___y_2848_ = v_a_2328_;
v___y_2849_ = v___y_2894_;
v___y_2850_ = v___x_2908_;
v___y_2851_ = v_a_2334_;
v___y_2852_ = v_a_2330_;
v___y_2853_ = v_val_2900_;
v___y_2854_ = v_a_2327_;
v___y_2855_ = v_a_2326_;
v___y_2856_ = v_a_2329_;
v___y_2857_ = v___y_2902_;
v___y_2858_ = v_a_2332_;
v___y_2859_ = v_a_2325_;
v___y_2860_ = v___y_2893_;
v___y_2861_ = v___y_2911_;
v___y_2862_ = v_a_2333_;
v___y_2863_ = v___x_2907_;
v___y_2864_ = v___y_2918_;
v___y_2865_ = v_a_2331_;
v___y_2866_ = v___x_2906_;
v___y_2867_ = v___y_2896_;
goto v___jp_2847_;
}
}
else
{
lean_dec_ref_known(v___y_2749_, 1);
v___y_2848_ = v_a_2328_;
v___y_2849_ = v___y_2894_;
v___y_2850_ = v___x_2908_;
v___y_2851_ = v_a_2334_;
v___y_2852_ = v_a_2330_;
v___y_2853_ = v_val_2900_;
v___y_2854_ = v_a_2327_;
v___y_2855_ = v_a_2326_;
v___y_2856_ = v_a_2329_;
v___y_2857_ = v___y_2902_;
v___y_2858_ = v_a_2332_;
v___y_2859_ = v_a_2325_;
v___y_2860_ = v___y_2893_;
v___y_2861_ = v___y_2911_;
v___y_2862_ = v_a_2333_;
v___y_2863_ = v___x_2907_;
v___y_2864_ = v___y_2918_;
v___y_2865_ = v_a_2331_;
v___y_2866_ = v___x_2906_;
v___y_2867_ = v___y_2896_;
goto v___jp_2847_;
}
}
else
{
uint8_t v_tag_2920_; 
lean_dec_ref_known(v___y_2749_, 1);
lean_dec_ref_known(v___y_2414_, 1);
lean_dec(v___y_2911_);
lean_dec_ref_known(v___x_2908_, 2);
lean_dec_ref_known(v___x_2907_, 2);
lean_dec_ref_known(v___x_2906_, 2);
lean_dec(v___y_2902_);
lean_dec(v_val_2900_);
lean_dec(v___y_2896_);
lean_dec(v___y_2894_);
lean_dec(v___y_2753_);
lean_dec(v___y_2751_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v_tag_2920_ = 1;
struct lean_results_1 _res = {v___y_2918_, v_tag_2920_};
return _res;
}
}
else
{
lean_dec(v___y_2749_);
v___y_2870_ = v___y_2894_;
v___y_2871_ = v___x_2908_;
v___y_2872_ = v_val_2900_;
v___y_2873_ = v___y_2911_;
v___y_2874_ = v___x_2907_;
v___y_2875_ = v___y_2902_;
v___y_2876_ = v___y_2893_;
v___y_2877_ = v___y_2896_;
v___y_2878_ = v___x_2906_;
v___y_2879_ = v_a_2325_;
v___y_2880_ = v_a_2326_;
v___y_2881_ = v_a_2327_;
v___y_2882_ = v_a_2328_;
v___y_2883_ = v_a_2329_;
v___y_2884_ = v_a_2330_;
v___y_2885_ = v_a_2331_;
v___y_2886_ = v_a_2332_;
v___y_2887_ = v_a_2333_;
v___y_2888_ = v_a_2334_;
goto v___jp_2869_;
}
}
else
{
lean_dec(v___y_2749_);
v___y_2870_ = v___y_2894_;
v___y_2871_ = v___x_2908_;
v___y_2872_ = v_val_2900_;
v___y_2873_ = v___y_2911_;
v___y_2874_ = v___x_2907_;
v___y_2875_ = v___y_2902_;
v___y_2876_ = v___y_2893_;
v___y_2877_ = v___y_2896_;
v___y_2878_ = v___x_2906_;
v___y_2879_ = v_a_2325_;
v___y_2880_ = v_a_2326_;
v___y_2881_ = v_a_2327_;
v___y_2882_ = v_a_2328_;
v___y_2883_ = v_a_2329_;
v___y_2884_ = v_a_2330_;
v___y_2885_ = v_a_2331_;
v___y_2886_ = v_a_2332_;
v___y_2887_ = v_a_2333_;
v___y_2888_ = v_a_2334_;
goto v___jp_2869_;
}
}
else
{
uint8_t v_tag_2921_; 
lean_dec_ref_known(v___x_2908_, 2);
lean_dec_ref_known(v___x_2907_, 2);
lean_dec_ref_known(v___x_2906_, 2);
lean_dec(v___y_2902_);
lean_dec(v_val_2900_);
lean_dec(v___y_2896_);
lean_dec(v___y_2894_);
lean_dec(v___y_2753_);
lean_dec(v___y_2751_);
lean_dec(v___y_2749_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v_tag_2921_ = 1;
struct lean_results_1 _res = {v___y_2911_, v_tag_2921_};
return _res;
}
}
else
{
uint8_t v_tag_2922_; 
lean_dec(v_val_2900_);
lean_dec(v___y_2896_);
lean_dec(v___y_2894_);
lean_dec(v___y_2753_);
lean_dec(v___y_2751_);
lean_dec(v___y_2749_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v_tag_2922_ = 1;
struct lean_results_1 _res = {v___y_2902_, v_tag_2922_};
return _res;
}
}
else
{
lean_object* v___x_2923_; uint8_t v_tag_2924_; 
lean_dec(v___y_2898_);
lean_dec(v___y_2896_);
lean_dec(v___y_2894_);
lean_dec(v___y_2753_);
lean_dec(v___y_2751_);
lean_dec(v___y_2749_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v___x_2923_ = lean_box(0);
v_tag_2924_ = 0;
struct lean_results_1 _res = {v___x_2923_, v_tag_2924_};
return _res;
}
}
else
{
uint8_t v_tag_2925_; 
lean_dec(v___y_2896_);
lean_dec(v___y_2894_);
lean_dec(v___y_2753_);
lean_dec(v___y_2751_);
lean_dec(v___y_2749_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v_tag_2925_ = 1;
struct lean_results_1 _res = {v___y_2898_, v_tag_2925_};
return _res;
}
}
else
{
uint8_t v_tag_2926_; 
lean_dec(v___y_2894_);
lean_dec(v___y_2753_);
lean_dec(v___y_2751_);
lean_dec(v___y_2749_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v_tag_2926_ = 1;
struct lean_results_1 _res = {v___y_2896_, v_tag_2926_};
return _res;
}
}
else
{
uint8_t v_tag_2927_; 
lean_dec(v___y_2753_);
lean_dec(v___y_2751_);
lean_dec(v___y_2749_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v_tag_2927_ = 1;
struct lean_results_1 _res = {v___y_2894_, v_tag_2927_};
return _res;
}
}
}
else
{
uint8_t v_tag_2938_; 
lean_dec(v___y_2753_);
lean_dec(v___y_2751_);
lean_dec(v___y_2749_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v_tag_2938_ = 1;
struct lean_results_1 _res = {v___y_2890_, v_tag_2938_};
return _res;
}
v___jp_2755_:
{
lean_object* v___x_2777_; lean_object* v___y_2778_; uint8_t v___y_2779_; 
v___x_2777_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__50));
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
lean_inc(v___y_2768_);
lean_inc(v___y_2414_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_checkToFieldDefEq_x3f___redArg(v___y_2414_, v___y_2768_, v___y_2751_, v___x_2777_, v_val_2407_, v_type_2324_, v___y_2764_, v___y_2760_, v___y_2773_, v___y_2766_, v___y_2770_, v___y_2759_);
v___y_2778_ = _res.v0;
v___y_2779_ = _res.v1;
}
if (v___y_2779_ == 0)
{
lean_object* v___x_2780_; lean_object* v___y_2781_; uint8_t v___y_2782_; 
v___x_2780_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__53));
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
lean_inc(v___y_2414_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_checkToFieldDefEq_x3f___redArg(v___y_2414_, v___y_2778_, v___y_2753_, v___x_2780_, v_val_2407_, v_type_2324_, v___y_2764_, v___y_2760_, v___y_2773_, v___y_2766_, v___y_2770_, v___y_2759_);
v___y_2781_ = _res.v0;
v___y_2782_ = _res.v1;
}
if (v___y_2782_ == 0)
{
lean_object* v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___y_2793_; uint8_t v___y_2794_; 
v___x_2783_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__0));
v___x_2784_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkRingInst_x3f___redArg___closed__1));
v___x_2785_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__2));
v___x_2786_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__55));
lean_inc_n(v___y_2774_, 2);
v___x_2787_ = l_Lean_mkConst(v___x_2786_, v___y_2774_);
lean_inc_ref(v___y_2761_);
lean_inc_ref_n(v_type_2324_, 3);
v___x_2788_ = l_Lean_mkAppB(v___x_2787_, v_type_2324_, v___y_2761_);
v___x_2789_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__56));
v___x_2790_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__58));
v___x_2791_ = l_Lean_mkConst(v___x_2790_, v___y_2774_);
lean_inc_ref(v___x_2788_);
v___x_2792_ = l_Lean_mkAppB(v___x_2791_, v_type_2324_, v___x_2788_);
lean_inc(v___y_2775_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkSemiringInst_x3f___redArg(v_val_2407_, v_type_2324_, v___y_2775_, v___y_2760_, v___y_2773_, v___y_2766_, v___y_2770_, v___y_2759_);
v___y_2793_ = _res.v0;
v___y_2794_ = _res.v1;
}
if (v___y_2794_ == 0)
{
lean_object* v___x_2795_; lean_object* v___y_2796_; uint8_t v___y_2797_; 
v___x_2795_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__60));
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f___redArg(v___x_2795_, v_val_2407_, v_type_2324_, v___y_2760_, v___y_2773_, v___y_2766_, v___y_2770_, v___y_2759_);
v___y_2796_ = _res.v0;
v___y_2797_ = _res.v1;
}
if (v___y_2797_ == 0)
{
lean_object* v___y_2798_; uint8_t v___y_2799_; 
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOne_x3f(v_val_2407_, v_type_2324_, v___y_2767_, v___y_2763_, v___y_2762_, v___y_2756_, v___y_2764_, v___y_2760_, v___y_2773_, v___y_2766_, v___y_2770_, v___y_2759_);
v___y_2798_ = _res.v0;
v___y_2799_ = _res.v1;
}
if (v___y_2799_ == 0)
{
lean_object* v___y_2800_; uint8_t v___y_2801_; 
lean_inc(v___y_2768_);
lean_inc(v___y_2417_);
lean_inc(v___y_2414_);
lean_inc(v___y_2793_);
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkOrderedRingInst_x3f___redArg(v_val_2407_, v_type_2324_, v___y_2793_, v___y_2414_, v___y_2417_, v___y_2768_, v___y_2764_, v___y_2760_, v___y_2773_, v___y_2766_, v___y_2770_, v___y_2759_);
v___y_2800_ = _res.v0;
v___y_2801_ = _res.v1;
}
if (v___y_2801_ == 0)
{
if (lean_obj_tag(v___y_2793_) == 1)
{
lean_object* v_val_2802_; lean_object* v___y_2803_; uint8_t v___y_2804_; 
v_val_2802_ = lean_ctor_get(v___y_2793_, 0);
lean_inc(v_val_2802_);
lean_dec_ref_known(v___y_2793_, 1);
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getIsCharInst_x3f(v_val_2407_, v_type_2324_, v_val_2802_, v___y_2764_, v___y_2760_, v___y_2773_, v___y_2766_, v___y_2770_, v___y_2759_);
v___y_2803_ = _res.v0;
v___y_2804_ = _res.v1;
}
if (v___y_2804_ == 0)
{
v___y_2593_ = v___y_2758_;
v___y_2594_ = v___y_2757_;
v___y_2595_ = v___y_2776_;
v___y_2596_ = v___y_2761_;
v___y_2597_ = v___x_2784_;
v___y_2598_ = v___y_2765_;
v___y_2599_ = v___x_2792_;
v___y_2600_ = v___y_2768_;
v___y_2601_ = v___y_2800_;
v___y_2602_ = v___x_2788_;
v___y_2603_ = v___x_2783_;
v___y_2604_ = v___y_2798_;
v___y_2605_ = v___y_2796_;
v___y_2606_ = v___y_2781_;
v___y_2607_ = v___y_2769_;
v___y_2608_ = v___x_2785_;
v___y_2609_ = v___y_2772_;
v___y_2610_ = v___y_2771_;
v___y_2611_ = v___x_2789_;
v___y_2612_ = v___y_2775_;
v___y_2613_ = v___y_2774_;
v_charInst_x3f_2614_ = v___y_2803_;
v___y_2615_ = v___y_2767_;
v___y_2616_ = v___y_2763_;
v___y_2617_ = v___y_2762_;
v___y_2618_ = v___y_2756_;
v___y_2619_ = v___y_2764_;
v___y_2620_ = v___y_2760_;
v___y_2621_ = v___y_2773_;
v___y_2622_ = v___y_2766_;
v___y_2623_ = v___y_2770_;
v___y_2624_ = v___y_2759_;
goto v___jp_2592_;
}
else
{
uint8_t v_tag_2805_; 
lean_dec(v___y_2800_);
lean_dec(v___y_2798_);
lean_dec(v___y_2796_);
lean_dec_ref(v___x_2792_);
lean_dec_ref(v___x_2788_);
lean_dec(v___y_2781_);
lean_dec(v___y_2775_);
lean_dec(v___y_2774_);
lean_dec(v___y_2772_);
lean_dec(v___y_2771_);
lean_dec_ref(v___y_2769_);
lean_dec(v___y_2768_);
lean_dec_ref(v___y_2765_);
lean_dec_ref(v___y_2761_);
lean_dec(v___y_2758_);
lean_dec(v___y_2757_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2805_ = 1;
struct lean_results_1 _res = {v___y_2803_, v_tag_2805_};
return _res;
}
}
else
{
lean_object* v___x_2806_; 
lean_dec(v___y_2793_);
v___x_2806_ = lean_box(0);
v___y_2593_ = v___y_2758_;
v___y_2594_ = v___y_2757_;
v___y_2595_ = v___y_2776_;
v___y_2596_ = v___y_2761_;
v___y_2597_ = v___x_2784_;
v___y_2598_ = v___y_2765_;
v___y_2599_ = v___x_2792_;
v___y_2600_ = v___y_2768_;
v___y_2601_ = v___y_2800_;
v___y_2602_ = v___x_2788_;
v___y_2603_ = v___x_2783_;
v___y_2604_ = v___y_2798_;
v___y_2605_ = v___y_2796_;
v___y_2606_ = v___y_2781_;
v___y_2607_ = v___y_2769_;
v___y_2608_ = v___x_2785_;
v___y_2609_ = v___y_2772_;
v___y_2610_ = v___y_2771_;
v___y_2611_ = v___x_2789_;
v___y_2612_ = v___y_2775_;
v___y_2613_ = v___y_2774_;
v_charInst_x3f_2614_ = v___x_2806_;
v___y_2615_ = v___y_2767_;
v___y_2616_ = v___y_2763_;
v___y_2617_ = v___y_2762_;
v___y_2618_ = v___y_2756_;
v___y_2619_ = v___y_2764_;
v___y_2620_ = v___y_2760_;
v___y_2621_ = v___y_2773_;
v___y_2622_ = v___y_2766_;
v___y_2623_ = v___y_2770_;
v___y_2624_ = v___y_2759_;
goto v___jp_2592_;
}
}
else
{
uint8_t v_tag_2807_; 
lean_dec(v___y_2798_);
lean_dec(v___y_2796_);
lean_dec(v___y_2793_);
lean_dec_ref(v___x_2792_);
lean_dec_ref(v___x_2788_);
lean_dec(v___y_2781_);
lean_dec(v___y_2775_);
lean_dec(v___y_2774_);
lean_dec(v___y_2772_);
lean_dec(v___y_2771_);
lean_dec_ref(v___y_2769_);
lean_dec(v___y_2768_);
lean_dec_ref(v___y_2765_);
lean_dec_ref(v___y_2761_);
lean_dec(v___y_2758_);
lean_dec(v___y_2757_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2807_ = 1;
struct lean_results_1 _res = {v___y_2800_, v_tag_2807_};
return _res;
}
}
else
{
uint8_t v_tag_2808_; 
lean_dec(v___y_2796_);
lean_dec(v___y_2793_);
lean_dec_ref(v___x_2792_);
lean_dec_ref(v___x_2788_);
lean_dec(v___y_2781_);
lean_dec(v___y_2775_);
lean_dec(v___y_2774_);
lean_dec(v___y_2772_);
lean_dec(v___y_2771_);
lean_dec_ref(v___y_2769_);
lean_dec(v___y_2768_);
lean_dec_ref(v___y_2765_);
lean_dec_ref(v___y_2761_);
lean_dec(v___y_2758_);
lean_dec(v___y_2757_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2808_ = 1;
struct lean_results_1 _res = {v___y_2798_, v_tag_2808_};
return _res;
}
}
else
{
uint8_t v_tag_2809_; 
lean_dec(v___y_2793_);
lean_dec_ref(v___x_2792_);
lean_dec_ref(v___x_2788_);
lean_dec(v___y_2781_);
lean_dec(v___y_2775_);
lean_dec(v___y_2774_);
lean_dec(v___y_2772_);
lean_dec(v___y_2771_);
lean_dec_ref(v___y_2769_);
lean_dec(v___y_2768_);
lean_dec_ref(v___y_2765_);
lean_dec_ref(v___y_2761_);
lean_dec(v___y_2758_);
lean_dec(v___y_2757_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2809_ = 1;
struct lean_results_1 _res = {v___y_2796_, v_tag_2809_};
return _res;
}
}
else
{
uint8_t v_tag_2810_; 
lean_dec_ref(v___x_2792_);
lean_dec_ref(v___x_2788_);
lean_dec(v___y_2781_);
lean_dec(v___y_2775_);
lean_dec(v___y_2774_);
lean_dec(v___y_2772_);
lean_dec(v___y_2771_);
lean_dec_ref(v___y_2769_);
lean_dec(v___y_2768_);
lean_dec_ref(v___y_2765_);
lean_dec_ref(v___y_2761_);
lean_dec(v___y_2758_);
lean_dec(v___y_2757_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2810_ = 1;
struct lean_results_1 _res = {v___y_2793_, v_tag_2810_};
return _res;
}
}
else
{
uint8_t v_tag_2811_; 
lean_dec(v___y_2775_);
lean_dec(v___y_2774_);
lean_dec(v___y_2772_);
lean_dec(v___y_2771_);
lean_dec_ref(v___y_2769_);
lean_dec(v___y_2768_);
lean_dec_ref(v___y_2765_);
lean_dec_ref(v___y_2761_);
lean_dec(v___y_2758_);
lean_dec(v___y_2757_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2811_ = 1;
struct lean_results_1 _res = {v___y_2781_, v_tag_2811_};
return _res;
}
}
else
{
uint8_t v_tag_2812_; 
lean_dec(v___y_2775_);
lean_dec(v___y_2774_);
lean_dec(v___y_2772_);
lean_dec(v___y_2771_);
lean_dec_ref(v___y_2769_);
lean_dec(v___y_2768_);
lean_dec_ref(v___y_2765_);
lean_dec_ref(v___y_2761_);
lean_dec(v___y_2758_);
lean_dec(v___y_2757_);
lean_dec(v___y_2753_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2812_ = 1;
struct lean_results_1 _res = {v___y_2778_, v_tag_2812_};
return _res;
}
}
v___jp_2813_:
{
lean_object* v___y_2835_; uint8_t v___y_2836_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v___y_2820_);
v___y_2835_ = _res.v0;
v___y_2836_ = _res.v1;
}
if (v___y_2836_ == 0)
{
uint8_t v_ring_2837_; 
v_ring_2837_ = lean_ctor_get_uint8(v___y_2835_, sizeof(void*)*19 + 23);
lean_dec(v___y_2835_);
if (v_ring_2837_ == 0)
{
lean_dec_ref(v___f_2404_);
v___y_2756_ = v___y_2814_;
v___y_2757_ = v___y_2815_;
v___y_2758_ = v___y_2816_;
v___y_2759_ = v___y_2817_;
v___y_2760_ = v___y_2818_;
v___y_2761_ = v___y_2819_;
v___y_2762_ = v___y_2820_;
v___y_2763_ = v___y_2821_;
v___y_2764_ = v___y_2822_;
v___y_2765_ = v___y_2823_;
v___y_2766_ = v___y_2824_;
v___y_2767_ = v___y_2825_;
v___y_2768_ = v___y_2834_;
v___y_2769_ = v___y_2828_;
v___y_2770_ = v___y_2827_;
v___y_2771_ = v___y_2830_;
v___y_2772_ = v___y_2829_;
v___y_2773_ = v___y_2831_;
v___y_2774_ = v___y_2833_;
v___y_2775_ = v___y_2832_;
v___y_2776_ = v_ring_2837_;
goto v___jp_2755_;
}
else
{
lean_object* v___x_2838_; uint8_t v___x_2839_; 
v___x_2838_ = lean_box(0);
v___x_2839_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___lam__2(v___y_2411_, v___x_2838_);
if (v___x_2839_ == 0)
{
lean_dec_ref(v___f_2404_);
v___y_2756_ = v___y_2814_;
v___y_2757_ = v___y_2815_;
v___y_2758_ = v___y_2816_;
v___y_2759_ = v___y_2817_;
v___y_2760_ = v___y_2818_;
v___y_2761_ = v___y_2819_;
v___y_2762_ = v___y_2820_;
v___y_2763_ = v___y_2821_;
v___y_2764_ = v___y_2822_;
v___y_2765_ = v___y_2823_;
v___y_2766_ = v___y_2824_;
v___y_2767_ = v___y_2825_;
v___y_2768_ = v___y_2834_;
v___y_2769_ = v___y_2828_;
v___y_2770_ = v___y_2827_;
v___y_2771_ = v___y_2830_;
v___y_2772_ = v___y_2829_;
v___y_2773_ = v___y_2831_;
v___y_2774_ = v___y_2833_;
v___y_2775_ = v___y_2832_;
v___y_2776_ = v___x_2839_;
goto v___jp_2755_;
}
else
{
if (!lean_is_scalar(v___y_2834_))
{
lean_dec_ref(v___f_2404_);
v___y_2756_ = v___y_2814_;
v___y_2757_ = v___y_2815_;
v___y_2758_ = v___y_2816_;
v___y_2759_ = v___y_2817_;
v___y_2760_ = v___y_2818_;
v___y_2761_ = v___y_2819_;
v___y_2762_ = v___y_2820_;
v___y_2763_ = v___y_2821_;
v___y_2764_ = v___y_2822_;
v___y_2765_ = v___y_2823_;
v___y_2766_ = v___y_2824_;
v___y_2767_ = v___y_2825_;
v___y_2768_ = v___y_2834_;
v___y_2769_ = v___y_2828_;
v___y_2770_ = v___y_2827_;
v___y_2771_ = v___y_2830_;
v___y_2772_ = v___y_2829_;
v___y_2773_ = v___y_2831_;
v___y_2774_ = v___y_2833_;
v___y_2775_ = v___y_2832_;
v___y_2776_ = v___y_2826_;
goto v___jp_2755_;
}
else
{
lean_object* v___x_2840_; lean_object* v___y_2841_; uint8_t v___y_2842_; 
lean_dec(v___y_2833_);
lean_dec(v___y_2832_);
lean_dec(v___y_2830_);
lean_dec(v___y_2829_);
lean_dec_ref(v___y_2828_);
lean_dec_ref(v___y_2823_);
lean_dec_ref(v___y_2819_);
lean_dec(v___y_2816_);
lean_dec(v___y_2815_);
lean_dec(v___y_2753_);
lean_dec(v___y_2751_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v___x_2840_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2840_, v___f_2404_, v___y_2825_);
v___y_2841_ = _res.v0;
v___y_2842_ = _res.v1;
}
if (v___y_2842_ == 0)
{
lean_object* v___x_2843_; uint8_t v_tag_2844_; 
lean_dec(v___y_2841_);
v___x_2843_ = lean_box(0);
v_tag_2844_ = 0;
struct lean_results_1 _res = {v___x_2843_, v_tag_2844_};
return _res;
}
else
{
uint8_t v_tag_2845_; 
v_tag_2845_ = 1;
struct lean_results_1 _res = {v___y_2841_, v_tag_2845_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2846_; 
lean_dec(v___y_2834_);
lean_dec(v___y_2833_);
lean_dec(v___y_2832_);
lean_dec(v___y_2830_);
lean_dec(v___y_2829_);
lean_dec_ref(v___y_2828_);
lean_dec_ref(v___y_2823_);
lean_dec_ref(v___y_2819_);
lean_dec(v___y_2816_);
lean_dec(v___y_2815_);
lean_dec(v___y_2753_);
lean_dec(v___y_2751_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v_tag_2846_ = 1;
struct lean_results_1 _res = {v___y_2835_, v_tag_2846_};
return _res;
}
}
v___jp_2847_:
{
lean_object* v___x_2868_; 
v___x_2868_ = lean_box(0);
v___y_2814_ = v___y_2848_;
v___y_2815_ = v___y_2849_;
v___y_2816_ = v___y_2850_;
v___y_2817_ = v___y_2851_;
v___y_2818_ = v___y_2852_;
v___y_2819_ = v___y_2853_;
v___y_2820_ = v___y_2854_;
v___y_2821_ = v___y_2855_;
v___y_2822_ = v___y_2856_;
v___y_2823_ = v___y_2857_;
v___y_2824_ = v___y_2858_;
v___y_2825_ = v___y_2859_;
v___y_2826_ = v___y_2860_;
v___y_2827_ = v___y_2862_;
v___y_2828_ = v___y_2861_;
v___y_2829_ = v___y_2864_;
v___y_2830_ = v___y_2863_;
v___y_2831_ = v___y_2865_;
v___y_2832_ = v___y_2867_;
v___y_2833_ = v___y_2866_;
v___y_2834_ = v___x_2868_;
goto v___jp_2813_;
}
v___jp_2869_:
{
lean_object* v___x_2889_; 
v___x_2889_ = lean_box(0);
v___y_2848_ = v___y_2882_;
v___y_2849_ = v___y_2870_;
v___y_2850_ = v___y_2871_;
v___y_2851_ = v___y_2888_;
v___y_2852_ = v___y_2884_;
v___y_2853_ = v___y_2872_;
v___y_2854_ = v___y_2881_;
v___y_2855_ = v___y_2880_;
v___y_2856_ = v___y_2883_;
v___y_2857_ = v___y_2875_;
v___y_2858_ = v___y_2886_;
v___y_2859_ = v___y_2879_;
v___y_2860_ = v___y_2876_;
v___y_2861_ = v___y_2873_;
v___y_2862_ = v___y_2887_;
v___y_2863_ = v___y_2874_;
v___y_2864_ = v___x_2889_;
v___y_2865_ = v___y_2885_;
v___y_2866_ = v___y_2878_;
v___y_2867_ = v___y_2877_;
goto v___jp_2847_;
}
}
else
{
uint8_t v_tag_2939_; 
lean_dec(v___y_2751_);
lean_dec(v___y_2749_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v_tag_2939_ = 1;
struct lean_results_1 _res = {v___y_2753_, v_tag_2939_};
return _res;
}
}
else
{
uint8_t v_tag_2940_; 
lean_dec(v___y_2749_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v_tag_2940_ = 1;
struct lean_results_1 _res = {v___y_2751_, v_tag_2940_};
return _res;
}
}
else
{
uint8_t v_tag_2941_; 
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v_tag_2941_ = 1;
struct lean_results_1 _res = {v___y_2749_, v_tag_2941_};
return _res;
}
v___jp_2421_:
{
if (!lean_is_scalar(v___y_2419_))
{
lean_dec_ref_known(v___y_2419_, 1);
v___y_2381_ = v___y_2422_;
v___y_2382_ = v___y_2423_;
v___y_2383_ = v___y_2424_;
v___y_2384_ = v___y_2425_;
v___y_2385_ = v___y_2426_;
v___y_2386_ = v___y_2427_;
v___y_2387_ = v___y_2428_;
v___y_2388_ = v___y_2429_;
v___y_2389_ = v___y_2430_;
v___y_2390_ = v___y_2431_;
v___y_2391_ = v___y_2432_;
v___y_2392_ = v___y_2433_;
v___y_2393_ = v___y_2434_;
v___y_2394_ = v___y_2436_;
v___y_2395_ = v___y_2437_;
v___y_2396_ = v___y_2435_;
goto v___jp_2380_;
}
else
{
v___y_2381_ = v___y_2422_;
v___y_2382_ = v___y_2423_;
v___y_2383_ = v___y_2424_;
v___y_2384_ = v___y_2425_;
v___y_2385_ = v___y_2426_;
v___y_2386_ = v___y_2427_;
v___y_2387_ = v___y_2428_;
v___y_2388_ = v___y_2429_;
v___y_2389_ = v___y_2430_;
v___y_2390_ = v___y_2431_;
v___y_2391_ = v___y_2432_;
v___y_2392_ = v___y_2433_;
v___y_2393_ = v___y_2434_;
v___y_2394_ = v___y_2436_;
v___y_2395_ = v___y_2437_;
v___y_2396_ = v___y_2424_;
goto v___jp_2380_;
}
}
v___jp_2438_:
{
lean_object* v___y_2474_; uint8_t v___y_2475_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(v___y_2464_, v___y_2472_);
v___y_2474_ = _res.v0;
v___y_2475_ = _res.v1;
}
if (v___y_2475_ == 0)
{
lean_object* v_structs_2476_; lean_object* v___x_2477_; lean_object* v___x_2478_; lean_object* v___x_2479_; lean_object* v___x_2480_; size_t v___x_2481_; lean_object* v___x_2482_; lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; lean_object* v___x_2486_; lean_object* v___f_2487_; lean_object* v___x_2488_; lean_object* v___y_2489_; uint8_t v___y_2490_; 
v_structs_2476_ = lean_ctor_get(v___y_2474_, 0);
lean_inc_ref(v_structs_2476_);
lean_dec(v___y_2474_);
v___x_2477_ = lean_array_get_size(v_structs_2476_);
lean_dec_ref(v_structs_2476_);
v___x_2478_ = lean_unsigned_to_nat(32u);
v___x_2479_ = lean_mk_empty_array_with_capacity(v___x_2478_);
v___x_2480_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__4);
v___x_2481_ = ((size_t)5ULL);
lean_inc(v___y_2455_);
v___x_2482_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2482_, 0, v___x_2480_);
lean_ctor_set(v___x_2482_, 1, v___x_2479_);
lean_ctor_set(v___x_2482_, 2, v___y_2455_);
lean_ctor_set(v___x_2482_, 3, v___y_2455_);
lean_ctor_set_usize(v___x_2482_, 4, v___x_2481_);
v___x_2483_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__6, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__6);
v___x_2484_ = lean_box(0);
v___x_2485_ = lean_box(0);
lean_inc_ref_n(v___x_2482_, 7);
lean_inc(v___y_2451_);
lean_inc(v___y_2444_);
lean_inc(v___y_2453_);
lean_inc(v___y_2448_);
lean_inc(v___y_2462_);
lean_inc(v___y_2419_);
v___x_2486_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v___x_2486_, 0, v___x_2477_);
lean_ctor_set(v___x_2486_, 1, v___y_2411_);
lean_ctor_set(v___x_2486_, 2, v_type_2324_);
lean_ctor_set(v___x_2486_, 3, v_val_2407_);
lean_ctor_set(v___x_2486_, 4, v___y_2442_);
lean_ctor_set(v___x_2486_, 5, v___y_2414_);
lean_ctor_set(v___x_2486_, 6, v___y_2417_);
lean_ctor_set(v___x_2486_, 7, v___y_2419_);
lean_ctor_set(v___x_2486_, 8, v___y_2447_);
lean_ctor_set(v___x_2486_, 9, v___y_2457_);
lean_ctor_set(v___x_2486_, 10, v___y_2454_);
lean_ctor_set(v___x_2486_, 11, v___y_2450_);
lean_ctor_set(v___x_2486_, 12, v___y_2462_);
lean_ctor_set(v___x_2486_, 13, v___y_2440_);
lean_ctor_set(v___x_2486_, 14, v___y_2448_);
lean_ctor_set(v___x_2486_, 15, v___y_2453_);
lean_ctor_set(v___x_2486_, 16, v___y_2444_);
lean_ctor_set(v___x_2486_, 17, v___y_2439_);
lean_ctor_set(v___x_2486_, 18, v___y_2446_);
lean_ctor_set(v___x_2486_, 19, v___y_2451_);
lean_ctor_set(v___x_2486_, 20, v___y_2459_);
lean_ctor_set(v___x_2486_, 21, v___y_2449_);
lean_ctor_set(v___x_2486_, 22, v___y_2456_);
lean_ctor_set(v___x_2486_, 23, v___y_2458_);
lean_ctor_set(v___x_2486_, 24, v___y_2445_);
lean_ctor_set(v___x_2486_, 25, v___y_2443_);
lean_ctor_set(v___x_2486_, 26, v___y_2452_);
lean_ctor_set(v___x_2486_, 27, v_homomulFn_x3f_2463_);
lean_ctor_set(v___x_2486_, 28, v___y_2461_);
lean_ctor_set(v___x_2486_, 29, v___y_2460_);
lean_ctor_set(v___x_2486_, 30, v___x_2482_);
lean_ctor_set(v___x_2486_, 31, v___x_2483_);
lean_ctor_set(v___x_2486_, 32, v___x_2482_);
lean_ctor_set(v___x_2486_, 33, v___x_2482_);
lean_ctor_set(v___x_2486_, 34, v___x_2482_);
lean_ctor_set(v___x_2486_, 35, v___x_2482_);
lean_ctor_set(v___x_2486_, 36, v___x_2484_);
lean_ctor_set(v___x_2486_, 37, v___x_2483_);
lean_ctor_set(v___x_2486_, 38, v___x_2482_);
lean_ctor_set(v___x_2486_, 39, v___x_2485_);
lean_ctor_set(v___x_2486_, 40, v___x_2482_);
lean_ctor_set(v___x_2486_, 41, v___x_2482_);
lean_ctor_set_uint8(v___x_2486_, sizeof(void*)*42, v___y_2441_);
v___f_2487_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___lam__1), 2, 1);
lean_closure_set(v___f_2487_, 0, v___x_2486_);
v___x_2488_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_2488_, v___f_2487_, v___y_2464_);
v___y_2489_ = _res.v0;
v___y_2490_ = _res.v1;
}
if (v___y_2490_ == 0)
{
lean_dec(v___y_2489_);
if (lean_obj_tag(v___y_2451_) == 1)
{
if (!lean_is_scalar(v___y_2462_))
{
lean_object* v_val_2491_; uint8_t v___x_2492_; 
lean_dec_ref_known(v___y_2462_, 1);
v_val_2491_ = lean_ctor_get(v___y_2451_, 0);
lean_inc(v_val_2491_);
lean_dec_ref_known(v___y_2451_, 1);
v___x_2492_ = 1;
if (!lean_is_scalar(v___y_2448_))
{
lean_dec_ref_known(v___y_2448_, 1);
v___y_2422_ = v___y_2468_;
v___y_2423_ = v___x_2477_;
v___y_2424_ = v___y_2441_;
v___y_2425_ = v___y_2444_;
v___y_2426_ = v___y_2465_;
v___y_2427_ = v___y_2467_;
v___y_2428_ = v_val_2491_;
v___y_2429_ = v___y_2469_;
v___y_2430_ = v___y_2464_;
v___y_2431_ = v___y_2472_;
v___y_2432_ = v___y_2470_;
v___y_2433_ = v___y_2473_;
v___y_2434_ = v___y_2466_;
v___y_2435_ = v___x_2492_;
v___y_2436_ = v___y_2453_;
v___y_2437_ = v___y_2471_;
goto v___jp_2421_;
}
else
{
if (v___y_2441_ == 0)
{
lean_dec(v___y_2419_);
v___y_2364_ = v___y_2468_;
v___y_2365_ = v___x_2477_;
v___y_2366_ = v___y_2441_;
v___y_2367_ = v___y_2444_;
v___y_2368_ = v___y_2465_;
v___y_2369_ = v___y_2467_;
v___y_2370_ = v_val_2491_;
v___y_2371_ = v___y_2469_;
v___y_2372_ = v___y_2464_;
v___y_2373_ = v___y_2472_;
v___y_2374_ = v___y_2470_;
v___y_2375_ = v___y_2473_;
v___y_2376_ = v___y_2466_;
v___y_2377_ = v___y_2453_;
v___y_2378_ = v___y_2471_;
goto v___jp_2363_;
}
else
{
v___y_2422_ = v___y_2468_;
v___y_2423_ = v___x_2477_;
v___y_2424_ = v___y_2441_;
v___y_2425_ = v___y_2444_;
v___y_2426_ = v___y_2465_;
v___y_2427_ = v___y_2467_;
v___y_2428_ = v_val_2491_;
v___y_2429_ = v___y_2469_;
v___y_2430_ = v___y_2464_;
v___y_2431_ = v___y_2472_;
v___y_2432_ = v___y_2470_;
v___y_2433_ = v___y_2473_;
v___y_2434_ = v___y_2466_;
v___y_2435_ = v___x_2492_;
v___y_2436_ = v___y_2453_;
v___y_2437_ = v___y_2471_;
goto v___jp_2421_;
}
}
}
else
{
lean_dec_ref_known(v___y_2451_, 1);
lean_dec(v___y_2453_);
lean_dec(v___y_2448_);
lean_dec(v___y_2444_);
lean_dec(v___y_2419_);
v___y_2337_ = v___x_2477_;
goto v___jp_2336_;
}
}
else
{
lean_dec(v___y_2462_);
lean_dec(v___y_2453_);
lean_dec(v___y_2451_);
lean_dec(v___y_2448_);
lean_dec(v___y_2444_);
lean_dec(v___y_2419_);
v___y_2337_ = v___x_2477_;
goto v___jp_2336_;
}
}
else
{
uint8_t v_tag_2493_; 
lean_dec(v___y_2462_);
lean_dec(v___y_2453_);
lean_dec(v___y_2451_);
lean_dec(v___y_2448_);
lean_dec(v___y_2444_);
lean_dec(v___y_2419_);
v_tag_2493_ = 1;
struct lean_results_1 _res = {v___y_2489_, v_tag_2493_};
return _res;
}
}
else
{
uint8_t v_tag_2494_; 
lean_dec(v_homomulFn_x3f_2463_);
lean_dec(v___y_2462_);
lean_dec_ref(v___y_2461_);
lean_dec_ref(v___y_2460_);
lean_dec(v___y_2459_);
lean_dec_ref(v___y_2458_);
lean_dec(v___y_2457_);
lean_dec_ref(v___y_2456_);
lean_dec(v___y_2455_);
lean_dec(v___y_2454_);
lean_dec(v___y_2453_);
lean_dec(v___y_2452_);
lean_dec(v___y_2451_);
lean_dec(v___y_2450_);
lean_dec(v___y_2449_);
lean_dec(v___y_2448_);
lean_dec(v___y_2447_);
lean_dec_ref(v___y_2446_);
lean_dec_ref(v___y_2445_);
lean_dec(v___y_2444_);
lean_dec(v___y_2443_);
lean_dec_ref(v___y_2442_);
lean_dec(v___y_2440_);
lean_dec_ref(v___y_2439_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2494_ = 1;
struct lean_results_1 _res = {v___y_2474_, v_tag_2494_};
return _res;
}
}
v___jp_2495_:
{
lean_object* v___y_2530_; uint8_t v___y_2531_; 
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg(v_val_2407_, v_type_2324_, v___y_2524_, v___y_2525_, v___y_2526_, v___y_2527_, v___y_2528_, v___y_2529_);
v___y_2530_ = _res.v0;
v___y_2531_ = _res.v1;
}
if (v___y_2531_ == 0)
{
lean_object* v___y_2532_; uint8_t v___y_2533_; 
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatFn_x3f___redArg(v_val_2407_, v_type_2324_, v___y_2524_, v___y_2525_, v___y_2526_, v___y_2527_, v___y_2528_, v___y_2529_);
v___y_2532_ = _res.v0;
v___y_2533_ = _res.v1;
}
if (v___y_2533_ == 0)
{
if (!lean_is_scalar(v___y_2498_))
{
lean_object* v___x_2534_; lean_object* v___y_2535_; uint8_t v___y_2536_; 
lean_dec(v___y_2511_);
v___x_2534_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__8));
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst___redArg(v___x_2534_, v_val_2407_, v_type_2324_, v___y_2524_, v___y_2525_, v___y_2526_, v___y_2527_, v___y_2528_, v___y_2529_);
v___y_2535_ = _res.v0;
v___y_2536_ = _res.v1;
}
if (v___y_2536_ == 0)
{
lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___y_2540_; uint8_t v___y_2541_; 
v___x_2537_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__10));
v___x_2538_ = l_Lean_mkConst(v___x_2537_, v___y_2497_);
lean_inc_ref_n(v_type_2324_, 3);
v___x_2539_ = l_Lean_mkApp4(v___x_2538_, v_type_2324_, v_type_2324_, v_type_2324_, v___y_2535_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_2539_, v___y_2524_, v___y_2525_, v___y_2526_, v___y_2527_, v___y_2528_, v___y_2529_);
v___y_2540_ = _res.v0;
v___y_2541_ = _res.v1;
}
if (v___y_2541_ == 0)
{
lean_object* v___x_2543_; 
if (v_isShared_2410_ == 0)
{
lean_ctor_set(v___x_2409_, 0, v___y_2540_);
v___x_2543_ = v___x_2409_;
goto v_reusejp_2542_;
}
else
{
lean_object* v_reuseFailAlloc_2544_; 
v_reuseFailAlloc_2544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2544_, 0, v___y_2540_);
v___x_2543_ = v_reuseFailAlloc_2544_;
goto v_reusejp_2542_;
}
v_reusejp_2542_:
{
v___y_2439_ = v___y_2496_;
v___y_2440_ = v___y_2498_;
v___y_2441_ = v___y_2499_;
v___y_2442_ = v___y_2500_;
v___y_2443_ = v___y_2530_;
v___y_2444_ = v___y_2501_;
v___y_2445_ = v___y_2502_;
v___y_2446_ = v___y_2503_;
v___y_2447_ = v___y_2504_;
v___y_2448_ = v___y_2505_;
v___y_2449_ = v_ltFn_x3f_2519_;
v___y_2450_ = v___y_2506_;
v___y_2451_ = v___y_2507_;
v___y_2452_ = v___y_2532_;
v___y_2453_ = v___y_2508_;
v___y_2454_ = v___y_2509_;
v___y_2455_ = v___y_2510_;
v___y_2456_ = v___y_2512_;
v___y_2457_ = v___y_2513_;
v___y_2458_ = v___y_2514_;
v___y_2459_ = v___y_2515_;
v___y_2460_ = v___y_2518_;
v___y_2461_ = v___y_2517_;
v___y_2462_ = v___y_2516_;
v_homomulFn_x3f_2463_ = v___x_2543_;
v___y_2464_ = v___y_2520_;
v___y_2465_ = v___y_2521_;
v___y_2466_ = v___y_2522_;
v___y_2467_ = v___y_2523_;
v___y_2468_ = v___y_2524_;
v___y_2469_ = v___y_2525_;
v___y_2470_ = v___y_2526_;
v___y_2471_ = v___y_2527_;
v___y_2472_ = v___y_2528_;
v___y_2473_ = v___y_2529_;
goto v___jp_2438_;
}
}
else
{
uint8_t v_tag_2545_; 
lean_dec_ref_known(v___y_2498_, 1);
lean_dec(v___y_2532_);
lean_dec(v___y_2530_);
lean_dec(v_ltFn_x3f_2519_);
lean_dec_ref(v___y_2518_);
lean_dec_ref(v___y_2517_);
lean_dec(v___y_2516_);
lean_dec(v___y_2515_);
lean_dec_ref(v___y_2514_);
lean_dec(v___y_2513_);
lean_dec_ref(v___y_2512_);
lean_dec(v___y_2510_);
lean_dec(v___y_2509_);
lean_dec(v___y_2508_);
lean_dec(v___y_2507_);
lean_dec(v___y_2506_);
lean_dec(v___y_2505_);
lean_dec(v___y_2504_);
lean_dec_ref(v___y_2503_);
lean_dec_ref(v___y_2502_);
lean_dec(v___y_2501_);
lean_dec_ref(v___y_2500_);
lean_dec_ref(v___y_2496_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2545_ = 1;
struct lean_results_1 _res = {v___y_2540_, v_tag_2545_};
return _res;
}
}
else
{
uint8_t v_tag_2546_; 
lean_dec_ref_known(v___y_2498_, 1);
lean_dec(v___y_2532_);
lean_dec(v___y_2530_);
lean_dec(v_ltFn_x3f_2519_);
lean_dec_ref(v___y_2518_);
lean_dec_ref(v___y_2517_);
lean_dec(v___y_2516_);
lean_dec(v___y_2515_);
lean_dec_ref(v___y_2514_);
lean_dec(v___y_2513_);
lean_dec_ref(v___y_2512_);
lean_dec(v___y_2510_);
lean_dec(v___y_2509_);
lean_dec(v___y_2508_);
lean_dec(v___y_2507_);
lean_dec(v___y_2506_);
lean_dec(v___y_2505_);
lean_dec(v___y_2504_);
lean_dec_ref(v___y_2503_);
lean_dec_ref(v___y_2502_);
lean_dec(v___y_2501_);
lean_dec_ref(v___y_2500_);
lean_dec(v___y_2497_);
lean_dec_ref(v___y_2496_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2546_ = 1;
struct lean_results_1 _res = {v___y_2535_, v_tag_2546_};
return _res;
}
}
else
{
lean_dec(v___y_2497_);
lean_del_object(v___x_2409_);
v___y_2439_ = v___y_2496_;
v___y_2440_ = v___y_2498_;
v___y_2441_ = v___y_2499_;
v___y_2442_ = v___y_2500_;
v___y_2443_ = v___y_2530_;
v___y_2444_ = v___y_2501_;
v___y_2445_ = v___y_2502_;
v___y_2446_ = v___y_2503_;
v___y_2447_ = v___y_2504_;
v___y_2448_ = v___y_2505_;
v___y_2449_ = v_ltFn_x3f_2519_;
v___y_2450_ = v___y_2506_;
v___y_2451_ = v___y_2507_;
v___y_2452_ = v___y_2532_;
v___y_2453_ = v___y_2508_;
v___y_2454_ = v___y_2509_;
v___y_2455_ = v___y_2510_;
v___y_2456_ = v___y_2512_;
v___y_2457_ = v___y_2513_;
v___y_2458_ = v___y_2514_;
v___y_2459_ = v___y_2515_;
v___y_2460_ = v___y_2518_;
v___y_2461_ = v___y_2517_;
v___y_2462_ = v___y_2516_;
v_homomulFn_x3f_2463_ = v___y_2511_;
v___y_2464_ = v___y_2520_;
v___y_2465_ = v___y_2521_;
v___y_2466_ = v___y_2522_;
v___y_2467_ = v___y_2523_;
v___y_2468_ = v___y_2524_;
v___y_2469_ = v___y_2525_;
v___y_2470_ = v___y_2526_;
v___y_2471_ = v___y_2527_;
v___y_2472_ = v___y_2528_;
v___y_2473_ = v___y_2529_;
goto v___jp_2438_;
}
}
else
{
uint8_t v_tag_2547_; 
lean_dec(v___y_2530_);
lean_dec(v_ltFn_x3f_2519_);
lean_dec_ref(v___y_2518_);
lean_dec_ref(v___y_2517_);
lean_dec(v___y_2516_);
lean_dec(v___y_2515_);
lean_dec_ref(v___y_2514_);
lean_dec(v___y_2513_);
lean_dec_ref(v___y_2512_);
lean_dec(v___y_2511_);
lean_dec(v___y_2510_);
lean_dec(v___y_2509_);
lean_dec(v___y_2508_);
lean_dec(v___y_2507_);
lean_dec(v___y_2506_);
lean_dec(v___y_2505_);
lean_dec(v___y_2504_);
lean_dec_ref(v___y_2503_);
lean_dec_ref(v___y_2502_);
lean_dec(v___y_2501_);
lean_dec_ref(v___y_2500_);
lean_dec(v___y_2498_);
lean_dec(v___y_2497_);
lean_dec_ref(v___y_2496_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2547_ = 1;
struct lean_results_1 _res = {v___y_2532_, v_tag_2547_};
return _res;
}
}
else
{
uint8_t v_tag_2548_; 
lean_dec(v_ltFn_x3f_2519_);
lean_dec_ref(v___y_2518_);
lean_dec_ref(v___y_2517_);
lean_dec(v___y_2516_);
lean_dec(v___y_2515_);
lean_dec_ref(v___y_2514_);
lean_dec(v___y_2513_);
lean_dec_ref(v___y_2512_);
lean_dec(v___y_2511_);
lean_dec(v___y_2510_);
lean_dec(v___y_2509_);
lean_dec(v___y_2508_);
lean_dec(v___y_2507_);
lean_dec(v___y_2506_);
lean_dec(v___y_2505_);
lean_dec(v___y_2504_);
lean_dec_ref(v___y_2503_);
lean_dec_ref(v___y_2502_);
lean_dec(v___y_2501_);
lean_dec_ref(v___y_2500_);
lean_dec(v___y_2498_);
lean_dec(v___y_2497_);
lean_dec_ref(v___y_2496_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2548_ = 1;
struct lean_results_1 _res = {v___y_2530_, v_tag_2548_};
return _res;
}
}
v___jp_2549_:
{
if (lean_obj_tag(v___y_2417_) == 1)
{
lean_object* v_val_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; lean_object* v___y_2588_; uint8_t v___y_2589_; 
v_val_2584_ = lean_ctor_get(v___y_2417_, 0);
v___x_2585_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__12));
v___x_2586_ = l_Lean_mkConst(v___x_2585_, v___y_2569_);
lean_inc(v_val_2584_);
lean_inc_ref(v_type_2324_);
v___x_2587_ = l_Lean_mkAppB(v___x_2586_, v_type_2324_, v_val_2584_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_2587_, v___y_2578_, v___y_2579_, v___y_2580_, v___y_2581_, v___y_2582_, v___y_2583_);
v___y_2588_ = _res.v0;
v___y_2589_ = _res.v1;
}
if (v___y_2589_ == 0)
{
lean_object* v___x_2590_; 
v___x_2590_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2590_, 0, v___y_2588_);
v___y_2496_ = v___y_2550_;
v___y_2497_ = v___y_2551_;
v___y_2498_ = v___y_2552_;
v___y_2499_ = v___y_2553_;
v___y_2500_ = v___y_2554_;
v___y_2501_ = v___y_2555_;
v___y_2502_ = v___y_2556_;
v___y_2503_ = v___y_2557_;
v___y_2504_ = v___y_2558_;
v___y_2505_ = v___y_2559_;
v___y_2506_ = v___y_2560_;
v___y_2507_ = v___y_2561_;
v___y_2508_ = v___y_2562_;
v___y_2509_ = v___y_2563_;
v___y_2510_ = v___y_2564_;
v___y_2511_ = v___y_2566_;
v___y_2512_ = v___y_2565_;
v___y_2513_ = v___y_2567_;
v___y_2514_ = v___y_2568_;
v___y_2515_ = v_leFn_x3f_2573_;
v___y_2516_ = v___y_2572_;
v___y_2517_ = v___y_2571_;
v___y_2518_ = v___y_2570_;
v_ltFn_x3f_2519_ = v___x_2590_;
v___y_2520_ = v___y_2574_;
v___y_2521_ = v___y_2575_;
v___y_2522_ = v___y_2576_;
v___y_2523_ = v___y_2577_;
v___y_2524_ = v___y_2578_;
v___y_2525_ = v___y_2579_;
v___y_2526_ = v___y_2580_;
v___y_2527_ = v___y_2581_;
v___y_2528_ = v___y_2582_;
v___y_2529_ = v___y_2583_;
goto v___jp_2495_;
}
else
{
uint8_t v_tag_2591_; 
lean_dec_ref_known(v___y_2417_, 1);
lean_dec(v_leFn_x3f_2573_);
lean_dec(v___y_2572_);
lean_dec_ref(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec_ref(v___y_2568_);
lean_dec(v___y_2567_);
lean_dec(v___y_2566_);
lean_dec_ref(v___y_2565_);
lean_dec(v___y_2564_);
lean_dec(v___y_2563_);
lean_dec(v___y_2562_);
lean_dec(v___y_2561_);
lean_dec(v___y_2560_);
lean_dec(v___y_2559_);
lean_dec(v___y_2558_);
lean_dec_ref(v___y_2557_);
lean_dec_ref(v___y_2556_);
lean_dec(v___y_2555_);
lean_dec_ref(v___y_2554_);
lean_dec(v___y_2552_);
lean_dec(v___y_2551_);
lean_dec_ref(v___y_2550_);
lean_dec(v___y_2419_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2591_ = 1;
struct lean_results_1 _res = {v___y_2588_, v_tag_2591_};
return _res;
}
}
else
{
lean_dec(v___y_2569_);
lean_inc(v___y_2566_);
v___y_2496_ = v___y_2550_;
v___y_2497_ = v___y_2551_;
v___y_2498_ = v___y_2552_;
v___y_2499_ = v___y_2553_;
v___y_2500_ = v___y_2554_;
v___y_2501_ = v___y_2555_;
v___y_2502_ = v___y_2556_;
v___y_2503_ = v___y_2557_;
v___y_2504_ = v___y_2558_;
v___y_2505_ = v___y_2559_;
v___y_2506_ = v___y_2560_;
v___y_2507_ = v___y_2561_;
v___y_2508_ = v___y_2562_;
v___y_2509_ = v___y_2563_;
v___y_2510_ = v___y_2564_;
v___y_2511_ = v___y_2566_;
v___y_2512_ = v___y_2565_;
v___y_2513_ = v___y_2567_;
v___y_2514_ = v___y_2568_;
v___y_2515_ = v_leFn_x3f_2573_;
v___y_2516_ = v___y_2572_;
v___y_2517_ = v___y_2571_;
v___y_2518_ = v___y_2570_;
v_ltFn_x3f_2519_ = v___y_2566_;
v___y_2520_ = v___y_2574_;
v___y_2521_ = v___y_2575_;
v___y_2522_ = v___y_2576_;
v___y_2523_ = v___y_2577_;
v___y_2524_ = v___y_2578_;
v___y_2525_ = v___y_2579_;
v___y_2526_ = v___y_2580_;
v___y_2527_ = v___y_2581_;
v___y_2528_ = v___y_2582_;
v___y_2529_ = v___y_2583_;
goto v___jp_2495_;
}
}
v___jp_2592_:
{
lean_object* v___y_2625_; uint8_t v___y_2626_; 
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg(v_val_2407_, v_type_2324_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2625_ = _res.v0;
v___y_2626_ = _res.v1;
}
if (v___y_2626_ == 0)
{
lean_object* v___x_2627_; lean_object* v___y_2628_; uint8_t v___y_2629_; 
v___x_2627_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__14));
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst___redArg(v___x_2627_, v_val_2407_, v_type_2324_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2628_ = _res.v0;
v___y_2629_ = _res.v1;
}
if (v___y_2629_ == 0)
{
lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___y_2633_; uint8_t v___y_2634_; 
v___x_2630_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__16));
lean_inc(v___y_2613_);
v___x_2631_ = l_Lean_mkConst(v___x_2630_, v___y_2613_);
lean_inc(v___y_2628_);
lean_inc_ref(v_type_2324_);
v___x_2632_ = l_Lean_mkAppB(v___x_2631_, v_type_2324_, v___y_2628_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeConst(v___x_2632_, v___y_2615_, v___y_2616_, v___y_2617_, v___y_2618_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2633_ = _res.v0;
v___y_2634_ = _res.v1;
}
if (v___y_2634_ == 0)
{
lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___y_2640_; uint8_t v___y_2641_; 
v___x_2635_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__18));
lean_inc(v___y_2613_);
v___x_2636_ = l_Lean_mkConst(v___x_2635_, v___y_2613_);
v___x_2637_ = lean_unsigned_to_nat(0u);
v___x_2638_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__19, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__19_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__19);
lean_inc_ref(v_type_2324_);
v___x_2639_ = l_Lean_mkAppB(v___x_2636_, v_type_2324_, v___x_2638_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_2639_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2640_ = _res.v0;
v___y_2641_ = _res.v1;
}
if (v___y_2641_ == 0)
{
if (lean_obj_tag(v___y_2640_) == 1)
{
lean_object* v_val_2642_; lean_object* v___x_2644_; uint8_t v_isShared_2645_; uint8_t v_isSharedCheck_2742_; 
v_val_2642_ = lean_ctor_get(v___y_2640_, 0);
v_isSharedCheck_2742_ = !lean_is_exclusive(v___y_2640_);
if (v_isSharedCheck_2742_ == 0)
{
v___x_2644_ = v___y_2640_;
v_isShared_2645_ = v_isSharedCheck_2742_;
goto v_resetjp_2643_;
}
else
{
lean_inc(v_val_2642_);
lean_dec(v___y_2640_);
v___x_2644_ = lean_box(0);
v_isShared_2645_ = v_isSharedCheck_2742_;
goto v_resetjp_2643_;
}
v_resetjp_2643_:
{
lean_object* v___x_2646_; lean_object* v___x_2647_; lean_object* v___x_2648_; lean_object* v___y_2649_; uint8_t v___y_2650_; 
v___x_2646_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__21));
lean_inc(v___y_2613_);
v___x_2647_ = l_Lean_mkConst(v___x_2646_, v___y_2613_);
lean_inc_ref(v_type_2324_);
v___x_2648_ = l_Lean_mkApp3(v___x_2647_, v_type_2324_, v___x_2638_, v_val_2642_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_2648_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2649_ = _res.v0;
v___y_2650_ = _res.v1;
}
if (v___y_2650_ == 0)
{
lean_object* v___y_2651_; uint8_t v___y_2652_; 
lean_inc(v___y_2649_);
lean_inc(v___y_2633_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq(v___y_2633_, v___y_2649_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2651_ = _res.v0;
v___y_2652_ = _res.v1;
}
if (v___y_2652_ == 0)
{
lean_object* v___x_2653_; lean_object* v___y_2654_; uint8_t v___y_2655_; 
lean_dec(v___y_2651_);
v___x_2653_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__23));
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst___redArg(v___x_2653_, v_val_2407_, v_type_2324_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2654_ = _res.v0;
v___y_2655_ = _res.v1;
}
if (v___y_2655_ == 0)
{
lean_object* v___x_2656_; lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___y_2659_; uint8_t v___y_2660_; 
v___x_2656_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__25));
lean_inc(v___y_2593_);
v___x_2657_ = l_Lean_mkConst(v___x_2656_, v___y_2593_);
lean_inc(v___y_2654_);
lean_inc_ref_n(v_type_2324_, 3);
v___x_2658_ = l_Lean_mkApp4(v___x_2657_, v_type_2324_, v_type_2324_, v_type_2324_, v___y_2654_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_2658_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2659_ = _res.v0;
v___y_2660_ = _res.v1;
}
if (v___y_2660_ == 0)
{
lean_object* v___x_2661_; lean_object* v___y_2662_; uint8_t v___y_2663_; 
v___x_2661_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__27));
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst___redArg(v___x_2661_, v_val_2407_, v_type_2324_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2662_ = _res.v0;
v___y_2663_ = _res.v1;
}
if (v___y_2663_ == 0)
{
lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___y_2667_; uint8_t v___y_2668_; 
v___x_2664_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__29));
lean_inc(v___y_2613_);
v___x_2665_ = l_Lean_mkConst(v___x_2664_, v___y_2613_);
lean_inc(v___y_2662_);
lean_inc_ref(v_type_2324_);
v___x_2666_ = l_Lean_mkAppB(v___x_2665_, v_type_2324_, v___y_2662_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_2666_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2667_ = _res.v0;
v___y_2668_ = _res.v1;
}
if (v___y_2668_ == 0)
{
lean_object* v___y_2669_; uint8_t v___y_2670_; 
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg(v_val_2407_, v_type_2324_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2669_ = _res.v0;
v___y_2670_ = _res.v1;
}
if (v___y_2670_ == 0)
{
lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; lean_object* v___y_2677_; uint8_t v___y_2678_; 
v___x_2671_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___closed__1));
v___x_2672_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2);
v___x_2673_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2673_, 0, v___x_2672_);
lean_ctor_set(v___x_2673_, 1, v___y_2610_);
v___x_2674_ = l_Lean_mkConst(v___x_2671_, v___x_2673_);
v___x_2675_ = l_Lean_Int_mkType;
lean_inc(v___y_2669_);
lean_inc_ref_n(v_type_2324_, 2);
lean_inc_ref(v___x_2674_);
v___x_2676_ = l_Lean_mkApp4(v___x_2674_, v___x_2675_, v_type_2324_, v_type_2324_, v___y_2669_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_2676_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2677_ = _res.v0;
v___y_2678_ = _res.v1;
}
if (v___y_2678_ == 0)
{
lean_object* v___y_2679_; uint8_t v___y_2680_; 
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatInst___redArg(v_val_2407_, v_type_2324_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2679_ = _res.v0;
v___y_2680_ = _res.v1;
}
if (v___y_2680_ == 0)
{
lean_object* v___x_2681_; lean_object* v___x_2682_; lean_object* v___y_2683_; uint8_t v___y_2684_; 
v___x_2681_ = l_Lean_Nat_mkType;
lean_inc(v___y_2679_);
lean_inc_ref_n(v_type_2324_, 2);
v___x_2682_ = l_Lean_mkApp4(v___x_2674_, v___x_2681_, v_type_2324_, v_type_2324_, v___y_2679_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_2682_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2683_ = _res.v0;
v___y_2684_ = _res.v1;
}
if (v___y_2684_ == 0)
{
lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___y_2688_; uint8_t v___y_2689_; 
v___x_2685_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__30));
v___x_2686_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__31));
lean_inc_ref(v___y_2597_);
lean_inc_ref(v___y_2603_);
v___x_2687_ = l_Lean_Name_mkStr4(v___y_2603_, v___y_2597_, v___x_2685_, v___x_2686_);
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
lean_inc_ref(v___y_2599_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToFieldDefEq___redArg(v___y_2628_, v___y_2599_, v___x_2687_, v_val_2407_, v_type_2324_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2688_ = _res.v0;
v___y_2689_ = _res.v1;
}
if (v___y_2689_ == 0)
{
lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; lean_object* v___y_2694_; uint8_t v___y_2695_; 
lean_dec(v___y_2688_);
v___x_2690_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__32));
lean_inc_ref(v___y_2597_);
lean_inc_ref(v___y_2603_);
v___x_2691_ = l_Lean_Name_mkStr4(v___y_2603_, v___y_2597_, v___x_2685_, v___x_2690_);
v___x_2692_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__34));
v___x_2693_ = lean_box(0);
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToHomoFieldDefEq___redArg(v___y_2598_, v___y_2599_, v___x_2691_, v___x_2692_, v_val_2407_, v_type_2324_, v___x_2693_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2694_ = _res.v0;
v___y_2695_ = _res.v1;
}
if (v___y_2695_ == 0)
{
lean_object* v___x_2696_; lean_object* v___x_2697_; lean_object* v___x_2698_; lean_object* v___y_2699_; uint8_t v___y_2700_; 
lean_dec(v___y_2694_);
v___x_2696_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__35));
lean_inc_ref(v___y_2611_);
lean_inc_ref(v___y_2597_);
lean_inc_ref(v___y_2603_);
v___x_2697_ = l_Lean_Name_mkStr4(v___y_2603_, v___y_2597_, v___y_2611_, v___x_2696_);
v___x_2698_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__37));
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
lean_inc_ref(v___y_2602_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToHomoFieldDefEq___redArg(v___y_2654_, v___y_2602_, v___x_2697_, v___x_2698_, v_val_2407_, v_type_2324_, v___x_2693_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2699_ = _res.v0;
v___y_2700_ = _res.v1;
}
if (v___y_2700_ == 0)
{
lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___y_2703_; uint8_t v___y_2704_; 
lean_dec(v___y_2699_);
v___x_2701_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__38));
lean_inc_ref(v___y_2611_);
lean_inc_ref(v___y_2597_);
lean_inc_ref(v___y_2603_);
v___x_2702_ = l_Lean_Name_mkStr4(v___y_2603_, v___y_2597_, v___y_2611_, v___x_2701_);
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToFieldDefEq___redArg(v___y_2662_, v___y_2602_, v___x_2702_, v_val_2407_, v_type_2324_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2703_ = _res.v0;
v___y_2704_ = _res.v1;
}
if (v___y_2704_ == 0)
{
lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___y_2709_; uint8_t v___y_2710_; 
lean_dec(v___y_2703_);
v___x_2705_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__39));
lean_inc_ref(v___y_2608_);
lean_inc_ref(v___y_2597_);
lean_inc_ref(v___y_2603_);
v___x_2706_ = l_Lean_Name_mkStr4(v___y_2603_, v___y_2597_, v___y_2608_, v___x_2705_);
v___x_2707_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__41));
v___x_2708_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__42, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__42_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__42);
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
lean_inc_ref(v___y_2596_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToHomoFieldDefEq___redArg(v___y_2669_, v___y_2596_, v___x_2706_, v___x_2707_, v_val_2407_, v_type_2324_, v___x_2708_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2709_ = _res.v0;
v___y_2710_ = _res.v1;
}
if (v___y_2710_ == 0)
{
lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; lean_object* v___y_2714_; uint8_t v___y_2715_; 
lean_dec(v___y_2709_);
v___x_2711_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__43));
lean_inc_ref(v___y_2608_);
lean_inc_ref(v___y_2597_);
lean_inc_ref(v___y_2603_);
v___x_2712_ = l_Lean_Name_mkStr4(v___y_2603_, v___y_2597_, v___y_2608_, v___x_2711_);
v___x_2713_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__44, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__44_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__44);
lean_inc_ref(v_type_2324_);
lean_inc(v_val_2407_);
lean_inc_ref(v___y_2596_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureToHomoFieldDefEq___redArg(v___y_2679_, v___y_2596_, v___x_2712_, v___x_2707_, v_val_2407_, v_type_2324_, v___x_2713_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2714_ = _res.v0;
v___y_2715_ = _res.v1;
}
if (v___y_2715_ == 0)
{
lean_dec(v___y_2714_);
if (lean_obj_tag(v___y_2414_) == 1)
{
lean_object* v_val_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___y_2720_; uint8_t v___y_2721_; 
v_val_2716_ = lean_ctor_get(v___y_2414_, 0);
v___x_2717_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__46));
lean_inc(v___y_2613_);
v___x_2718_ = l_Lean_mkConst(v___x_2717_, v___y_2613_);
lean_inc(v_val_2716_);
lean_inc_ref(v_type_2324_);
v___x_2719_ = l_Lean_mkAppB(v___x_2718_, v_type_2324_, v_val_2716_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_2719_, v___y_2619_, v___y_2620_, v___y_2621_, v___y_2622_, v___y_2623_, v___y_2624_);
v___y_2720_ = _res.v0;
v___y_2721_ = _res.v1;
}
if (v___y_2721_ == 0)
{
lean_object* v___x_2723_; 
if (v_isShared_2645_ == 0)
{
lean_ctor_set(v___x_2644_, 0, v___y_2720_);
v___x_2723_ = v___x_2644_;
goto v_reusejp_2722_;
}
else
{
lean_object* v_reuseFailAlloc_2724_; 
v_reuseFailAlloc_2724_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2724_, 0, v___y_2720_);
v___x_2723_ = v_reuseFailAlloc_2724_;
goto v_reusejp_2722_;
}
v_reusejp_2722_:
{
v___y_2550_ = v___y_2633_;
v___y_2551_ = v___y_2593_;
v___y_2552_ = v___y_2594_;
v___y_2553_ = v___y_2595_;
v___y_2554_ = v___y_2596_;
v___y_2555_ = v_charInst_x3f_2614_;
v___y_2556_ = v___y_2683_;
v___y_2557_ = v___y_2649_;
v___y_2558_ = v___y_2600_;
v___y_2559_ = v___y_2601_;
v___y_2560_ = v___y_2625_;
v___y_2561_ = v___y_2604_;
v___y_2562_ = v___y_2605_;
v___y_2563_ = v___y_2606_;
v___y_2564_ = v___x_2637_;
v___y_2565_ = v___y_2607_;
v___y_2566_ = v___x_2693_;
v___y_2567_ = v___y_2609_;
v___y_2568_ = v___y_2677_;
v___y_2569_ = v___y_2613_;
v___y_2570_ = v___y_2667_;
v___y_2571_ = v___y_2659_;
v___y_2572_ = v___y_2612_;
v_leFn_x3f_2573_ = v___x_2723_;
v___y_2574_ = v___y_2615_;
v___y_2575_ = v___y_2616_;
v___y_2576_ = v___y_2617_;
v___y_2577_ = v___y_2618_;
v___y_2578_ = v___y_2619_;
v___y_2579_ = v___y_2620_;
v___y_2580_ = v___y_2621_;
v___y_2581_ = v___y_2622_;
v___y_2582_ = v___y_2623_;
v___y_2583_ = v___y_2624_;
goto v___jp_2549_;
}
}
else
{
uint8_t v_tag_2725_; 
lean_dec_ref_known(v___y_2414_, 1);
lean_dec(v___y_2683_);
lean_dec(v___y_2677_);
lean_dec(v___y_2667_);
lean_dec(v___y_2659_);
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2725_ = 1;
struct lean_results_1 _res = {v___y_2720_, v_tag_2725_};
return _res;
}
}
else
{
lean_del_object(v___x_2644_);
v___y_2550_ = v___y_2633_;
v___y_2551_ = v___y_2593_;
v___y_2552_ = v___y_2594_;
v___y_2553_ = v___y_2595_;
v___y_2554_ = v___y_2596_;
v___y_2555_ = v_charInst_x3f_2614_;
v___y_2556_ = v___y_2683_;
v___y_2557_ = v___y_2649_;
v___y_2558_ = v___y_2600_;
v___y_2559_ = v___y_2601_;
v___y_2560_ = v___y_2625_;
v___y_2561_ = v___y_2604_;
v___y_2562_ = v___y_2605_;
v___y_2563_ = v___y_2606_;
v___y_2564_ = v___x_2637_;
v___y_2565_ = v___y_2607_;
v___y_2566_ = v___x_2693_;
v___y_2567_ = v___y_2609_;
v___y_2568_ = v___y_2677_;
v___y_2569_ = v___y_2613_;
v___y_2570_ = v___y_2667_;
v___y_2571_ = v___y_2659_;
v___y_2572_ = v___y_2612_;
v_leFn_x3f_2573_ = v___x_2693_;
v___y_2574_ = v___y_2615_;
v___y_2575_ = v___y_2616_;
v___y_2576_ = v___y_2617_;
v___y_2577_ = v___y_2618_;
v___y_2578_ = v___y_2619_;
v___y_2579_ = v___y_2620_;
v___y_2580_ = v___y_2621_;
v___y_2581_ = v___y_2622_;
v___y_2582_ = v___y_2623_;
v___y_2583_ = v___y_2624_;
goto v___jp_2549_;
}
}
else
{
uint8_t v_tag_2726_; 
lean_dec(v___y_2683_);
lean_dec(v___y_2677_);
lean_dec(v___y_2667_);
lean_dec(v___y_2659_);
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2726_ = 1;
struct lean_results_1 _res = {v___y_2714_, v_tag_2726_};
return _res;
}
}
else
{
uint8_t v_tag_2727_; 
lean_dec(v___y_2683_);
lean_dec(v___y_2679_);
lean_dec(v___y_2677_);
lean_dec(v___y_2667_);
lean_dec(v___y_2659_);
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2727_ = 1;
struct lean_results_1 _res = {v___y_2709_, v_tag_2727_};
return _res;
}
}
else
{
uint8_t v_tag_2728_; 
lean_dec(v___y_2683_);
lean_dec(v___y_2679_);
lean_dec(v___y_2677_);
lean_dec(v___y_2669_);
lean_dec(v___y_2667_);
lean_dec(v___y_2659_);
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2728_ = 1;
struct lean_results_1 _res = {v___y_2703_, v_tag_2728_};
return _res;
}
}
else
{
uint8_t v_tag_2729_; 
lean_dec(v___y_2683_);
lean_dec(v___y_2679_);
lean_dec(v___y_2677_);
lean_dec(v___y_2669_);
lean_dec(v___y_2667_);
lean_dec(v___y_2662_);
lean_dec(v___y_2659_);
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2729_ = 1;
struct lean_results_1 _res = {v___y_2699_, v_tag_2729_};
return _res;
}
}
else
{
uint8_t v_tag_2730_; 
lean_dec(v___y_2683_);
lean_dec(v___y_2679_);
lean_dec(v___y_2677_);
lean_dec(v___y_2669_);
lean_dec(v___y_2667_);
lean_dec(v___y_2662_);
lean_dec(v___y_2659_);
lean_dec(v___y_2654_);
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2730_ = 1;
struct lean_results_1 _res = {v___y_2694_, v_tag_2730_};
return _res;
}
}
else
{
uint8_t v_tag_2731_; 
lean_dec(v___y_2683_);
lean_dec(v___y_2679_);
lean_dec(v___y_2677_);
lean_dec(v___y_2669_);
lean_dec(v___y_2667_);
lean_dec(v___y_2662_);
lean_dec(v___y_2659_);
lean_dec(v___y_2654_);
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2731_ = 1;
struct lean_results_1 _res = {v___y_2688_, v_tag_2731_};
return _res;
}
}
else
{
uint8_t v_tag_2732_; 
lean_dec(v___y_2679_);
lean_dec(v___y_2677_);
lean_dec(v___y_2669_);
lean_dec(v___y_2667_);
lean_dec(v___y_2662_);
lean_dec(v___y_2659_);
lean_dec(v___y_2654_);
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2628_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2732_ = 1;
struct lean_results_1 _res = {v___y_2683_, v_tag_2732_};
return _res;
}
}
else
{
uint8_t v_tag_2733_; 
lean_dec(v___y_2677_);
lean_dec_ref(v___x_2674_);
lean_dec(v___y_2669_);
lean_dec(v___y_2667_);
lean_dec(v___y_2662_);
lean_dec(v___y_2659_);
lean_dec(v___y_2654_);
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2628_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2733_ = 1;
struct lean_results_1 _res = {v___y_2679_, v_tag_2733_};
return _res;
}
}
else
{
uint8_t v_tag_2734_; 
lean_dec_ref(v___x_2674_);
lean_dec(v___y_2669_);
lean_dec(v___y_2667_);
lean_dec(v___y_2662_);
lean_dec(v___y_2659_);
lean_dec(v___y_2654_);
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2628_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2734_ = 1;
struct lean_results_1 _res = {v___y_2677_, v_tag_2734_};
return _res;
}
}
else
{
uint8_t v_tag_2735_; 
lean_dec(v___y_2667_);
lean_dec(v___y_2662_);
lean_dec(v___y_2659_);
lean_dec(v___y_2654_);
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2628_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2610_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2735_ = 1;
struct lean_results_1 _res = {v___y_2669_, v_tag_2735_};
return _res;
}
}
else
{
uint8_t v_tag_2736_; 
lean_dec(v___y_2662_);
lean_dec(v___y_2659_);
lean_dec(v___y_2654_);
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2628_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2610_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2736_ = 1;
struct lean_results_1 _res = {v___y_2667_, v_tag_2736_};
return _res;
}
}
else
{
uint8_t v_tag_2737_; 
lean_dec(v___y_2659_);
lean_dec(v___y_2654_);
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2628_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2610_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2737_ = 1;
struct lean_results_1 _res = {v___y_2662_, v_tag_2737_};
return _res;
}
}
else
{
uint8_t v_tag_2738_; 
lean_dec(v___y_2654_);
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2628_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2610_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2738_ = 1;
struct lean_results_1 _res = {v___y_2659_, v_tag_2738_};
return _res;
}
}
else
{
uint8_t v_tag_2739_; 
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2628_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2610_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2739_ = 1;
struct lean_results_1 _res = {v___y_2654_, v_tag_2739_};
return _res;
}
}
else
{
uint8_t v_tag_2740_; 
lean_dec(v___y_2649_);
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2628_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2610_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2740_ = 1;
struct lean_results_1 _res = {v___y_2651_, v_tag_2740_};
return _res;
}
}
else
{
uint8_t v_tag_2741_; 
lean_del_object(v___x_2644_);
lean_dec(v___y_2633_);
lean_dec(v___y_2628_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2610_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2741_ = 1;
struct lean_results_1 _res = {v___y_2649_, v_tag_2741_};
return _res;
}
}
}
else
{
lean_object* v___x_2743_; uint8_t v_tag_2744_; 
lean_dec(v___y_2640_);
lean_dec(v___y_2633_);
lean_dec(v___y_2628_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2610_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v___x_2743_ = lean_box(0);
v_tag_2744_ = 0;
struct lean_results_1 _res = {v___x_2743_, v_tag_2744_};
return _res;
}
}
else
{
uint8_t v_tag_2745_; 
lean_dec(v___y_2633_);
lean_dec(v___y_2628_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2610_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2745_ = 1;
struct lean_results_1 _res = {v___y_2640_, v_tag_2745_};
return _res;
}
}
else
{
uint8_t v_tag_2746_; 
lean_dec(v___y_2628_);
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2610_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2746_ = 1;
struct lean_results_1 _res = {v___y_2633_, v_tag_2746_};
return _res;
}
}
else
{
uint8_t v_tag_2747_; 
lean_dec(v___y_2625_);
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2610_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2747_ = 1;
struct lean_results_1 _res = {v___y_2628_, v_tag_2747_};
return _res;
}
}
else
{
uint8_t v_tag_2748_; 
lean_dec(v_charInst_x3f_2614_);
lean_dec(v___y_2613_);
lean_dec(v___y_2612_);
lean_dec(v___y_2610_);
lean_dec(v___y_2609_);
lean_dec_ref(v___y_2607_);
lean_dec(v___y_2606_);
lean_dec(v___y_2605_);
lean_dec(v___y_2604_);
lean_dec_ref(v___y_2602_);
lean_dec(v___y_2601_);
lean_dec(v___y_2600_);
lean_dec_ref(v___y_2599_);
lean_dec_ref(v___y_2598_);
lean_dec_ref(v___y_2596_);
lean_dec(v___y_2594_);
lean_dec(v___y_2593_);
lean_dec(v___y_2419_);
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v_type_2324_);
v_tag_2748_ = 1;
struct lean_results_1 _res = {v___y_2625_, v_tag_2748_};
return _res;
}
}
}
else
{
uint8_t v_tag_2942_; 
lean_dec(v___y_2417_);
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v_tag_2942_ = 1;
struct lean_results_1 _res = {v___y_2419_, v_tag_2942_};
return _res;
}
}
else
{
uint8_t v_tag_2943_; 
lean_dec(v___y_2414_);
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v_tag_2943_ = 1;
struct lean_results_1 _res = {v___y_2417_, v_tag_2943_};
return _res;
}
}
else
{
uint8_t v_tag_2944_; 
lean_dec(v___y_2411_);
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v_tag_2944_ = 1;
struct lean_results_1 _res = {v___y_2414_, v_tag_2944_};
return _res;
}
}
else
{
lean_del_object(v___x_2409_);
lean_dec(v_val_2407_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
struct lean_results_1 _res = {v___y_2411_, v___y_2412_};
return _res;
}
}
}
else
{
lean_object* v___x_2946_; uint8_t v_tag_2947_; 
lean_dec(v___y_2405_);
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v___x_2946_ = lean_box(0);
v_tag_2947_ = 0;
struct lean_results_1 _res = {v___x_2946_, v_tag_2947_};
return _res;
}
}
else
{
uint8_t v_tag_2948_; 
lean_dec_ref(v___f_2404_);
lean_dec_ref(v_type_2324_);
v_tag_2948_ = 1;
struct lean_results_1 _res = {v___y_2405_, v_tag_2948_};
return _res;
}
v___jp_2336_:
{
lean_object* v___x_2338_; uint8_t v_tag_2339_; 
v___x_2338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2338_, 0, v___y_2337_);
v_tag_2339_ = 0;
struct lean_results_1 _res = {v___x_2338_, v_tag_2339_};
return _res;
}
v___jp_2340_:
{
if (lean_ptr_tag(v___y_2342_) == 0)
{
lean_dec_ref_known(v___y_2342_, 1);
v___y_2337_ = v___y_2341_;
goto v___jp_2336_;
}
else
{
lean_object* v_a_2343_; uint8_t v_tag_2344_; 
lean_dec(v___y_2341_);
v_a_2343_ = lean_ctor_get(v___y_2342_, 0);
lean_inc(v_a_2343_);
lean_dec_ref_known(v___y_2342_, 1);
v_tag_2344_ = 1;
struct lean_results_1 _res = {v_a_2343_, v_tag_2344_};
return _res;
}
}
v___jp_2345_:
{
lean_object* v___y_2359_; uint8_t v___y_2360_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_mkVar(v___y_2351_, v___y_2348_, v___y_2347_, v___y_2353_, v___y_2349_, v___y_2357_, v___y_2350_, v___y_2346_, v___y_2352_, v___y_2355_, v___y_2358_, v___y_2354_, v___y_2356_);
v___y_2359_ = _res.v0;
v___y_2360_ = _res.v1;
}
if (v___y_2360_ == 0)
{
lean_object* v___x_2361_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___redArg(v___y_2359_, v___y_2347_, v___y_2353_);
v___x_2361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2361_, 0, _res.v0);
}
v___y_2341_ = v___y_2347_;
v___y_2342_ = v___x_2361_;
goto v___jp_2340_;
}
else
{
uint8_t v_tag_2362_; 
lean_dec(v___y_2347_);
v_tag_2362_ = 1;
struct lean_results_1 _res = {v___y_2359_, v_tag_2362_};
return _res;
}
}
v___jp_2363_:
{
if (!lean_is_scalar(v___y_2377_))
{
lean_dec_ref_known(v___y_2377_, 1);
lean_dec(v___y_2367_);
v___y_2346_ = v___y_2364_;
v___y_2347_ = v___y_2365_;
v___y_2348_ = v___y_2366_;
v___y_2349_ = v___y_2368_;
v___y_2350_ = v___y_2369_;
v___y_2351_ = v___y_2370_;
v___y_2352_ = v___y_2371_;
v___y_2353_ = v___y_2372_;
v___y_2354_ = v___y_2373_;
v___y_2355_ = v___y_2374_;
v___y_2356_ = v___y_2375_;
v___y_2357_ = v___y_2376_;
v___y_2358_ = v___y_2378_;
goto v___jp_2345_;
}
else
{
uint8_t v___x_2379_; 
v___x_2379_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_isNonTrivialIsCharInst(v___y_2367_);
lean_dec(v___y_2367_);
if (v___x_2379_ == 0)
{
lean_dec_ref(v___y_2370_);
v___y_2337_ = v___y_2365_;
goto v___jp_2336_;
}
else
{
v___y_2346_ = v___y_2364_;
v___y_2347_ = v___y_2365_;
v___y_2348_ = v___y_2366_;
v___y_2349_ = v___y_2368_;
v___y_2350_ = v___y_2369_;
v___y_2351_ = v___y_2370_;
v___y_2352_ = v___y_2371_;
v___y_2353_ = v___y_2372_;
v___y_2354_ = v___y_2373_;
v___y_2355_ = v___y_2374_;
v___y_2356_ = v___y_2375_;
v___y_2357_ = v___y_2376_;
v___y_2358_ = v___y_2378_;
goto v___jp_2345_;
}
}
}
v___jp_2380_:
{
if (v___y_2396_ == 0)
{
v___y_2364_ = v___y_2381_;
v___y_2365_ = v___y_2382_;
v___y_2366_ = v___y_2383_;
v___y_2367_ = v___y_2384_;
v___y_2368_ = v___y_2385_;
v___y_2369_ = v___y_2386_;
v___y_2370_ = v___y_2387_;
v___y_2371_ = v___y_2388_;
v___y_2372_ = v___y_2389_;
v___y_2373_ = v___y_2390_;
v___y_2374_ = v___y_2391_;
v___y_2375_ = v___y_2392_;
v___y_2376_ = v___y_2393_;
v___y_2377_ = v___y_2394_;
v___y_2378_ = v___y_2395_;
goto v___jp_2363_;
}
else
{
lean_object* v___y_2397_; uint8_t v___y_2398_; 
lean_dec(v___y_2394_);
lean_dec(v___y_2384_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_mkVar(v___y_2387_, v___y_2383_, v___y_2382_, v___y_2389_, v___y_2385_, v___y_2393_, v___y_2386_, v___y_2381_, v___y_2388_, v___y_2391_, v___y_2395_, v___y_2390_, v___y_2392_);
v___y_2397_ = _res.v0;
v___y_2398_ = _res.v1;
}
if (v___y_2398_ == 0)
{
lean_object* v___y_2399_; uint8_t v___y_2400_; 
lean_inc(v___y_2397_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroLtOne___redArg(v___y_2397_, v___y_2382_, v___y_2389_);
v___y_2399_ = _res.v0;
v___y_2400_ = _res.v1;
}
if (v___y_2400_ == 0)
{
lean_object* v___x_2401_; 
lean_dec(v___y_2399_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_addZeroNeOne___redArg(v___y_2397_, v___y_2382_, v___y_2389_);
v___x_2401_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2401_, 0, _res.v0);
}
v___y_2341_ = v___y_2382_;
v___y_2342_ = v___x_2401_;
goto v___jp_2340_;
}
else
{
uint8_t v_tag_2402_; 
lean_dec(v___y_2397_);
lean_dec(v___y_2382_);
v_tag_2402_ = 1;
struct lean_results_1 _res = {v___y_2399_, v_tag_2402_};
return _res;
}
}
else
{
uint8_t v_tag_2403_; 
lean_dec(v___y_2382_);
v_tag_2403_ = 1;
struct lean_results_1 _res = {v___y_2397_, v_tag_2403_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___boxed(lean_object* v_type_2949_, lean_object* v_a_2950_, lean_object* v_a_2951_, lean_object* v_a_2952_, lean_object* v_a_2953_, lean_object* v_a_2954_, lean_object* v_a_2955_, lean_object* v_a_2956_, lean_object* v_a_2957_, lean_object* v_a_2958_, lean_object* v_a_2959_, lean_object* v_a_2960_){
_start:
{
lean_object* v_res_2961_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f(v_type_2949_, v_a_2950_, v_a_2951_, v_a_2952_, v_a_2953_, v_a_2954_, v_a_2955_, v_a_2956_, v_a_2957_, v_a_2958_, v_a_2959_);
v_res_2961_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2961_, 0, _res.v0);
}
lean_dec(v_a_2959_);
lean_dec_ref(v_a_2958_);
lean_dec(v_a_2957_);
lean_dec_ref(v_a_2956_);
lean_dec(v_a_2955_);
lean_dec_ref(v_a_2954_);
lean_dec(v_a_2953_);
lean_dec_ref(v_a_2952_);
lean_dec(v_a_2951_);
lean_dec(v_a_2950_);
return v_res_2961_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0(lean_object* v_00_u03b2_2962_, lean_object* v_x_2963_, lean_object* v_x_2964_, lean_object* v_x_2965_){
_start:
{
lean_object* v___x_2966_; 
v___x_2966_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0___redArg(v_x_2963_, v_x_2964_, v_x_2965_);
return v___x_2966_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0(lean_object* v_00_u03b2_2967_, lean_object* v_x_2968_, size_t v_x_2969_, size_t v_x_2970_, lean_object* v_x_2971_, lean_object* v_x_2972_){
_start:
{
lean_object* v___x_2973_; 
v___x_2973_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___redArg(v_x_2968_, v_x_2969_, v_x_2970_, v_x_2971_, v_x_2972_);
return v___x_2973_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2974_, lean_object* v_x_2975_, lean_object* v_x_2976_, lean_object* v_x_2977_, lean_object* v_x_2978_, lean_object* v_x_2979_){
_start:
{
size_t v_x_527078__boxed_2980_; size_t v_x_527079__boxed_2981_; lean_object* v_res_2982_; 
v_x_527078__boxed_2980_ = lean_unbox_usize(v_x_2976_);
lean_dec(v_x_2976_);
v_x_527079__boxed_2981_ = lean_unbox_usize(v_x_2977_);
lean_dec(v_x_2977_);
v_res_2982_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0(v_00_u03b2_2974_, v_x_2975_, v_x_527078__boxed_2980_, v_x_527079__boxed_2981_, v_x_2978_, v_x_2979_);
return v_res_2982_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_2983_, lean_object* v_n_2984_, lean_object* v_k_2985_, lean_object* v_v_2986_){
_start:
{
lean_object* v___x_2987_; 
v___x_2987_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__1___redArg(v_n_2984_, v_k_2985_, v_v_2986_);
return v___x_2987_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_2988_, size_t v_depth_2989_, lean_object* v_keys_2990_, lean_object* v_vals_2991_, lean_object* v_heq_2992_, lean_object* v_i_2993_, lean_object* v_entries_2994_){
_start:
{
lean_object* v___x_2995_; 
v___x_2995_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__2___redArg(v_depth_2989_, v_keys_2990_, v_vals_2991_, v_i_2993_, v_entries_2994_);
return v___x_2995_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_2996_, lean_object* v_depth_2997_, lean_object* v_keys_2998_, lean_object* v_vals_2999_, lean_object* v_heq_3000_, lean_object* v_i_3001_, lean_object* v_entries_3002_){
_start:
{
size_t v_depth_boxed_3003_; lean_object* v_res_3004_; 
v_depth_boxed_3003_ = lean_unbox_usize(v_depth_2997_);
lean_dec(v_depth_2997_);
v_res_3004_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__2(v_00_u03b2_2996_, v_depth_boxed_3003_, v_keys_2998_, v_vals_2999_, v_heq_3000_, v_i_3001_, v_entries_3002_);
lean_dec_ref(v_vals_2999_);
lean_dec_ref(v_keys_2998_);
return v_res_3004_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_3005_, lean_object* v_x_3006_, lean_object* v_x_3007_, lean_object* v_x_3008_, lean_object* v_x_3009_){
_start:
{
lean_object* v___x_3010_; 
v___x_3010_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0_spec__0_spec__1_spec__2___redArg(v_x_3006_, v_x_3007_, v_x_3008_, v_x_3009_);
return v___x_3010_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___lam__1(lean_object* v_val_3011_, lean_object* v_base_3012_, lean_object* v_natModuleInst_3013_, lean_object* v_declName_3014_, lean_object* v_le_3015_, lean_object* v_mid_3016_, lean_object* v_ord_3017_){
_start:
{
lean_object* v___x_3018_; lean_object* v___x_3019_; lean_object* v___x_3020_; lean_object* v___x_3021_; 
v___x_3018_ = lean_box(0);
v___x_3019_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3019_, 0, v_val_3011_);
lean_ctor_set(v___x_3019_, 1, v___x_3018_);
v___x_3020_ = l_Lean_mkConst(v_declName_3014_, v___x_3019_);
v___x_3021_ = l_Lean_mkApp5(v___x_3020_, v_base_3012_, v_natModuleInst_3013_, v_le_3015_, v_mid_3016_, v_ord_3017_);
return v___x_3021_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f(lean_object* v_type_3121_, lean_object* v_base_3122_, lean_object* v_natModuleInst_3123_, lean_object* v_a_3124_, lean_object* v_a_3125_, lean_object* v_a_3126_, lean_object* v_a_3127_, lean_object* v_a_3128_, lean_object* v_a_3129_, lean_object* v_a_3130_, lean_object* v_a_3131_, lean_object* v_a_3132_, lean_object* v_a_3133_){
_start:
{
lean_object* v___y_3135_; uint8_t v___y_3136_; 
lean_inc_ref(v_base_3122_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel_x3f(v_base_3122_, v_a_3130_, v_a_3131_, v_a_3132_, v_a_3133_);
v___y_3135_ = _res.v0;
v___y_3136_ = _res.v1;
}
if (v___y_3136_ == 0)
{
if (lean_obj_tag(v___y_3135_) == 1)
{
lean_object* v_val_3137_; lean_object* v___x_3139_; uint8_t v_isShared_3140_; uint8_t v_isSharedCheck_3665_; 
v_val_3137_ = lean_ctor_get(v___y_3135_, 0);
v_isSharedCheck_3665_ = !lean_is_exclusive(v___y_3135_);
if (v_isSharedCheck_3665_ == 0)
{
v___x_3139_ = v___y_3135_;
v_isShared_3140_ = v_isSharedCheck_3665_;
goto v_resetjp_3138_;
}
else
{
lean_inc(v_val_3137_);
lean_dec(v___y_3135_);
v___x_3139_ = lean_box(0);
v_isShared_3140_ = v_isSharedCheck_3665_;
goto v_resetjp_3138_;
}
v_resetjp_3138_:
{
lean_object* v___y_3142_; lean_object* v___y_3143_; lean_object* v___y_3144_; lean_object* v___y_3145_; lean_object* v___y_3146_; lean_object* v___y_3147_; lean_object* v___y_3148_; lean_object* v___y_3149_; lean_object* v___y_3150_; lean_object* v___y_3151_; lean_object* v___y_3152_; lean_object* v___y_3153_; lean_object* v___y_3154_; lean_object* v___y_3155_; lean_object* v___y_3156_; lean_object* v___y_3157_; lean_object* v___y_3158_; lean_object* v___y_3159_; lean_object* v___y_3160_; lean_object* v_a_3161_; lean_object* v___y_3189_; lean_object* v___y_3190_; lean_object* v___y_3191_; lean_object* v___y_3192_; lean_object* v___y_3193_; lean_object* v___y_3194_; lean_object* v___y_3195_; lean_object* v___y_3196_; lean_object* v___y_3197_; lean_object* v___y_3198_; lean_object* v___y_3199_; lean_object* v___y_3200_; lean_object* v___y_3201_; lean_object* v___y_3202_; lean_object* v___y_3203_; lean_object* v___y_3204_; lean_object* v___y_3205_; lean_object* v___y_3206_; lean_object* v___y_3207_; lean_object* v___y_3208_; lean_object* v___y_3209_; lean_object* v___y_3210_; lean_object* v___y_3211_; lean_object* v___y_3212_; lean_object* v_a_3213_; lean_object* v___y_3223_; lean_object* v___y_3224_; lean_object* v___y_3225_; lean_object* v___y_3226_; lean_object* v___y_3227_; lean_object* v___y_3228_; lean_object* v___y_3229_; lean_object* v___y_3230_; lean_object* v___y_3231_; lean_object* v___y_3232_; lean_object* v___y_3233_; lean_object* v___y_3234_; lean_object* v___y_3235_; lean_object* v___y_3236_; lean_object* v___y_3237_; lean_object* v___y_3238_; lean_object* v___y_3239_; lean_object* v___y_3240_; lean_object* v___y_3241_; lean_object* v___y_3242_; lean_object* v___y_3243_; lean_object* v___y_3244_; lean_object* v___y_3245_; lean_object* v___y_3246_; lean_object* v___y_3247_; lean_object* v___y_3248_; lean_object* v___y_3249_; lean_object* v___y_3250_; lean_object* v___y_3251_; lean_object* v___y_3252_; lean_object* v___y_3253_; lean_object* v___y_3254_; lean_object* v___y_3255_; lean_object* v___y_3256_; lean_object* v___y_3257_; lean_object* v___y_3258_; lean_object* v___y_3259_; lean_object* v___y_3260_; lean_object* v___y_3316_; lean_object* v___y_3317_; lean_object* v___y_3318_; lean_object* v___y_3319_; lean_object* v___y_3320_; lean_object* v___y_3321_; lean_object* v___y_3322_; lean_object* v___y_3323_; lean_object* v___y_3324_; lean_object* v___y_3325_; lean_object* v___y_3326_; lean_object* v___y_3327_; lean_object* v___y_3328_; lean_object* v___y_3329_; lean_object* v___y_3330_; lean_object* v___y_3331_; lean_object* v___y_3332_; lean_object* v___y_3333_; lean_object* v___y_3334_; lean_object* v___y_3335_; lean_object* v___y_3336_; lean_object* v___y_3337_; lean_object* v___y_3338_; lean_object* v___y_3339_; lean_object* v___y_3340_; lean_object* v___y_3341_; lean_object* v___y_3342_; lean_object* v___y_3343_; lean_object* v___y_3344_; lean_object* v___y_3345_; lean_object* v___y_3346_; lean_object* v___y_3347_; lean_object* v___y_3348_; lean_object* v___y_3349_; lean_object* v___y_3350_; lean_object* v___y_3351_; lean_object* v___y_3352_; lean_object* v___y_3353_; lean_object* v___x_3361_; lean_object* v___y_3363_; lean_object* v___y_3364_; lean_object* v___y_3365_; lean_object* v___y_3366_; lean_object* v___y_3367_; lean_object* v___y_3368_; lean_object* v___y_3369_; lean_object* v_noNatDivInstQ_x3f_3370_; lean_object* v___y_3371_; lean_object* v___y_3372_; lean_object* v___y_3373_; lean_object* v___y_3374_; lean_object* v___y_3375_; lean_object* v___y_3376_; lean_object* v___y_3377_; lean_object* v___y_3378_; lean_object* v___y_3379_; lean_object* v___y_3380_; lean_object* v___y_3489_; lean_object* v___y_3490_; lean_object* v___y_3491_; lean_object* v___y_3492_; lean_object* v___y_3493_; lean_object* v_isLinearInstQ_x3f_3494_; lean_object* v___y_3495_; lean_object* v___y_3496_; lean_object* v___y_3497_; lean_object* v___y_3498_; lean_object* v___y_3499_; lean_object* v___y_3500_; lean_object* v___y_3501_; lean_object* v___y_3502_; lean_object* v___y_3503_; lean_object* v___y_3504_; lean_object* v___y_3541_; uint8_t v___y_3542_; 
v___x_3361_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__1));
lean_inc_ref(v_base_3122_);
lean_inc(v_val_3137_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f___redArg(v___x_3361_, v_val_3137_, v_base_3122_, v_a_3129_, v_a_3130_, v_a_3131_, v_a_3132_, v_a_3133_);
v___y_3541_ = _res.v0;
v___y_3542_ = _res.v1;
}
if (v___y_3542_ == 0)
{
lean_object* v___y_3544_; lean_object* v___y_3545_; lean_object* v___y_3546_; lean_object* v___y_3547_; lean_object* v___y_3548_; lean_object* v___y_3549_; lean_object* v___y_3550_; lean_object* v___y_3551_; lean_object* v___y_3552_; lean_object* v___y_3553_; lean_object* v___y_3554_; lean_object* v_fst_3555_; lean_object* v_snd_3556_; lean_object* v___y_3557_; lean_object* v___y_3558_; lean_object* v___y_3559_; lean_object* v___y_3560_; lean_object* v___y_3575_; lean_object* v___y_3576_; lean_object* v___y_3577_; lean_object* v___y_3578_; lean_object* v___y_3579_; lean_object* v___y_3580_; lean_object* v___y_3581_; lean_object* v___y_3582_; lean_object* v___y_3583_; lean_object* v___y_3584_; lean_object* v___y_3585_; lean_object* v___y_3587_; uint8_t v___y_3588_; 
lean_inc(v___y_3541_);
lean_inc_ref(v_base_3122_);
lean_inc(v_val_3137_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f(v_val_3137_, v_base_3122_, v___y_3541_, v_a_3128_, v_a_3129_, v_a_3130_, v_a_3131_, v_a_3132_, v_a_3133_);
v___y_3587_ = _res.v0;
v___y_3588_ = _res.v1;
}
if (v___y_3588_ == 0)
{
lean_object* v_orderedAddInst_x3f_3590_; lean_object* v___y_3591_; lean_object* v___y_3592_; lean_object* v___y_3593_; lean_object* v___y_3594_; lean_object* v___y_3595_; lean_object* v___y_3596_; lean_object* v___y_3597_; lean_object* v___y_3598_; lean_object* v___y_3599_; lean_object* v___y_3600_; lean_object* v___y_3638_; lean_object* v___y_3639_; lean_object* v___y_3640_; lean_object* v___y_3641_; lean_object* v___y_3642_; lean_object* v___y_3643_; lean_object* v___y_3644_; lean_object* v___y_3645_; lean_object* v___y_3646_; lean_object* v___y_3647_; 
if (lean_obj_tag(v___y_3541_) == 1)
{
if (lean_obj_tag(v___y_3587_) == 1)
{
lean_object* v_val_3649_; lean_object* v_val_3650_; lean_object* v___x_3651_; lean_object* v___y_3652_; uint8_t v___y_3653_; 
v_val_3649_ = lean_ctor_get(v___y_3541_, 0);
v_val_3650_ = lean_ctor_get(v___y_3587_, 0);
v___x_3651_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__62));
lean_inc_ref(v_base_3122_);
lean_inc(v_val_3137_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst___redArg(v___x_3651_, v_val_3137_, v_base_3122_, v_a_3128_, v_a_3129_, v_a_3130_, v_a_3131_, v_a_3132_, v_a_3133_);
v___y_3652_ = _res.v0;
v___y_3653_ = _res.v1;
}
if (v___y_3653_ == 0)
{
lean_object* v___x_3654_; lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v___y_3659_; uint8_t v___y_3660_; 
v___x_3654_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__66));
v___x_3655_ = lean_box(0);
lean_inc(v_val_3137_);
v___x_3656_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3656_, 0, v_val_3137_);
lean_ctor_set(v___x_3656_, 1, v___x_3655_);
v___x_3657_ = l_Lean_mkConst(v___x_3654_, v___x_3656_);
lean_inc(v_val_3650_);
lean_inc(v_val_3649_);
lean_inc_ref(v_base_3122_);
v___x_3658_ = l_Lean_mkApp4(v___x_3657_, v_base_3122_, v___y_3652_, v_val_3649_, v_val_3650_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_3658_, v_a_3129_, v_a_3130_, v_a_3131_, v_a_3132_, v_a_3133_);
v___y_3659_ = _res.v0;
v___y_3660_ = _res.v1;
}
if (v___y_3660_ == 0)
{
v_orderedAddInst_x3f_3590_ = v___y_3659_;
v___y_3591_ = v_a_3124_;
v___y_3592_ = v_a_3125_;
v___y_3593_ = v_a_3126_;
v___y_3594_ = v_a_3127_;
v___y_3595_ = v_a_3128_;
v___y_3596_ = v_a_3129_;
v___y_3597_ = v_a_3130_;
v___y_3598_ = v_a_3131_;
v___y_3599_ = v_a_3132_;
v___y_3600_ = v_a_3133_;
goto v___jp_3589_;
}
else
{
uint8_t v_tag_3661_; 
lean_dec_ref_known(v___y_3587_, 1);
lean_dec_ref_known(v___y_3541_, 1);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_natModuleInst_3123_);
lean_dec_ref(v_base_3122_);
lean_dec_ref(v_type_3121_);
v_tag_3661_ = 1;
struct lean_results_1 _res = {v___y_3659_, v_tag_3661_};
return _res;
}
}
else
{
uint8_t v_tag_3662_; 
lean_dec_ref_known(v___y_3587_, 1);
lean_dec_ref_known(v___y_3541_, 1);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_natModuleInst_3123_);
lean_dec_ref(v_base_3122_);
lean_dec_ref(v_type_3121_);
v_tag_3662_ = 1;
struct lean_results_1 _res = {v___y_3652_, v_tag_3662_};
return _res;
}
}
else
{
v___y_3638_ = v_a_3124_;
v___y_3639_ = v_a_3125_;
v___y_3640_ = v_a_3126_;
v___y_3641_ = v_a_3127_;
v___y_3642_ = v_a_3128_;
v___y_3643_ = v_a_3129_;
v___y_3644_ = v_a_3130_;
v___y_3645_ = v_a_3131_;
v___y_3646_ = v_a_3132_;
v___y_3647_ = v_a_3133_;
goto v___jp_3637_;
}
}
else
{
v___y_3638_ = v_a_3124_;
v___y_3639_ = v_a_3125_;
v___y_3640_ = v_a_3126_;
v___y_3641_ = v_a_3127_;
v___y_3642_ = v_a_3128_;
v___y_3643_ = v_a_3129_;
v___y_3644_ = v_a_3130_;
v___y_3645_ = v_a_3131_;
v___y_3646_ = v_a_3132_;
v___y_3647_ = v_a_3133_;
goto v___jp_3637_;
}
v___jp_3589_:
{
if (!lean_is_scalar(v___y_3541_))
{
if (!lean_is_scalar(v___y_3587_))
{
if (!lean_is_scalar(v_orderedAddInst_x3f_3590_))
{
lean_object* v_val_3604_; lean_object* v_val_3605_; lean_object* v___x_3607_; uint8_t v_isShared_3608_; uint8_t v_isSharedCheck_3636_; 
v_val_3604_ = lean_ctor_get(v___y_3541_, 0);
v_val_3605_ = lean_ctor_get(v___y_3587_, 0);
v_isSharedCheck_3636_ = !lean_is_exclusive(v___y_3587_);
if (v_isSharedCheck_3636_ == 0)
{
v___x_3607_ = v___y_3587_;
v_isShared_3608_ = v_isSharedCheck_3636_;
goto v_resetjp_3606_;
}
else
{
lean_inc(v_val_3605_);
lean_dec(v___y_3587_);
v___x_3607_ = lean_box(0);
v_isShared_3608_ = v_isSharedCheck_3636_;
goto v_resetjp_3606_;
}
v_resetjp_3606_:
{
lean_object* v_val_3609_; lean_object* v___x_3611_; uint8_t v_isShared_3612_; uint8_t v_isSharedCheck_3635_; 
v_val_3609_ = lean_ctor_get(v_orderedAddInst_x3f_3590_, 0);
v_isSharedCheck_3635_ = !lean_is_exclusive(v_orderedAddInst_x3f_3590_);
if (v_isSharedCheck_3635_ == 0)
{
v___x_3611_ = v_orderedAddInst_x3f_3590_;
v_isShared_3612_ = v_isSharedCheck_3635_;
goto v_resetjp_3610_;
}
else
{
lean_inc(v_val_3609_);
lean_dec(v_orderedAddInst_x3f_3590_);
v___x_3611_ = lean_box(0);
v_isShared_3612_ = v_isSharedCheck_3635_;
goto v_resetjp_3610_;
}
v_resetjp_3610_:
{
lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___x_3616_; 
v___x_3613_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__20));
lean_inc(v_val_3609_);
lean_inc(v_val_3605_);
lean_inc(v_val_3604_);
lean_inc_ref(v_natModuleInst_3123_);
lean_inc_ref(v_base_3122_);
lean_inc(v_val_3137_);
v___x_3614_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___lam__1(v_val_3137_, v_base_3122_, v_natModuleInst_3123_, v___x_3613_, v_val_3604_, v_val_3605_, v_val_3609_);
lean_inc_ref(v___x_3614_);
if (v_isShared_3612_ == 0)
{
lean_ctor_set(v___x_3611_, 0, v___x_3614_);
v___x_3616_ = v___x_3611_;
goto v_reusejp_3615_;
}
else
{
lean_object* v_reuseFailAlloc_3634_; 
v_reuseFailAlloc_3634_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3634_, 0, v___x_3614_);
v___x_3616_ = v_reuseFailAlloc_3634_;
goto v_reusejp_3615_;
}
v_reusejp_3615_:
{
lean_object* v___x_3617_; lean_object* v___x_3618_; lean_object* v___x_3620_; 
v___x_3617_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__22));
lean_inc(v_val_3609_);
lean_inc(v_val_3605_);
lean_inc(v_val_3604_);
lean_inc_ref(v_natModuleInst_3123_);
lean_inc_ref(v_base_3122_);
lean_inc(v_val_3137_);
v___x_3618_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___lam__1(v_val_3137_, v_base_3122_, v_natModuleInst_3123_, v___x_3617_, v_val_3604_, v_val_3605_, v_val_3609_);
if (v_isShared_3608_ == 0)
{
lean_ctor_set(v___x_3607_, 0, v___x_3618_);
v___x_3620_ = v___x_3607_;
goto v_reusejp_3619_;
}
else
{
lean_object* v_reuseFailAlloc_3633_; 
v_reuseFailAlloc_3633_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3633_, 0, v___x_3618_);
v___x_3620_ = v_reuseFailAlloc_3633_;
goto v_reusejp_3619_;
}
v_reusejp_3619_:
{
lean_object* v___x_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; lean_object* v___x_3624_; lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v___x_3628_; lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3631_; lean_object* v___x_3632_; 
v___x_3621_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__24));
lean_inc_n(v_val_3609_, 2);
lean_inc(v_val_3605_);
lean_inc_n(v_val_3604_, 3);
lean_inc_ref_n(v_natModuleInst_3123_, 2);
lean_inc_ref_n(v_base_3122_, 2);
lean_inc_n(v_val_3137_, 3);
v___x_3622_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___lam__1(v_val_3137_, v_base_3122_, v_natModuleInst_3123_, v___x_3621_, v_val_3604_, v_val_3605_, v_val_3609_);
v___x_3623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3623_, 0, v___x_3622_);
v___x_3624_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__26));
v___x_3625_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___lam__1(v_val_3137_, v_base_3122_, v_natModuleInst_3123_, v___x_3624_, v_val_3604_, v_val_3605_, v_val_3609_);
v___x_3626_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3626_, 0, v___x_3625_);
v___x_3627_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__30));
v___x_3628_ = lean_box(0);
v___x_3629_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3629_, 0, v_val_3137_);
lean_ctor_set(v___x_3629_, 1, v___x_3628_);
v___x_3630_ = l_Lean_mkConst(v___x_3627_, v___x_3629_);
lean_inc_ref(v_type_3121_);
v___x_3631_ = l_Lean_mkAppB(v___x_3630_, v_type_3121_, v___x_3614_);
v___x_3632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3632_, 0, v___x_3631_);
v___y_3544_ = v___y_3596_;
v___y_3545_ = v___x_3626_;
v___y_3546_ = v___y_3593_;
v___y_3547_ = v___y_3591_;
v___y_3548_ = v___y_3594_;
v___y_3549_ = v___x_3623_;
v___y_3550_ = v___y_3598_;
v___y_3551_ = v___y_3599_;
v___y_3552_ = v___x_3616_;
v___y_3553_ = v___y_3595_;
v___y_3554_ = v___y_3592_;
v_fst_3555_ = v_val_3604_;
v_snd_3556_ = v_val_3609_;
v___y_3557_ = v___x_3620_;
v___y_3558_ = v___y_3600_;
v___y_3559_ = v___y_3597_;
v___y_3560_ = v___x_3632_;
goto v___jp_3543_;
}
}
}
}
}
else
{
lean_object* v___x_3603_; 
lean_dec_ref_known(v___y_3587_, 1);
lean_dec_ref_known(v___y_3541_, 1);
v___x_3603_ = lean_box(0);
v___y_3575_ = v___y_3596_;
v___y_3576_ = v___y_3599_;
v___y_3577_ = v___y_3593_;
v___y_3578_ = v___y_3591_;
v___y_3579_ = v___y_3595_;
v___y_3580_ = v___y_3594_;
v___y_3581_ = v___y_3592_;
v___y_3582_ = v___y_3598_;
v___y_3583_ = v___y_3600_;
v___y_3584_ = v___y_3597_;
v___y_3585_ = v___x_3603_;
goto v___jp_3574_;
}
}
else
{
lean_object* v___x_3602_; 
lean_dec_ref_known(v___y_3541_, 1);
lean_dec(v_orderedAddInst_x3f_3590_);
v___x_3602_ = lean_box(0);
v___y_3575_ = v___y_3596_;
v___y_3576_ = v___y_3599_;
v___y_3577_ = v___y_3593_;
v___y_3578_ = v___y_3591_;
v___y_3579_ = v___y_3595_;
v___y_3580_ = v___y_3594_;
v___y_3581_ = v___y_3592_;
v___y_3582_ = v___y_3598_;
v___y_3583_ = v___y_3600_;
v___y_3584_ = v___y_3597_;
v___y_3585_ = v___x_3602_;
goto v___jp_3574_;
}
}
else
{
lean_object* v___x_3601_; 
lean_dec(v_orderedAddInst_x3f_3590_);
lean_dec(v___y_3587_);
v___x_3601_ = lean_box(0);
v___y_3575_ = v___y_3596_;
v___y_3576_ = v___y_3599_;
v___y_3577_ = v___y_3593_;
v___y_3578_ = v___y_3591_;
v___y_3579_ = v___y_3595_;
v___y_3580_ = v___y_3594_;
v___y_3581_ = v___y_3592_;
v___y_3582_ = v___y_3598_;
v___y_3583_ = v___y_3600_;
v___y_3584_ = v___y_3597_;
v___y_3585_ = v___x_3601_;
goto v___jp_3574_;
}
}
v___jp_3637_:
{
lean_object* v___x_3648_; 
v___x_3648_ = lean_box(0);
v_orderedAddInst_x3f_3590_ = v___x_3648_;
v___y_3591_ = v___y_3638_;
v___y_3592_ = v___y_3639_;
v___y_3593_ = v___y_3640_;
v___y_3594_ = v___y_3641_;
v___y_3595_ = v___y_3642_;
v___y_3596_ = v___y_3643_;
v___y_3597_ = v___y_3644_;
v___y_3598_ = v___y_3645_;
v___y_3599_ = v___y_3646_;
v___y_3600_ = v___y_3647_;
goto v___jp_3589_;
}
}
else
{
uint8_t v_tag_3663_; 
lean_dec(v___y_3541_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_natModuleInst_3123_);
lean_dec_ref(v_base_3122_);
lean_dec_ref(v_type_3121_);
v_tag_3663_ = 1;
struct lean_results_1 _res = {v___y_3587_, v_tag_3663_};
return _res;
}
v___jp_3543_:
{
lean_object* v___y_3561_; uint8_t v___y_3562_; 
lean_inc_ref(v_base_3122_);
lean_inc(v_val_3137_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f(v_val_3137_, v_base_3122_, v___y_3541_, v___y_3553_, v___y_3544_, v___y_3559_, v___y_3550_, v___y_3551_, v___y_3558_);
v___y_3561_ = _res.v0;
v___y_3562_ = _res.v1;
}
if (v___y_3562_ == 0)
{
if (!lean_is_scalar(v___y_3561_))
{
lean_object* v_val_3563_; lean_object* v___x_3565_; uint8_t v_isShared_3566_; uint8_t v_isSharedCheck_3572_; 
v_val_3563_ = lean_ctor_get(v___y_3561_, 0);
v_isSharedCheck_3572_ = !lean_is_exclusive(v___y_3561_);
if (v_isSharedCheck_3572_ == 0)
{
v___x_3565_ = v___y_3561_;
v_isShared_3566_ = v_isSharedCheck_3572_;
goto v_resetjp_3564_;
}
else
{
lean_inc(v_val_3563_);
lean_dec(v___y_3561_);
v___x_3565_ = lean_box(0);
v_isShared_3566_ = v_isSharedCheck_3572_;
goto v_resetjp_3564_;
}
v_resetjp_3564_:
{
lean_object* v___x_3567_; lean_object* v___x_3568_; lean_object* v___x_3570_; 
v___x_3567_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__18));
lean_inc_ref(v_natModuleInst_3123_);
lean_inc_ref(v_base_3122_);
lean_inc(v_val_3137_);
v___x_3568_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___lam__1(v_val_3137_, v_base_3122_, v_natModuleInst_3123_, v___x_3567_, v_fst_3555_, v_val_3563_, v_snd_3556_);
if (v_isShared_3566_ == 0)
{
lean_ctor_set(v___x_3565_, 0, v___x_3568_);
v___x_3570_ = v___x_3565_;
goto v_reusejp_3569_;
}
else
{
lean_object* v_reuseFailAlloc_3571_; 
v_reuseFailAlloc_3571_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3571_, 0, v___x_3568_);
v___x_3570_ = v_reuseFailAlloc_3571_;
goto v_reusejp_3569_;
}
v_reusejp_3569_:
{
v___y_3489_ = v___y_3545_;
v___y_3490_ = v___y_3552_;
v___y_3491_ = v___y_3549_;
v___y_3492_ = v___y_3560_;
v___y_3493_ = v___y_3557_;
v_isLinearInstQ_x3f_3494_ = v___x_3570_;
v___y_3495_ = v___y_3547_;
v___y_3496_ = v___y_3554_;
v___y_3497_ = v___y_3546_;
v___y_3498_ = v___y_3548_;
v___y_3499_ = v___y_3553_;
v___y_3500_ = v___y_3544_;
v___y_3501_ = v___y_3559_;
v___y_3502_ = v___y_3550_;
v___y_3503_ = v___y_3551_;
v___y_3504_ = v___y_3558_;
goto v___jp_3488_;
}
}
}
else
{
lean_dec_ref(v_snd_3556_);
lean_dec_ref(v_fst_3555_);
v___y_3489_ = v___y_3545_;
v___y_3490_ = v___y_3552_;
v___y_3491_ = v___y_3549_;
v___y_3492_ = v___y_3560_;
v___y_3493_ = v___y_3557_;
v_isLinearInstQ_x3f_3494_ = v___y_3561_;
v___y_3495_ = v___y_3547_;
v___y_3496_ = v___y_3554_;
v___y_3497_ = v___y_3546_;
v___y_3498_ = v___y_3548_;
v___y_3499_ = v___y_3553_;
v___y_3500_ = v___y_3544_;
v___y_3501_ = v___y_3559_;
v___y_3502_ = v___y_3550_;
v___y_3503_ = v___y_3551_;
v___y_3504_ = v___y_3558_;
goto v___jp_3488_;
}
}
else
{
uint8_t v_tag_3573_; 
lean_dec(v___y_3560_);
lean_dec(v___y_3557_);
lean_dec_ref(v_snd_3556_);
lean_dec_ref(v_fst_3555_);
lean_dec(v___y_3552_);
lean_dec(v___y_3549_);
lean_dec(v___y_3545_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_natModuleInst_3123_);
lean_dec_ref(v_base_3122_);
lean_dec_ref(v_type_3121_);
v_tag_3573_ = 1;
struct lean_results_1 _res = {v___y_3561_, v_tag_3573_};
return _res;
}
}
v___jp_3574_:
{
lean_object* v___x_3586_; 
v___x_3586_ = lean_box(0);
v___y_3489_ = v___x_3586_;
v___y_3490_ = v___x_3586_;
v___y_3491_ = v___x_3586_;
v___y_3492_ = v___x_3586_;
v___y_3493_ = v___x_3586_;
v_isLinearInstQ_x3f_3494_ = v___x_3586_;
v___y_3495_ = v___y_3578_;
v___y_3496_ = v___y_3581_;
v___y_3497_ = v___y_3577_;
v___y_3498_ = v___y_3580_;
v___y_3499_ = v___y_3579_;
v___y_3500_ = v___y_3575_;
v___y_3501_ = v___y_3584_;
v___y_3502_ = v___y_3582_;
v___y_3503_ = v___y_3576_;
v___y_3504_ = v___y_3583_;
goto v___jp_3488_;
}
}
else
{
uint8_t v_tag_3664_; 
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_natModuleInst_3123_);
lean_dec_ref(v_base_3122_);
lean_dec_ref(v_type_3121_);
v_tag_3664_ = 1;
struct lean_results_1 _res = {v___y_3541_, v_tag_3664_};
return _res;
}
v___jp_3141_:
{
lean_object* v___y_3162_; uint8_t v___y_3163_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(v___y_3159_, v___y_3144_);
v___y_3162_ = _res.v0;
v___y_3163_ = _res.v1;
}
if (v___y_3163_ == 0)
{
lean_object* v_structs_3164_; lean_object* v___x_3165_; lean_object* v___x_3166_; lean_object* v___x_3168_; 
v_structs_3164_ = lean_ctor_get(v___y_3162_, 0);
lean_inc_ref(v_structs_3164_);
lean_dec(v___y_3162_);
v___x_3165_ = lean_array_get_size(v_structs_3164_);
lean_dec_ref(v_structs_3164_);
v___x_3166_ = lean_box(0);
lean_inc_ref(v___y_3149_);
if (v_isShared_3140_ == 0)
{
lean_ctor_set(v___x_3139_, 0, v___y_3149_);
v___x_3168_ = v___x_3139_;
goto v_reusejp_3167_;
}
else
{
lean_object* v_reuseFailAlloc_3186_; 
v_reuseFailAlloc_3186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3186_, 0, v___y_3149_);
v___x_3168_ = v_reuseFailAlloc_3186_;
goto v_reusejp_3167_;
}
v_reusejp_3167_:
{
lean_object* v___x_3169_; lean_object* v___x_3170_; lean_object* v___x_3171_; lean_object* v___x_3172_; size_t v___x_3173_; lean_object* v___x_3174_; lean_object* v___x_3175_; uint8_t v___x_3176_; lean_object* v___x_3177_; lean_object* v___x_3178_; lean_object* v___f_3179_; lean_object* v___x_3180_; lean_object* v___y_3181_; uint8_t v___y_3182_; 
lean_inc_ref(v___y_3150_);
v___x_3169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3169_, 0, v___y_3150_);
v___x_3170_ = lean_unsigned_to_nat(32u);
v___x_3171_ = lean_mk_empty_array_with_capacity(v___x_3170_);
v___x_3172_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__4, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__4);
v___x_3173_ = ((size_t)5ULL);
lean_inc(v___y_3154_);
v___x_3174_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_3174_, 0, v___x_3172_);
lean_ctor_set(v___x_3174_, 1, v___x_3171_);
lean_ctor_set(v___x_3174_, 2, v___y_3154_);
lean_ctor_set(v___x_3174_, 3, v___y_3154_);
lean_ctor_set_usize(v___x_3174_, 4, v___x_3173_);
v___x_3175_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__6, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__6);
v___x_3176_ = 0;
v___x_3177_ = lean_box(0);
lean_inc_ref_n(v___x_3174_, 7);
v___x_3178_ = lean_alloc_ctor(0, 42, 1);
lean_ctor_set(v___x_3178_, 0, v___x_3165_);
lean_ctor_set(v___x_3178_, 1, v___x_3166_);
lean_ctor_set(v___x_3178_, 2, v_type_3121_);
lean_ctor_set(v___x_3178_, 3, v_val_3137_);
lean_ctor_set(v___x_3178_, 4, v___y_3157_);
lean_ctor_set(v___x_3178_, 5, v___y_3151_);
lean_ctor_set(v___x_3178_, 6, v___y_3158_);
lean_ctor_set(v___x_3178_, 7, v___y_3147_);
lean_ctor_set(v___x_3178_, 8, v___y_3145_);
lean_ctor_set(v___x_3178_, 9, v___y_3142_);
lean_ctor_set(v___x_3178_, 10, v___y_3146_);
lean_ctor_set(v___x_3178_, 11, v___y_3148_);
lean_ctor_set(v___x_3178_, 12, v___x_3166_);
lean_ctor_set(v___x_3178_, 13, v___x_3166_);
lean_ctor_set(v___x_3178_, 14, v___x_3166_);
lean_ctor_set(v___x_3178_, 15, v___x_3166_);
lean_ctor_set(v___x_3178_, 16, v___x_3166_);
lean_ctor_set(v___x_3178_, 17, v___y_3160_);
lean_ctor_set(v___x_3178_, 18, v___y_3155_);
lean_ctor_set(v___x_3178_, 19, v___x_3166_);
lean_ctor_set(v___x_3178_, 20, v___y_3152_);
lean_ctor_set(v___x_3178_, 21, v_a_3161_);
lean_ctor_set(v___x_3178_, 22, v___y_3143_);
lean_ctor_set(v___x_3178_, 23, v___y_3149_);
lean_ctor_set(v___x_3178_, 24, v___y_3150_);
lean_ctor_set(v___x_3178_, 25, v___x_3168_);
lean_ctor_set(v___x_3178_, 26, v___x_3169_);
lean_ctor_set(v___x_3178_, 27, v___x_3166_);
lean_ctor_set(v___x_3178_, 28, v___y_3156_);
lean_ctor_set(v___x_3178_, 29, v___y_3153_);
lean_ctor_set(v___x_3178_, 30, v___x_3174_);
lean_ctor_set(v___x_3178_, 31, v___x_3175_);
lean_ctor_set(v___x_3178_, 32, v___x_3174_);
lean_ctor_set(v___x_3178_, 33, v___x_3174_);
lean_ctor_set(v___x_3178_, 34, v___x_3174_);
lean_ctor_set(v___x_3178_, 35, v___x_3174_);
lean_ctor_set(v___x_3178_, 36, v___x_3166_);
lean_ctor_set(v___x_3178_, 37, v___x_3175_);
lean_ctor_set(v___x_3178_, 38, v___x_3174_);
lean_ctor_set(v___x_3178_, 39, v___x_3177_);
lean_ctor_set(v___x_3178_, 40, v___x_3174_);
lean_ctor_set(v___x_3178_, 41, v___x_3174_);
lean_ctor_set_uint8(v___x_3178_, sizeof(void*)*42, v___x_3176_);
v___f_3179_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___lam__1), 2, 1);
lean_closure_set(v___f_3179_, 0, v___x_3178_);
v___x_3180_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_3180_, v___f_3179_, v___y_3159_);
v___y_3181_ = _res.v0;
v___y_3182_ = _res.v1;
}
if (v___y_3182_ == 0)
{
lean_object* v___x_3183_; uint8_t v_tag_3184_; 
lean_dec(v___y_3181_);
v___x_3183_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3183_, 0, v___x_3165_);
v_tag_3184_ = 0;
struct lean_results_1 _res = {v___x_3183_, v_tag_3184_};
return _res;
}
else
{
uint8_t v_tag_3185_; 
v_tag_3185_ = 1;
struct lean_results_1 _res = {v___y_3181_, v_tag_3185_};
return _res;
}
}
}
else
{
uint8_t v_tag_3187_; 
lean_dec(v_a_3161_);
lean_dec_ref(v___y_3160_);
lean_dec(v___y_3158_);
lean_dec_ref(v___y_3157_);
lean_dec_ref(v___y_3156_);
lean_dec_ref(v___y_3155_);
lean_dec(v___y_3154_);
lean_dec_ref(v___y_3153_);
lean_dec(v___y_3152_);
lean_dec(v___y_3151_);
lean_dec_ref(v___y_3150_);
lean_dec_ref(v___y_3149_);
lean_dec(v___y_3148_);
lean_dec(v___y_3147_);
lean_dec(v___y_3146_);
lean_dec(v___y_3145_);
lean_dec_ref(v___y_3143_);
lean_dec(v___y_3142_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3187_ = 1;
struct lean_results_1 _res = {v___y_3162_, v_tag_3187_};
return _res;
}
}
v___jp_3188_:
{
if (!lean_is_scalar(v___y_3208_))
{
lean_object* v_val_3214_; lean_object* v___x_3215_; lean_object* v___x_3216_; lean_object* v___x_3217_; lean_object* v___y_3218_; uint8_t v___y_3219_; 
v_val_3214_ = lean_ctor_get(v___y_3208_, 0);
v___x_3215_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__12));
v___x_3216_ = l_Lean_mkConst(v___x_3215_, v___y_3204_);
lean_inc(v_val_3214_);
lean_inc_ref(v_type_3121_);
v___x_3217_ = l_Lean_mkAppB(v___x_3216_, v_type_3121_, v_val_3214_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_3217_, v___y_3193_, v___y_3198_, v___y_3195_, v___y_3203_, v___y_3191_, v___y_3202_);
v___y_3218_ = _res.v0;
v___y_3219_ = _res.v1;
}
if (v___y_3219_ == 0)
{
lean_object* v___x_3220_; 
v___x_3220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3220_, 0, v___y_3218_);
v___y_3142_ = v___y_3189_;
v___y_3143_ = v___y_3190_;
v___y_3144_ = v___y_3191_;
v___y_3145_ = v___y_3192_;
v___y_3146_ = v___y_3194_;
v___y_3147_ = v___y_3196_;
v___y_3148_ = v___y_3197_;
v___y_3149_ = v___y_3199_;
v___y_3150_ = v___y_3200_;
v___y_3151_ = v___y_3201_;
v___y_3152_ = v_a_3213_;
v___y_3153_ = v___y_3205_;
v___y_3154_ = v___y_3206_;
v___y_3155_ = v___y_3207_;
v___y_3156_ = v___y_3210_;
v___y_3157_ = v___y_3209_;
v___y_3158_ = v___y_3208_;
v___y_3159_ = v___y_3211_;
v___y_3160_ = v___y_3212_;
v_a_3161_ = v___x_3220_;
goto v___jp_3141_;
}
else
{
uint8_t v_tag_3221_; 
lean_dec_ref_known(v___y_3208_, 1);
lean_dec(v_a_3213_);
lean_dec_ref(v___y_3212_);
lean_dec_ref(v___y_3210_);
lean_dec_ref(v___y_3209_);
lean_dec_ref(v___y_3207_);
lean_dec(v___y_3206_);
lean_dec_ref(v___y_3205_);
lean_dec(v___y_3201_);
lean_dec_ref(v___y_3200_);
lean_dec_ref(v___y_3199_);
lean_dec(v___y_3197_);
lean_dec(v___y_3196_);
lean_dec(v___y_3194_);
lean_dec(v___y_3192_);
lean_dec_ref(v___y_3190_);
lean_dec(v___y_3189_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3221_ = 1;
struct lean_results_1 _res = {v___y_3218_, v_tag_3221_};
return _res;
}
}
else
{
lean_dec(v___y_3204_);
v___y_3142_ = v___y_3189_;
v___y_3143_ = v___y_3190_;
v___y_3144_ = v___y_3191_;
v___y_3145_ = v___y_3192_;
v___y_3146_ = v___y_3194_;
v___y_3147_ = v___y_3196_;
v___y_3148_ = v___y_3197_;
v___y_3149_ = v___y_3199_;
v___y_3150_ = v___y_3200_;
v___y_3151_ = v___y_3201_;
v___y_3152_ = v_a_3213_;
v___y_3153_ = v___y_3205_;
v___y_3154_ = v___y_3206_;
v___y_3155_ = v___y_3207_;
v___y_3156_ = v___y_3210_;
v___y_3157_ = v___y_3209_;
v___y_3158_ = v___y_3208_;
v___y_3159_ = v___y_3211_;
v___y_3160_ = v___y_3212_;
v_a_3161_ = v___y_3208_;
goto v___jp_3141_;
}
}
v___jp_3222_:
{
lean_object* v___x_3261_; lean_object* v___x_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; lean_object* v___y_3265_; uint8_t v___y_3266_; 
v___x_3261_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__15));
lean_inc_ref(v___y_3231_);
v___x_3262_ = l_Lean_Name_mkStr2(v___y_3231_, v___x_3261_);
lean_inc(v___y_3230_);
v___x_3263_ = l_Lean_mkConst(v___x_3262_, v___y_3230_);
lean_inc_ref(v_type_3121_);
v___x_3264_ = l_Lean_mkAppB(v___x_3263_, v_type_3121_, v___y_3226_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeConst(v___x_3264_, v___y_3251_, v___y_3252_, v___y_3253_, v___y_3254_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_);
v___y_3265_ = _res.v0;
v___y_3266_ = _res.v1;
}
if (v___y_3266_ == 0)
{
lean_object* v___x_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___y_3271_; uint8_t v___y_3272_; 
v___x_3267_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__20));
lean_inc_ref(v___y_3235_);
v___x_3268_ = l_Lean_Name_mkStr2(v___y_3235_, v___x_3267_);
lean_inc(v___y_3230_);
v___x_3269_ = l_Lean_mkConst(v___x_3268_, v___y_3230_);
lean_inc_ref(v_type_3121_);
v___x_3270_ = l_Lean_mkApp3(v___x_3269_, v_type_3121_, v___y_3243_, v___y_3248_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_3270_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_);
v___y_3271_ = _res.v0;
v___y_3272_ = _res.v1;
}
if (v___y_3272_ == 0)
{
lean_object* v___x_3273_; lean_object* v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___y_3277_; uint8_t v___y_3278_; 
v___x_3273_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__63));
lean_inc_ref(v___y_3237_);
v___x_3274_ = l_Lean_Name_mkStr2(v___y_3237_, v___x_3273_);
lean_inc(v___y_3242_);
v___x_3275_ = l_Lean_mkConst(v___x_3274_, v___y_3242_);
lean_inc_ref_n(v_type_3121_, 3);
v___x_3276_ = l_Lean_mkApp4(v___x_3275_, v_type_3121_, v_type_3121_, v_type_3121_, v___y_3225_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_3276_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_);
v___y_3277_ = _res.v0;
v___y_3278_ = _res.v1;
}
if (v___y_3278_ == 0)
{
lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___y_3283_; uint8_t v___y_3284_; 
v___x_3279_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__24));
lean_inc_ref(v___y_3240_);
v___x_3280_ = l_Lean_Name_mkStr2(v___y_3240_, v___x_3279_);
v___x_3281_ = l_Lean_mkConst(v___x_3280_, v___y_3242_);
lean_inc_ref_n(v_type_3121_, 3);
v___x_3282_ = l_Lean_mkApp4(v___x_3281_, v_type_3121_, v_type_3121_, v_type_3121_, v___y_3223_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_3282_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_);
v___y_3283_ = _res.v0;
v___y_3284_ = _res.v1;
}
if (v___y_3284_ == 0)
{
lean_object* v___x_3285_; lean_object* v___x_3286_; lean_object* v___x_3287_; lean_object* v___x_3288_; lean_object* v___y_3289_; uint8_t v___y_3290_; 
v___x_3285_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__28));
lean_inc_ref(v___y_3229_);
v___x_3286_ = l_Lean_Name_mkStr2(v___y_3229_, v___x_3285_);
lean_inc(v___y_3230_);
v___x_3287_ = l_Lean_mkConst(v___x_3286_, v___y_3230_);
lean_inc_ref(v_type_3121_);
v___x_3288_ = l_Lean_mkAppB(v___x_3287_, v_type_3121_, v___y_3241_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_3288_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_);
v___y_3289_ = _res.v0;
v___y_3290_ = _res.v1;
}
if (v___y_3290_ == 0)
{
lean_object* v___x_3291_; lean_object* v___x_3292_; lean_object* v___x_3293_; lean_object* v___x_3294_; lean_object* v___y_3295_; uint8_t v___y_3296_; 
v___x_3291_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___closed__0));
lean_inc_ref(v___y_3234_);
v___x_3292_ = l_Lean_Name_mkStr2(v___y_3234_, v___x_3291_);
v___x_3293_ = l_Lean_mkConst(v___x_3292_, v___y_3246_);
lean_inc_ref_n(v_type_3121_, 2);
lean_inc_ref(v___x_3293_);
v___x_3294_ = l_Lean_mkApp4(v___x_3293_, v___y_3249_, v_type_3121_, v_type_3121_, v___y_3238_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_3294_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_);
v___y_3295_ = _res.v0;
v___y_3296_ = _res.v1;
}
if (v___y_3296_ == 0)
{
lean_object* v___x_3297_; lean_object* v___y_3298_; uint8_t v___y_3299_; 
lean_inc_ref_n(v_type_3121_, 2);
v___x_3297_ = l_Lean_mkApp4(v___x_3293_, v___y_3250_, v_type_3121_, v_type_3121_, v___y_3245_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_3297_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_);
v___y_3298_ = _res.v0;
v___y_3299_ = _res.v1;
}
if (v___y_3299_ == 0)
{
if (!lean_is_scalar(v___y_3244_))
{
lean_object* v_val_3300_; lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___y_3304_; uint8_t v___y_3305_; 
v_val_3300_ = lean_ctor_get(v___y_3244_, 0);
v___x_3301_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__46));
lean_inc(v___y_3230_);
v___x_3302_ = l_Lean_mkConst(v___x_3301_, v___y_3230_);
lean_inc(v_val_3300_);
lean_inc_ref(v_type_3121_);
v___x_3303_ = l_Lean_mkAppB(v___x_3302_, v_type_3121_, v_val_3300_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_3303_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_);
v___y_3304_ = _res.v0;
v___y_3305_ = _res.v1;
}
if (v___y_3305_ == 0)
{
lean_object* v___x_3306_; 
v___x_3306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3306_, 0, v___y_3304_);
v___y_3189_ = v___y_3224_;
v___y_3190_ = v___y_3277_;
v___y_3191_ = v___y_3259_;
v___y_3192_ = v___y_3236_;
v___y_3193_ = v___y_3255_;
v___y_3194_ = v___y_3227_;
v___y_3195_ = v___y_3257_;
v___y_3196_ = v___y_3228_;
v___y_3197_ = v___y_3239_;
v___y_3198_ = v___y_3256_;
v___y_3199_ = v___y_3295_;
v___y_3200_ = v___y_3298_;
v___y_3201_ = v___y_3244_;
v___y_3202_ = v___y_3260_;
v___y_3203_ = v___y_3258_;
v___y_3204_ = v___y_3230_;
v___y_3205_ = v___y_3289_;
v___y_3206_ = v___y_3232_;
v___y_3207_ = v___y_3271_;
v___y_3208_ = v___y_3233_;
v___y_3209_ = v___y_3247_;
v___y_3210_ = v___y_3283_;
v___y_3211_ = v___y_3251_;
v___y_3212_ = v___y_3265_;
v_a_3213_ = v___x_3306_;
goto v___jp_3188_;
}
else
{
uint8_t v_tag_3307_; 
lean_dec_ref_known(v___y_3244_, 1);
lean_dec(v___y_3298_);
lean_dec(v___y_3295_);
lean_dec(v___y_3289_);
lean_dec(v___y_3283_);
lean_dec(v___y_3277_);
lean_dec(v___y_3271_);
lean_dec(v___y_3265_);
lean_dec_ref(v___y_3247_);
lean_dec(v___y_3239_);
lean_dec(v___y_3236_);
lean_dec(v___y_3233_);
lean_dec(v___y_3232_);
lean_dec(v___y_3230_);
lean_dec(v___y_3228_);
lean_dec(v___y_3227_);
lean_dec(v___y_3224_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3307_ = 1;
struct lean_results_1 _res = {v___y_3304_, v_tag_3307_};
return _res;
}
}
else
{
v___y_3189_ = v___y_3224_;
v___y_3190_ = v___y_3277_;
v___y_3191_ = v___y_3259_;
v___y_3192_ = v___y_3236_;
v___y_3193_ = v___y_3255_;
v___y_3194_ = v___y_3227_;
v___y_3195_ = v___y_3257_;
v___y_3196_ = v___y_3228_;
v___y_3197_ = v___y_3239_;
v___y_3198_ = v___y_3256_;
v___y_3199_ = v___y_3295_;
v___y_3200_ = v___y_3298_;
v___y_3201_ = v___y_3244_;
v___y_3202_ = v___y_3260_;
v___y_3203_ = v___y_3258_;
v___y_3204_ = v___y_3230_;
v___y_3205_ = v___y_3289_;
v___y_3206_ = v___y_3232_;
v___y_3207_ = v___y_3271_;
v___y_3208_ = v___y_3233_;
v___y_3209_ = v___y_3247_;
v___y_3210_ = v___y_3283_;
v___y_3211_ = v___y_3251_;
v___y_3212_ = v___y_3265_;
v_a_3213_ = v___y_3244_;
goto v___jp_3188_;
}
}
else
{
uint8_t v_tag_3308_; 
lean_dec(v___y_3295_);
lean_dec(v___y_3289_);
lean_dec(v___y_3283_);
lean_dec(v___y_3277_);
lean_dec(v___y_3271_);
lean_dec(v___y_3265_);
lean_dec_ref(v___y_3247_);
lean_dec(v___y_3244_);
lean_dec(v___y_3239_);
lean_dec(v___y_3236_);
lean_dec(v___y_3233_);
lean_dec(v___y_3232_);
lean_dec(v___y_3230_);
lean_dec(v___y_3228_);
lean_dec(v___y_3227_);
lean_dec(v___y_3224_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3308_ = 1;
struct lean_results_1 _res = {v___y_3298_, v_tag_3308_};
return _res;
}
}
else
{
uint8_t v_tag_3309_; 
lean_dec_ref(v___x_3293_);
lean_dec(v___y_3289_);
lean_dec(v___y_3283_);
lean_dec(v___y_3277_);
lean_dec(v___y_3271_);
lean_dec(v___y_3265_);
lean_dec_ref(v___y_3250_);
lean_dec_ref(v___y_3247_);
lean_dec_ref(v___y_3245_);
lean_dec(v___y_3244_);
lean_dec(v___y_3239_);
lean_dec(v___y_3236_);
lean_dec(v___y_3233_);
lean_dec(v___y_3232_);
lean_dec(v___y_3230_);
lean_dec(v___y_3228_);
lean_dec(v___y_3227_);
lean_dec(v___y_3224_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3309_ = 1;
struct lean_results_1 _res = {v___y_3295_, v_tag_3309_};
return _res;
}
}
else
{
uint8_t v_tag_3310_; 
lean_dec(v___y_3283_);
lean_dec(v___y_3277_);
lean_dec(v___y_3271_);
lean_dec(v___y_3265_);
lean_dec_ref(v___y_3250_);
lean_dec_ref(v___y_3249_);
lean_dec_ref(v___y_3247_);
lean_dec(v___y_3246_);
lean_dec_ref(v___y_3245_);
lean_dec(v___y_3244_);
lean_dec(v___y_3239_);
lean_dec_ref(v___y_3238_);
lean_dec(v___y_3236_);
lean_dec(v___y_3233_);
lean_dec(v___y_3232_);
lean_dec(v___y_3230_);
lean_dec(v___y_3228_);
lean_dec(v___y_3227_);
lean_dec(v___y_3224_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3310_ = 1;
struct lean_results_1 _res = {v___y_3289_, v_tag_3310_};
return _res;
}
}
else
{
uint8_t v_tag_3311_; 
lean_dec(v___y_3277_);
lean_dec(v___y_3271_);
lean_dec(v___y_3265_);
lean_dec_ref(v___y_3250_);
lean_dec_ref(v___y_3249_);
lean_dec_ref(v___y_3247_);
lean_dec(v___y_3246_);
lean_dec_ref(v___y_3245_);
lean_dec(v___y_3244_);
lean_dec_ref(v___y_3241_);
lean_dec(v___y_3239_);
lean_dec_ref(v___y_3238_);
lean_dec(v___y_3236_);
lean_dec(v___y_3233_);
lean_dec(v___y_3232_);
lean_dec(v___y_3230_);
lean_dec(v___y_3228_);
lean_dec(v___y_3227_);
lean_dec(v___y_3224_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3311_ = 1;
struct lean_results_1 _res = {v___y_3283_, v_tag_3311_};
return _res;
}
}
else
{
uint8_t v_tag_3312_; 
lean_dec(v___y_3271_);
lean_dec(v___y_3265_);
lean_dec_ref(v___y_3250_);
lean_dec_ref(v___y_3249_);
lean_dec_ref(v___y_3247_);
lean_dec(v___y_3246_);
lean_dec_ref(v___y_3245_);
lean_dec(v___y_3244_);
lean_dec(v___y_3242_);
lean_dec_ref(v___y_3241_);
lean_dec(v___y_3239_);
lean_dec_ref(v___y_3238_);
lean_dec(v___y_3236_);
lean_dec(v___y_3233_);
lean_dec(v___y_3232_);
lean_dec(v___y_3230_);
lean_dec(v___y_3228_);
lean_dec(v___y_3227_);
lean_dec(v___y_3224_);
lean_dec_ref(v___y_3223_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3312_ = 1;
struct lean_results_1 _res = {v___y_3277_, v_tag_3312_};
return _res;
}
}
else
{
uint8_t v_tag_3313_; 
lean_dec(v___y_3265_);
lean_dec_ref(v___y_3250_);
lean_dec_ref(v___y_3249_);
lean_dec_ref(v___y_3247_);
lean_dec(v___y_3246_);
lean_dec_ref(v___y_3245_);
lean_dec(v___y_3244_);
lean_dec(v___y_3242_);
lean_dec_ref(v___y_3241_);
lean_dec(v___y_3239_);
lean_dec_ref(v___y_3238_);
lean_dec(v___y_3236_);
lean_dec(v___y_3233_);
lean_dec(v___y_3232_);
lean_dec(v___y_3230_);
lean_dec(v___y_3228_);
lean_dec(v___y_3227_);
lean_dec_ref(v___y_3225_);
lean_dec(v___y_3224_);
lean_dec_ref(v___y_3223_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3313_ = 1;
struct lean_results_1 _res = {v___y_3271_, v_tag_3313_};
return _res;
}
}
else
{
uint8_t v_tag_3314_; 
lean_dec_ref(v___y_3250_);
lean_dec_ref(v___y_3249_);
lean_dec_ref(v___y_3248_);
lean_dec_ref(v___y_3247_);
lean_dec(v___y_3246_);
lean_dec_ref(v___y_3245_);
lean_dec(v___y_3244_);
lean_dec_ref(v___y_3243_);
lean_dec(v___y_3242_);
lean_dec_ref(v___y_3241_);
lean_dec(v___y_3239_);
lean_dec_ref(v___y_3238_);
lean_dec(v___y_3236_);
lean_dec(v___y_3233_);
lean_dec(v___y_3232_);
lean_dec(v___y_3230_);
lean_dec(v___y_3228_);
lean_dec(v___y_3227_);
lean_dec_ref(v___y_3225_);
lean_dec(v___y_3224_);
lean_dec_ref(v___y_3223_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3314_ = 1;
struct lean_results_1 _res = {v___y_3265_, v_tag_3314_};
return _res;
}
}
v___jp_3315_:
{
if (lean_obj_tag(v___y_3326_) == 1)
{
lean_object* v_val_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3357_; lean_object* v___y_3358_; uint8_t v___y_3359_; 
v_val_3354_ = lean_ctor_get(v___y_3326_, 0);
v___x_3355_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__3));
lean_inc(v___y_3323_);
v___x_3356_ = l_Lean_mkConst(v___x_3355_, v___y_3323_);
lean_inc_ref(v_type_3121_);
v___x_3357_ = l_Lean_Expr_app___override(v___x_3356_, v_type_3121_);
lean_inc(v_val_3354_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_3357_, v_val_3354_, v___y_3349_);
v___y_3358_ = _res.v0;
v___y_3359_ = _res.v1;
}
if (v___y_3359_ == 0)
{
lean_dec(v___y_3358_);
v___y_3223_ = v___y_3317_;
v___y_3224_ = v___y_3316_;
v___y_3225_ = v___y_3318_;
v___y_3226_ = v___y_3320_;
v___y_3227_ = v___y_3319_;
v___y_3228_ = v___y_3321_;
v___y_3229_ = v___y_3322_;
v___y_3230_ = v___y_3323_;
v___y_3231_ = v___y_3324_;
v___y_3232_ = v___y_3325_;
v___y_3233_ = v___y_3326_;
v___y_3234_ = v___y_3327_;
v___y_3235_ = v___y_3328_;
v___y_3236_ = v___y_3329_;
v___y_3237_ = v___y_3330_;
v___y_3238_ = v___y_3331_;
v___y_3239_ = v___y_3332_;
v___y_3240_ = v___y_3333_;
v___y_3241_ = v___y_3334_;
v___y_3242_ = v___y_3335_;
v___y_3243_ = v___y_3336_;
v___y_3244_ = v___y_3337_;
v___y_3245_ = v___y_3338_;
v___y_3246_ = v___y_3339_;
v___y_3247_ = v___y_3340_;
v___y_3248_ = v___y_3341_;
v___y_3249_ = v___y_3343_;
v___y_3250_ = v___y_3342_;
v___y_3251_ = v___y_3344_;
v___y_3252_ = v___y_3345_;
v___y_3253_ = v___y_3346_;
v___y_3254_ = v___y_3347_;
v___y_3255_ = v___y_3348_;
v___y_3256_ = v___y_3349_;
v___y_3257_ = v___y_3350_;
v___y_3258_ = v___y_3351_;
v___y_3259_ = v___y_3352_;
v___y_3260_ = v___y_3353_;
goto v___jp_3222_;
}
else
{
uint8_t v_tag_3360_; 
lean_dec_ref_known(v___y_3326_, 1);
lean_dec_ref(v___y_3343_);
lean_dec_ref(v___y_3342_);
lean_dec_ref(v___y_3341_);
lean_dec_ref(v___y_3340_);
lean_dec(v___y_3339_);
lean_dec_ref(v___y_3338_);
lean_dec(v___y_3337_);
lean_dec_ref(v___y_3336_);
lean_dec(v___y_3335_);
lean_dec_ref(v___y_3334_);
lean_dec(v___y_3332_);
lean_dec_ref(v___y_3331_);
lean_dec(v___y_3329_);
lean_dec(v___y_3325_);
lean_dec(v___y_3323_);
lean_dec(v___y_3321_);
lean_dec_ref(v___y_3320_);
lean_dec(v___y_3319_);
lean_dec_ref(v___y_3318_);
lean_dec_ref(v___y_3317_);
lean_dec(v___y_3316_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3360_ = 1;
struct lean_results_1 _res = {v___y_3358_, v_tag_3360_};
return _res;
}
}
else
{
v___y_3223_ = v___y_3317_;
v___y_3224_ = v___y_3316_;
v___y_3225_ = v___y_3318_;
v___y_3226_ = v___y_3320_;
v___y_3227_ = v___y_3319_;
v___y_3228_ = v___y_3321_;
v___y_3229_ = v___y_3322_;
v___y_3230_ = v___y_3323_;
v___y_3231_ = v___y_3324_;
v___y_3232_ = v___y_3325_;
v___y_3233_ = v___y_3326_;
v___y_3234_ = v___y_3327_;
v___y_3235_ = v___y_3328_;
v___y_3236_ = v___y_3329_;
v___y_3237_ = v___y_3330_;
v___y_3238_ = v___y_3331_;
v___y_3239_ = v___y_3332_;
v___y_3240_ = v___y_3333_;
v___y_3241_ = v___y_3334_;
v___y_3242_ = v___y_3335_;
v___y_3243_ = v___y_3336_;
v___y_3244_ = v___y_3337_;
v___y_3245_ = v___y_3338_;
v___y_3246_ = v___y_3339_;
v___y_3247_ = v___y_3340_;
v___y_3248_ = v___y_3341_;
v___y_3249_ = v___y_3343_;
v___y_3250_ = v___y_3342_;
v___y_3251_ = v___y_3344_;
v___y_3252_ = v___y_3345_;
v___y_3253_ = v___y_3346_;
v___y_3254_ = v___y_3347_;
v___y_3255_ = v___y_3348_;
v___y_3256_ = v___y_3349_;
v___y_3257_ = v___y_3350_;
v___y_3258_ = v___y_3351_;
v___y_3259_ = v___y_3352_;
v___y_3260_ = v___y_3353_;
goto v___jp_3222_;
}
}
v___jp_3362_:
{
lean_object* v___x_3381_; lean_object* v___x_3382_; lean_object* v___x_3383_; lean_object* v___x_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; lean_object* v___x_3388_; lean_object* v___x_3389_; lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; lean_object* v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___x_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; lean_object* v___x_3408_; lean_object* v___x_3409_; lean_object* v___x_3410_; lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; lean_object* v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___x_3419_; lean_object* v___x_3420_; lean_object* v___x_3421_; lean_object* v___x_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; lean_object* v___x_3428_; lean_object* v___x_3429_; lean_object* v___y_3430_; uint8_t v___y_3431_; 
v___x_3381_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__2));
lean_inc_n(v___y_3365_, 14);
v___x_3382_ = l_Lean_mkConst(v___x_3381_, v___y_3365_);
v___x_3383_ = l_Lean_mkAppB(v___x_3382_, v_base_3122_, v_natModuleInst_3123_);
v___x_3384_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__55));
v___x_3385_ = l_Lean_mkConst(v___x_3384_, v___y_3365_);
lean_inc_ref_n(v___x_3383_, 4);
lean_inc_ref_n(v_type_3121_, 14);
v___x_3386_ = l_Lean_mkAppB(v___x_3385_, v_type_3121_, v___x_3383_);
v___x_3387_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__58));
v___x_3388_ = l_Lean_mkConst(v___x_3387_, v___y_3365_);
lean_inc_ref_n(v___x_3386_, 2);
v___x_3389_ = l_Lean_mkAppB(v___x_3388_, v_type_3121_, v___x_3386_);
v___x_3390_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__3));
v___x_3391_ = l_Lean_mkConst(v___x_3390_, v___y_3365_);
lean_inc_ref(v___x_3389_);
v___x_3392_ = l_Lean_mkAppB(v___x_3391_, v_type_3121_, v___x_3389_);
v___x_3393_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__13));
v___x_3394_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__5));
v___x_3395_ = l_Lean_mkConst(v___x_3394_, v___y_3365_);
lean_inc_ref(v___x_3392_);
v___x_3396_ = l_Lean_mkAppB(v___x_3395_, v_type_3121_, v___x_3392_);
v___x_3397_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__34));
v___x_3398_ = l_Lean_mkConst(v___x_3397_, v___y_3365_);
v___x_3399_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__6));
v___x_3400_ = l_Lean_mkConst(v___x_3399_, v___y_3365_);
v___x_3401_ = l_Lean_mkAppB(v___x_3400_, v_type_3121_, v___x_3389_);
v___x_3402_ = l_Lean_mkAppB(v___x_3398_, v_type_3121_, v___x_3401_);
v___x_3403_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__37));
v___x_3404_ = l_Lean_mkConst(v___x_3403_, v___y_3365_);
v___x_3405_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__7));
v___x_3406_ = l_Lean_mkConst(v___x_3405_, v___y_3365_);
v___x_3407_ = l_Lean_mkAppB(v___x_3406_, v_type_3121_, v___x_3386_);
v___x_3408_ = l_Lean_mkAppB(v___x_3404_, v_type_3121_, v___x_3407_);
v___x_3409_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__8));
v___x_3410_ = l_Lean_mkConst(v___x_3409_, v___y_3365_);
v___x_3411_ = l_Lean_mkAppB(v___x_3410_, v_type_3121_, v___x_3386_);
v___x_3412_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__41));
v___x_3413_ = lean_unsigned_to_nat(0u);
v___x_3414_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2);
v___x_3415_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3415_, 0, v___x_3414_);
lean_ctor_set(v___x_3415_, 1, v___y_3365_);
v___x_3416_ = l_Lean_mkConst(v___x_3412_, v___x_3415_);
v___x_3417_ = l_Lean_Int_mkType;
v___x_3418_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__9));
v___x_3419_ = l_Lean_mkConst(v___x_3418_, v___y_3365_);
v___x_3420_ = l_Lean_mkAppB(v___x_3419_, v_type_3121_, v___x_3383_);
lean_inc_ref(v___x_3416_);
v___x_3421_ = l_Lean_mkApp3(v___x_3416_, v___x_3417_, v_type_3121_, v___x_3420_);
v___x_3422_ = l_Lean_Nat_mkType;
v___x_3423_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__10));
v___x_3424_ = l_Lean_mkConst(v___x_3423_, v___y_3365_);
v___x_3425_ = l_Lean_mkAppB(v___x_3424_, v_type_3121_, v___x_3383_);
v___x_3426_ = l_Lean_mkApp3(v___x_3416_, v___x_3422_, v_type_3121_, v___x_3425_);
v___x_3427_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkIntModuleInst_x3f___redArg___closed__3));
v___x_3428_ = l_Lean_mkConst(v___x_3427_, v___y_3365_);
v___x_3429_ = l_Lean_Expr_app___override(v___x_3428_, v_type_3121_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_3429_, v___x_3383_, v___y_3376_);
v___y_3430_ = _res.v0;
v___y_3431_ = _res.v1;
}
if (v___y_3431_ == 0)
{
lean_object* v___x_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; lean_object* v___y_3435_; uint8_t v___y_3436_; 
lean_dec(v___y_3430_);
v___x_3432_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__14));
lean_inc(v___y_3365_);
v___x_3433_ = l_Lean_mkConst(v___x_3432_, v___y_3365_);
lean_inc_ref(v_type_3121_);
v___x_3434_ = l_Lean_Expr_app___override(v___x_3433_, v_type_3121_);
lean_inc_ref(v___x_3392_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_3434_, v___x_3392_, v___y_3376_);
v___y_3435_ = _res.v0;
v___y_3436_ = _res.v1;
}
if (v___y_3436_ == 0)
{
lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___y_3442_; uint8_t v___y_3443_; 
lean_dec(v___y_3435_);
v___x_3437_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__17));
v___x_3438_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__18));
lean_inc(v___y_3365_);
v___x_3439_ = l_Lean_mkConst(v___x_3438_, v___y_3365_);
v___x_3440_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__19, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__19_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__19);
lean_inc_ref(v_type_3121_);
v___x_3441_ = l_Lean_mkAppB(v___x_3439_, v_type_3121_, v___x_3440_);
lean_inc_ref(v___x_3396_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_3441_, v___x_3396_, v___y_3376_);
v___y_3442_ = _res.v0;
v___y_3443_ = _res.v1;
}
if (v___y_3443_ == 0)
{
lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___y_3450_; uint8_t v___y_3451_; 
lean_dec(v___y_3442_);
v___x_3444_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__61));
v___x_3445_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__62));
lean_inc(v___y_3365_);
lean_inc_n(v_val_3137_, 2);
v___x_3446_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3446_, 0, v_val_3137_);
lean_ctor_set(v___x_3446_, 1, v___y_3365_);
lean_inc_ref(v___x_3446_);
v___x_3447_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3447_, 0, v_val_3137_);
lean_ctor_set(v___x_3447_, 1, v___x_3446_);
lean_inc_ref(v___x_3447_);
v___x_3448_ = l_Lean_mkConst(v___x_3445_, v___x_3447_);
lean_inc_ref_n(v_type_3121_, 3);
v___x_3449_ = l_Lean_mkApp3(v___x_3448_, v_type_3121_, v_type_3121_, v_type_3121_);
lean_inc_ref(v___x_3402_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_3449_, v___x_3402_, v___y_3376_);
v___y_3450_ = _res.v0;
v___y_3451_ = _res.v1;
}
if (v___y_3451_ == 0)
{
lean_object* v___x_3452_; lean_object* v___x_3453_; lean_object* v___x_3454_; lean_object* v___x_3455_; lean_object* v___y_3456_; uint8_t v___y_3457_; 
lean_dec(v___y_3450_);
v___x_3452_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__22));
v___x_3453_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__23));
lean_inc_ref(v___x_3447_);
v___x_3454_ = l_Lean_mkConst(v___x_3453_, v___x_3447_);
lean_inc_ref_n(v_type_3121_, 3);
v___x_3455_ = l_Lean_mkApp3(v___x_3454_, v_type_3121_, v_type_3121_, v_type_3121_);
lean_inc_ref(v___x_3408_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_3455_, v___x_3408_, v___y_3376_);
v___y_3456_ = _res.v0;
v___y_3457_ = _res.v1;
}
if (v___y_3457_ == 0)
{
lean_object* v___x_3458_; lean_object* v___x_3459_; lean_object* v___x_3460_; lean_object* v___x_3461_; lean_object* v___y_3462_; uint8_t v___y_3463_; 
lean_dec(v___y_3456_);
v___x_3458_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__26));
v___x_3459_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__27));
lean_inc(v___y_3365_);
v___x_3460_ = l_Lean_mkConst(v___x_3459_, v___y_3365_);
lean_inc_ref(v_type_3121_);
v___x_3461_ = l_Lean_Expr_app___override(v___x_3460_, v_type_3121_);
lean_inc_ref(v___x_3411_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_3461_, v___x_3411_, v___y_3376_);
v___y_3462_ = _res.v0;
v___y_3463_ = _res.v1;
}
if (v___y_3463_ == 0)
{
lean_object* v___x_3464_; lean_object* v___x_3465_; lean_object* v___x_3466_; lean_object* v___x_3467_; lean_object* v___x_3468_; lean_object* v___y_3469_; uint8_t v___y_3470_; 
lean_dec(v___y_3462_);
v___x_3464_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__0));
v___x_3465_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__1));
v___x_3466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3466_, 0, v___x_3414_);
lean_ctor_set(v___x_3466_, 1, v___x_3446_);
lean_inc_ref(v___x_3466_);
v___x_3467_ = l_Lean_mkConst(v___x_3465_, v___x_3466_);
lean_inc_ref_n(v_type_3121_, 2);
lean_inc_ref(v___x_3467_);
v___x_3468_ = l_Lean_mkApp3(v___x_3467_, v___x_3417_, v_type_3121_, v_type_3121_);
lean_inc_ref(v___x_3421_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_3468_, v___x_3421_, v___y_3376_);
v___y_3469_ = _res.v0;
v___y_3470_ = _res.v1;
}
if (v___y_3470_ == 0)
{
lean_object* v___x_3471_; lean_object* v___y_3472_; uint8_t v___y_3473_; 
lean_dec(v___y_3469_);
lean_inc_ref_n(v_type_3121_, 2);
v___x_3471_ = l_Lean_mkApp3(v___x_3467_, v___x_3422_, v_type_3121_, v_type_3121_);
lean_inc_ref(v___x_3426_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_3471_, v___x_3426_, v___y_3376_);
v___y_3472_ = _res.v0;
v___y_3473_ = _res.v1;
}
if (v___y_3473_ == 0)
{
lean_dec(v___y_3472_);
if (lean_obj_tag(v___y_3363_) == 1)
{
lean_object* v_val_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___y_3477_; uint8_t v___y_3478_; 
v_val_3474_ = lean_ctor_get(v___y_3363_, 0);
lean_inc(v___y_3365_);
v___x_3475_ = l_Lean_mkConst(v___x_3361_, v___y_3365_);
lean_inc_ref(v_type_3121_);
v___x_3476_ = l_Lean_Expr_app___override(v___x_3475_, v_type_3121_);
lean_inc(v_val_3474_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_registerInstance___redArg(v___x_3476_, v_val_3474_, v___y_3376_);
v___y_3477_ = _res.v0;
v___y_3478_ = _res.v1;
}
if (v___y_3478_ == 0)
{
lean_dec(v___y_3477_);
v___y_3316_ = v___y_3364_;
v___y_3317_ = v___x_3408_;
v___y_3318_ = v___x_3402_;
v___y_3319_ = v___y_3367_;
v___y_3320_ = v___x_3392_;
v___y_3321_ = v___y_3369_;
v___y_3322_ = v___x_3458_;
v___y_3323_ = v___y_3365_;
v___y_3324_ = v___x_3393_;
v___y_3325_ = v___x_3413_;
v___y_3326_ = v___y_3368_;
v___y_3327_ = v___x_3464_;
v___y_3328_ = v___x_3437_;
v___y_3329_ = v___y_3366_;
v___y_3330_ = v___x_3444_;
v___y_3331_ = v___x_3421_;
v___y_3332_ = v_noNatDivInstQ_x3f_3370_;
v___y_3333_ = v___x_3452_;
v___y_3334_ = v___x_3411_;
v___y_3335_ = v___x_3447_;
v___y_3336_ = v___x_3440_;
v___y_3337_ = v___y_3363_;
v___y_3338_ = v___x_3426_;
v___y_3339_ = v___x_3466_;
v___y_3340_ = v___x_3383_;
v___y_3341_ = v___x_3396_;
v___y_3342_ = v___x_3422_;
v___y_3343_ = v___x_3417_;
v___y_3344_ = v___y_3371_;
v___y_3345_ = v___y_3372_;
v___y_3346_ = v___y_3373_;
v___y_3347_ = v___y_3374_;
v___y_3348_ = v___y_3375_;
v___y_3349_ = v___y_3376_;
v___y_3350_ = v___y_3377_;
v___y_3351_ = v___y_3378_;
v___y_3352_ = v___y_3379_;
v___y_3353_ = v___y_3380_;
goto v___jp_3315_;
}
else
{
uint8_t v_tag_3479_; 
lean_dec_ref_known(v___y_3363_, 1);
lean_dec_ref_known(v___x_3466_, 2);
lean_dec_ref_known(v___x_3447_, 2);
lean_dec_ref(v___x_3426_);
lean_dec_ref(v___x_3421_);
lean_dec_ref(v___x_3411_);
lean_dec_ref(v___x_3408_);
lean_dec_ref(v___x_3402_);
lean_dec_ref(v___x_3396_);
lean_dec_ref(v___x_3392_);
lean_dec_ref(v___x_3383_);
lean_dec(v_noNatDivInstQ_x3f_3370_);
lean_dec(v___y_3369_);
lean_dec(v___y_3368_);
lean_dec(v___y_3367_);
lean_dec(v___y_3366_);
lean_dec(v___y_3365_);
lean_dec(v___y_3364_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3479_ = 1;
struct lean_results_1 _res = {v___y_3477_, v_tag_3479_};
return _res;
}
}
else
{
v___y_3316_ = v___y_3364_;
v___y_3317_ = v___x_3408_;
v___y_3318_ = v___x_3402_;
v___y_3319_ = v___y_3367_;
v___y_3320_ = v___x_3392_;
v___y_3321_ = v___y_3369_;
v___y_3322_ = v___x_3458_;
v___y_3323_ = v___y_3365_;
v___y_3324_ = v___x_3393_;
v___y_3325_ = v___x_3413_;
v___y_3326_ = v___y_3368_;
v___y_3327_ = v___x_3464_;
v___y_3328_ = v___x_3437_;
v___y_3329_ = v___y_3366_;
v___y_3330_ = v___x_3444_;
v___y_3331_ = v___x_3421_;
v___y_3332_ = v_noNatDivInstQ_x3f_3370_;
v___y_3333_ = v___x_3452_;
v___y_3334_ = v___x_3411_;
v___y_3335_ = v___x_3447_;
v___y_3336_ = v___x_3440_;
v___y_3337_ = v___y_3363_;
v___y_3338_ = v___x_3426_;
v___y_3339_ = v___x_3466_;
v___y_3340_ = v___x_3383_;
v___y_3341_ = v___x_3396_;
v___y_3342_ = v___x_3422_;
v___y_3343_ = v___x_3417_;
v___y_3344_ = v___y_3371_;
v___y_3345_ = v___y_3372_;
v___y_3346_ = v___y_3373_;
v___y_3347_ = v___y_3374_;
v___y_3348_ = v___y_3375_;
v___y_3349_ = v___y_3376_;
v___y_3350_ = v___y_3377_;
v___y_3351_ = v___y_3378_;
v___y_3352_ = v___y_3379_;
v___y_3353_ = v___y_3380_;
goto v___jp_3315_;
}
}
else
{
uint8_t v_tag_3480_; 
lean_dec_ref_known(v___x_3466_, 2);
lean_dec_ref_known(v___x_3447_, 2);
lean_dec_ref(v___x_3426_);
lean_dec_ref(v___x_3421_);
lean_dec_ref(v___x_3411_);
lean_dec_ref(v___x_3408_);
lean_dec_ref(v___x_3402_);
lean_dec_ref(v___x_3396_);
lean_dec_ref(v___x_3392_);
lean_dec_ref(v___x_3383_);
lean_dec(v_noNatDivInstQ_x3f_3370_);
lean_dec(v___y_3369_);
lean_dec(v___y_3368_);
lean_dec(v___y_3367_);
lean_dec(v___y_3366_);
lean_dec(v___y_3365_);
lean_dec(v___y_3364_);
lean_dec(v___y_3363_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3480_ = 1;
struct lean_results_1 _res = {v___y_3472_, v_tag_3480_};
return _res;
}
}
else
{
uint8_t v_tag_3481_; 
lean_dec_ref(v___x_3467_);
lean_dec_ref_known(v___x_3466_, 2);
lean_dec_ref_known(v___x_3447_, 2);
lean_dec_ref(v___x_3426_);
lean_dec_ref(v___x_3421_);
lean_dec_ref(v___x_3411_);
lean_dec_ref(v___x_3408_);
lean_dec_ref(v___x_3402_);
lean_dec_ref(v___x_3396_);
lean_dec_ref(v___x_3392_);
lean_dec_ref(v___x_3383_);
lean_dec(v_noNatDivInstQ_x3f_3370_);
lean_dec(v___y_3369_);
lean_dec(v___y_3368_);
lean_dec(v___y_3367_);
lean_dec(v___y_3366_);
lean_dec(v___y_3365_);
lean_dec(v___y_3364_);
lean_dec(v___y_3363_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3481_ = 1;
struct lean_results_1 _res = {v___y_3469_, v_tag_3481_};
return _res;
}
}
else
{
uint8_t v_tag_3482_; 
lean_dec_ref_known(v___x_3447_, 2);
lean_dec_ref_known(v___x_3446_, 2);
lean_dec_ref(v___x_3426_);
lean_dec_ref(v___x_3421_);
lean_dec_ref(v___x_3411_);
lean_dec_ref(v___x_3408_);
lean_dec_ref(v___x_3402_);
lean_dec_ref(v___x_3396_);
lean_dec_ref(v___x_3392_);
lean_dec_ref(v___x_3383_);
lean_dec(v_noNatDivInstQ_x3f_3370_);
lean_dec(v___y_3369_);
lean_dec(v___y_3368_);
lean_dec(v___y_3367_);
lean_dec(v___y_3366_);
lean_dec(v___y_3365_);
lean_dec(v___y_3364_);
lean_dec(v___y_3363_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3482_ = 1;
struct lean_results_1 _res = {v___y_3462_, v_tag_3482_};
return _res;
}
}
else
{
uint8_t v_tag_3483_; 
lean_dec_ref_known(v___x_3447_, 2);
lean_dec_ref_known(v___x_3446_, 2);
lean_dec_ref(v___x_3426_);
lean_dec_ref(v___x_3421_);
lean_dec_ref(v___x_3411_);
lean_dec_ref(v___x_3408_);
lean_dec_ref(v___x_3402_);
lean_dec_ref(v___x_3396_);
lean_dec_ref(v___x_3392_);
lean_dec_ref(v___x_3383_);
lean_dec(v_noNatDivInstQ_x3f_3370_);
lean_dec(v___y_3369_);
lean_dec(v___y_3368_);
lean_dec(v___y_3367_);
lean_dec(v___y_3366_);
lean_dec(v___y_3365_);
lean_dec(v___y_3364_);
lean_dec(v___y_3363_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3483_ = 1;
struct lean_results_1 _res = {v___y_3456_, v_tag_3483_};
return _res;
}
}
else
{
uint8_t v_tag_3484_; 
lean_dec_ref_known(v___x_3447_, 2);
lean_dec_ref_known(v___x_3446_, 2);
lean_dec_ref(v___x_3426_);
lean_dec_ref(v___x_3421_);
lean_dec_ref(v___x_3411_);
lean_dec_ref(v___x_3408_);
lean_dec_ref(v___x_3402_);
lean_dec_ref(v___x_3396_);
lean_dec_ref(v___x_3392_);
lean_dec_ref(v___x_3383_);
lean_dec(v_noNatDivInstQ_x3f_3370_);
lean_dec(v___y_3369_);
lean_dec(v___y_3368_);
lean_dec(v___y_3367_);
lean_dec(v___y_3366_);
lean_dec(v___y_3365_);
lean_dec(v___y_3364_);
lean_dec(v___y_3363_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3484_ = 1;
struct lean_results_1 _res = {v___y_3450_, v_tag_3484_};
return _res;
}
}
else
{
uint8_t v_tag_3485_; 
lean_dec_ref(v___x_3426_);
lean_dec_ref(v___x_3421_);
lean_dec_ref(v___x_3411_);
lean_dec_ref(v___x_3408_);
lean_dec_ref(v___x_3402_);
lean_dec_ref(v___x_3396_);
lean_dec_ref(v___x_3392_);
lean_dec_ref(v___x_3383_);
lean_dec(v_noNatDivInstQ_x3f_3370_);
lean_dec(v___y_3369_);
lean_dec(v___y_3368_);
lean_dec(v___y_3367_);
lean_dec(v___y_3366_);
lean_dec(v___y_3365_);
lean_dec(v___y_3364_);
lean_dec(v___y_3363_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3485_ = 1;
struct lean_results_1 _res = {v___y_3442_, v_tag_3485_};
return _res;
}
}
else
{
uint8_t v_tag_3486_; 
lean_dec_ref(v___x_3426_);
lean_dec_ref(v___x_3421_);
lean_dec_ref(v___x_3411_);
lean_dec_ref(v___x_3408_);
lean_dec_ref(v___x_3402_);
lean_dec_ref(v___x_3396_);
lean_dec_ref(v___x_3392_);
lean_dec_ref(v___x_3383_);
lean_dec(v_noNatDivInstQ_x3f_3370_);
lean_dec(v___y_3369_);
lean_dec(v___y_3368_);
lean_dec(v___y_3367_);
lean_dec(v___y_3366_);
lean_dec(v___y_3365_);
lean_dec(v___y_3364_);
lean_dec(v___y_3363_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3486_ = 1;
struct lean_results_1 _res = {v___y_3435_, v_tag_3486_};
return _res;
}
}
else
{
uint8_t v_tag_3487_; 
lean_dec_ref(v___x_3426_);
lean_dec_ref(v___x_3421_);
lean_dec_ref(v___x_3411_);
lean_dec_ref(v___x_3408_);
lean_dec_ref(v___x_3402_);
lean_dec_ref(v___x_3396_);
lean_dec_ref(v___x_3392_);
lean_dec_ref(v___x_3383_);
lean_dec(v_noNatDivInstQ_x3f_3370_);
lean_dec(v___y_3369_);
lean_dec(v___y_3368_);
lean_dec(v___y_3367_);
lean_dec(v___y_3366_);
lean_dec(v___y_3365_);
lean_dec(v___y_3364_);
lean_dec(v___y_3363_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_type_3121_);
v_tag_3487_ = 1;
struct lean_results_1 _res = {v___y_3430_, v_tag_3487_};
return _res;
}
}
v___jp_3488_:
{
lean_object* v___x_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; lean_object* v___x_3509_; lean_object* v___y_3510_; uint8_t v___y_3511_; 
v___x_3505_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__12));
v___x_3506_ = lean_box(0);
lean_inc(v_val_3137_);
v___x_3507_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3507_, 0, v_val_3137_);
lean_ctor_set(v___x_3507_, 1, v___x_3506_);
lean_inc_ref(v___x_3507_);
v___x_3508_ = l_Lean_mkConst(v___x_3505_, v___x_3507_);
lean_inc_ref(v_base_3122_);
v___x_3509_ = l_Lean_Expr_app___override(v___x_3508_, v_base_3122_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_3509_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_);
v___y_3510_ = _res.v0;
v___y_3511_ = _res.v1;
}
if (v___y_3511_ == 0)
{
if (lean_obj_tag(v___y_3510_) == 1)
{
lean_object* v_val_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; lean_object* v___y_3516_; uint8_t v___y_3517_; 
v_val_3512_ = lean_ctor_get(v___y_3510_, 0);
lean_inc(v_val_3512_);
lean_dec_ref_known(v___y_3510_, 1);
v___x_3513_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__14));
lean_inc_ref(v___x_3507_);
v___x_3514_ = l_Lean_mkConst(v___x_3513_, v___x_3507_);
lean_inc_ref(v_base_3122_);
v___x_3515_ = l_Lean_mkAppB(v___x_3514_, v_base_3122_, v_val_3512_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_3515_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_);
v___y_3516_ = _res.v0;
v___y_3517_ = _res.v1;
}
if (v___y_3517_ == 0)
{
if (lean_obj_tag(v___y_3516_) == 1)
{
lean_object* v_val_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; lean_object* v___y_3522_; uint8_t v___y_3523_; 
v_val_3518_ = lean_ctor_get(v___y_3516_, 0);
lean_inc(v_val_3518_);
lean_dec_ref_known(v___y_3516_, 1);
v___x_3519_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__3));
lean_inc_ref(v___x_3507_);
v___x_3520_ = l_Lean_mkConst(v___x_3519_, v___x_3507_);
lean_inc_ref(v_natModuleInst_3123_);
lean_inc_ref(v_base_3122_);
v___x_3521_ = l_Lean_mkAppB(v___x_3520_, v_base_3122_, v_natModuleInst_3123_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_3521_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_);
v___y_3522_ = _res.v0;
v___y_3523_ = _res.v1;
}
if (v___y_3523_ == 0)
{
if (lean_obj_tag(v___y_3522_) == 1)
{
lean_object* v_val_3524_; lean_object* v___x_3526_; uint8_t v_isShared_3527_; uint8_t v_isSharedCheck_3534_; 
v_val_3524_ = lean_ctor_get(v___y_3522_, 0);
v_isSharedCheck_3534_ = !lean_is_exclusive(v___y_3522_);
if (v_isSharedCheck_3534_ == 0)
{
v___x_3526_ = v___y_3522_;
v_isShared_3527_ = v_isSharedCheck_3534_;
goto v_resetjp_3525_;
}
else
{
lean_inc(v_val_3524_);
lean_dec(v___y_3522_);
v___x_3526_ = lean_box(0);
v_isShared_3527_ = v_isSharedCheck_3534_;
goto v_resetjp_3525_;
}
v_resetjp_3525_:
{
lean_object* v___x_3528_; lean_object* v___x_3529_; lean_object* v___x_3530_; lean_object* v___x_3532_; 
v___x_3528_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__16));
lean_inc_ref(v___x_3507_);
v___x_3529_ = l_Lean_mkConst(v___x_3528_, v___x_3507_);
lean_inc_ref(v_natModuleInst_3123_);
lean_inc_ref(v_base_3122_);
v___x_3530_ = l_Lean_mkApp4(v___x_3529_, v_base_3122_, v_natModuleInst_3123_, v_val_3518_, v_val_3524_);
if (v_isShared_3527_ == 0)
{
lean_ctor_set(v___x_3526_, 0, v___x_3530_);
v___x_3532_ = v___x_3526_;
goto v_reusejp_3531_;
}
else
{
lean_object* v_reuseFailAlloc_3533_; 
v_reuseFailAlloc_3533_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3533_, 0, v___x_3530_);
v___x_3532_ = v_reuseFailAlloc_3533_;
goto v_reusejp_3531_;
}
v_reusejp_3531_:
{
v___y_3363_ = v___y_3490_;
v___y_3364_ = v___y_3489_;
v___y_3365_ = v___x_3507_;
v___y_3366_ = v___y_3491_;
v___y_3367_ = v_isLinearInstQ_x3f_3494_;
v___y_3368_ = v___y_3493_;
v___y_3369_ = v___y_3492_;
v_noNatDivInstQ_x3f_3370_ = v___x_3532_;
v___y_3371_ = v___y_3495_;
v___y_3372_ = v___y_3496_;
v___y_3373_ = v___y_3497_;
v___y_3374_ = v___y_3498_;
v___y_3375_ = v___y_3499_;
v___y_3376_ = v___y_3500_;
v___y_3377_ = v___y_3501_;
v___y_3378_ = v___y_3502_;
v___y_3379_ = v___y_3503_;
v___y_3380_ = v___y_3504_;
goto v___jp_3362_;
}
}
}
else
{
lean_object* v___x_3535_; 
lean_dec(v___y_3522_);
lean_dec(v_val_3518_);
v___x_3535_ = lean_box(0);
v___y_3363_ = v___y_3490_;
v___y_3364_ = v___y_3489_;
v___y_3365_ = v___x_3507_;
v___y_3366_ = v___y_3491_;
v___y_3367_ = v_isLinearInstQ_x3f_3494_;
v___y_3368_ = v___y_3493_;
v___y_3369_ = v___y_3492_;
v_noNatDivInstQ_x3f_3370_ = v___x_3535_;
v___y_3371_ = v___y_3495_;
v___y_3372_ = v___y_3496_;
v___y_3373_ = v___y_3497_;
v___y_3374_ = v___y_3498_;
v___y_3375_ = v___y_3499_;
v___y_3376_ = v___y_3500_;
v___y_3377_ = v___y_3501_;
v___y_3378_ = v___y_3502_;
v___y_3379_ = v___y_3503_;
v___y_3380_ = v___y_3504_;
goto v___jp_3362_;
}
}
else
{
uint8_t v_tag_3536_; 
lean_dec(v_val_3518_);
lean_dec_ref_known(v___x_3507_, 2);
lean_dec(v_isLinearInstQ_x3f_3494_);
lean_dec(v___y_3493_);
lean_dec(v___y_3492_);
lean_dec(v___y_3491_);
lean_dec(v___y_3490_);
lean_dec(v___y_3489_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_natModuleInst_3123_);
lean_dec_ref(v_base_3122_);
lean_dec_ref(v_type_3121_);
v_tag_3536_ = 1;
struct lean_results_1 _res = {v___y_3522_, v_tag_3536_};
return _res;
}
}
else
{
lean_object* v___x_3537_; 
lean_dec(v___y_3516_);
v___x_3537_ = lean_box(0);
v___y_3363_ = v___y_3490_;
v___y_3364_ = v___y_3489_;
v___y_3365_ = v___x_3507_;
v___y_3366_ = v___y_3491_;
v___y_3367_ = v_isLinearInstQ_x3f_3494_;
v___y_3368_ = v___y_3493_;
v___y_3369_ = v___y_3492_;
v_noNatDivInstQ_x3f_3370_ = v___x_3537_;
v___y_3371_ = v___y_3495_;
v___y_3372_ = v___y_3496_;
v___y_3373_ = v___y_3497_;
v___y_3374_ = v___y_3498_;
v___y_3375_ = v___y_3499_;
v___y_3376_ = v___y_3500_;
v___y_3377_ = v___y_3501_;
v___y_3378_ = v___y_3502_;
v___y_3379_ = v___y_3503_;
v___y_3380_ = v___y_3504_;
goto v___jp_3362_;
}
}
else
{
uint8_t v_tag_3538_; 
lean_dec_ref_known(v___x_3507_, 2);
lean_dec(v_isLinearInstQ_x3f_3494_);
lean_dec(v___y_3493_);
lean_dec(v___y_3492_);
lean_dec(v___y_3491_);
lean_dec(v___y_3490_);
lean_dec(v___y_3489_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_natModuleInst_3123_);
lean_dec_ref(v_base_3122_);
lean_dec_ref(v_type_3121_);
v_tag_3538_ = 1;
struct lean_results_1 _res = {v___y_3516_, v_tag_3538_};
return _res;
}
}
else
{
lean_object* v___x_3539_; 
lean_dec(v___y_3510_);
v___x_3539_ = lean_box(0);
v___y_3363_ = v___y_3490_;
v___y_3364_ = v___y_3489_;
v___y_3365_ = v___x_3507_;
v___y_3366_ = v___y_3491_;
v___y_3367_ = v_isLinearInstQ_x3f_3494_;
v___y_3368_ = v___y_3493_;
v___y_3369_ = v___y_3492_;
v_noNatDivInstQ_x3f_3370_ = v___x_3539_;
v___y_3371_ = v___y_3495_;
v___y_3372_ = v___y_3496_;
v___y_3373_ = v___y_3497_;
v___y_3374_ = v___y_3498_;
v___y_3375_ = v___y_3499_;
v___y_3376_ = v___y_3500_;
v___y_3377_ = v___y_3501_;
v___y_3378_ = v___y_3502_;
v___y_3379_ = v___y_3503_;
v___y_3380_ = v___y_3504_;
goto v___jp_3362_;
}
}
else
{
uint8_t v_tag_3540_; 
lean_dec_ref_known(v___x_3507_, 2);
lean_dec(v_isLinearInstQ_x3f_3494_);
lean_dec(v___y_3493_);
lean_dec(v___y_3492_);
lean_dec(v___y_3491_);
lean_dec(v___y_3490_);
lean_dec(v___y_3489_);
lean_del_object(v___x_3139_);
lean_dec(v_val_3137_);
lean_dec_ref(v_natModuleInst_3123_);
lean_dec_ref(v_base_3122_);
lean_dec_ref(v_type_3121_);
v_tag_3540_ = 1;
struct lean_results_1 _res = {v___y_3510_, v_tag_3540_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3666_; uint8_t v_tag_3667_; 
lean_dec(v___y_3135_);
lean_dec_ref(v_natModuleInst_3123_);
lean_dec_ref(v_base_3122_);
lean_dec_ref(v_type_3121_);
v___x_3666_ = lean_box(0);
v_tag_3667_ = 0;
struct lean_results_1 _res = {v___x_3666_, v_tag_3667_};
return _res;
}
}
else
{
uint8_t v_tag_3668_; 
lean_dec_ref(v_natModuleInst_3123_);
lean_dec_ref(v_base_3122_);
lean_dec_ref(v_type_3121_);
v_tag_3668_ = 1;
struct lean_results_1 _res = {v___y_3135_, v_tag_3668_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___boxed(lean_object* v_type_3669_, lean_object* v_base_3670_, lean_object* v_natModuleInst_3671_, lean_object* v_a_3672_, lean_object* v_a_3673_, lean_object* v_a_3674_, lean_object* v_a_3675_, lean_object* v_a_3676_, lean_object* v_a_3677_, lean_object* v_a_3678_, lean_object* v_a_3679_, lean_object* v_a_3680_, lean_object* v_a_3681_, lean_object* v_a_3682_){
_start:
{
lean_object* v_res_3683_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f(v_type_3669_, v_base_3670_, v_natModuleInst_3671_, v_a_3672_, v_a_3673_, v_a_3674_, v_a_3675_, v_a_3676_, v_a_3677_, v_a_3678_, v_a_3679_, v_a_3680_, v_a_3681_);
v_res_3683_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3683_, 0, _res.v0);
}
lean_dec(v_a_3681_);
lean_dec_ref(v_a_3680_);
lean_dec(v_a_3679_);
lean_dec_ref(v_a_3678_);
lean_dec(v_a_3677_);
lean_dec_ref(v_a_3676_);
lean_dec(v_a_3675_);
lean_dec_ref(v_a_3674_);
lean_dec(v_a_3673_);
lean_dec(v_a_3672_);
return v_res_3683_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f(lean_object* v_type_3691_, lean_object* v_a_3692_, lean_object* v_a_3693_, lean_object* v_a_3694_, lean_object* v_a_3695_, lean_object* v_a_3696_, lean_object* v_a_3697_, lean_object* v_a_3698_, lean_object* v_a_3699_, lean_object* v_a_3700_, lean_object* v_a_3701_){
_start:
{
lean_object* v___x_3703_; lean_object* v___x_3704_; uint8_t v___x_3705_; 
v___x_3703_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__1));
v___x_3704_ = lean_unsigned_to_nat(2u);
v___x_3705_ = l_Lean_Expr_isAppOfArity(v_type_3691_, v___x_3703_, v___x_3704_);
if (v___x_3705_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f(v_type_3691_, v_a_3692_, v_a_3693_, v_a_3694_, v_a_3695_, v_a_3696_, v_a_3697_, v_a_3698_, v_a_3699_, v_a_3700_, v_a_3701_);
}
else
{
lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; 
v___x_3708_ = l_Lean_Expr_appFn_x21(v_type_3691_);
v___x_3709_ = l_Lean_Expr_appArg_x21(v___x_3708_);
lean_dec_ref(v___x_3708_);
v___x_3710_ = l_Lean_Expr_appArg_x21(v_type_3691_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f(v_type_3691_, v___x_3709_, v___x_3710_, v_a_3692_, v_a_3693_, v_a_3694_, v_a_3695_, v_a_3696_, v_a_3697_, v_a_3698_, v_a_3699_, v_a_3700_, v_a_3701_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___boxed(lean_object* v_type_3713_, lean_object* v_a_3714_, lean_object* v_a_3715_, lean_object* v_a_3716_, lean_object* v_a_3717_, lean_object* v_a_3718_, lean_object* v_a_3719_, lean_object* v_a_3720_, lean_object* v_a_3721_, lean_object* v_a_3722_, lean_object* v_a_3723_, lean_object* v_a_3724_){
_start:
{
lean_object* v_res_3725_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f(v_type_3713_, v_a_3714_, v_a_3715_, v_a_3716_, v_a_3717_, v_a_3718_, v_a_3719_, v_a_3720_, v_a_3721_, v_a_3722_, v_a_3723_);
v_res_3725_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3725_, 0, _res.v0);
}
lean_dec(v_a_3723_);
lean_dec_ref(v_a_3722_);
lean_dec(v_a_3721_);
lean_dec_ref(v_a_3720_);
lean_dec(v_a_3719_);
lean_dec_ref(v_a_3718_);
lean_dec(v_a_3717_);
lean_dec_ref(v_a_3716_);
lean_dec(v_a_3715_);
lean_dec(v_a_3714_);
return v_res_3725_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getStructId_x3f___lam__0(lean_object* v_type_3726_, lean_object* v_a_3727_, lean_object* v_s_3728_){
_start:
{
lean_object* v_structs_3729_; lean_object* v_typeIdOf_3730_; lean_object* v_exprToStructId_3731_; lean_object* v_exprToStructIdEntries_3732_; lean_object* v_forbiddenNatModules_3733_; lean_object* v_natStructs_3734_; lean_object* v_natTypeIdOf_3735_; lean_object* v_exprToNatStructId_3736_; lean_object* v___x_3738_; uint8_t v_isShared_3739_; uint8_t v_isSharedCheck_3744_; 
v_structs_3729_ = lean_ctor_get(v_s_3728_, 0);
v_typeIdOf_3730_ = lean_ctor_get(v_s_3728_, 1);
v_exprToStructId_3731_ = lean_ctor_get(v_s_3728_, 2);
v_exprToStructIdEntries_3732_ = lean_ctor_get(v_s_3728_, 3);
v_forbiddenNatModules_3733_ = lean_ctor_get(v_s_3728_, 4);
v_natStructs_3734_ = lean_ctor_get(v_s_3728_, 5);
v_natTypeIdOf_3735_ = lean_ctor_get(v_s_3728_, 6);
v_exprToNatStructId_3736_ = lean_ctor_get(v_s_3728_, 7);
v_isSharedCheck_3744_ = !lean_is_exclusive(v_s_3728_);
if (v_isSharedCheck_3744_ == 0)
{
v___x_3738_ = v_s_3728_;
v_isShared_3739_ = v_isSharedCheck_3744_;
goto v_resetjp_3737_;
}
else
{
lean_inc(v_exprToNatStructId_3736_);
lean_inc(v_natTypeIdOf_3735_);
lean_inc(v_natStructs_3734_);
lean_inc(v_forbiddenNatModules_3733_);
lean_inc(v_exprToStructIdEntries_3732_);
lean_inc(v_exprToStructId_3731_);
lean_inc(v_typeIdOf_3730_);
lean_inc(v_structs_3729_);
lean_dec(v_s_3728_);
v___x_3738_ = lean_box(0);
v_isShared_3739_ = v_isSharedCheck_3744_;
goto v_resetjp_3737_;
}
v_resetjp_3737_:
{
lean_object* v___x_3740_; lean_object* v___x_3742_; 
v___x_3740_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0___redArg(v_typeIdOf_3730_, v_type_3726_, v_a_3727_);
if (v_isShared_3739_ == 0)
{
lean_ctor_set(v___x_3738_, 1, v___x_3740_);
v___x_3742_ = v___x_3738_;
goto v_reusejp_3741_;
}
else
{
lean_object* v_reuseFailAlloc_3743_; 
v_reuseFailAlloc_3743_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_3743_, 0, v_structs_3729_);
lean_ctor_set(v_reuseFailAlloc_3743_, 1, v___x_3740_);
lean_ctor_set(v_reuseFailAlloc_3743_, 2, v_exprToStructId_3731_);
lean_ctor_set(v_reuseFailAlloc_3743_, 3, v_exprToStructIdEntries_3732_);
lean_ctor_set(v_reuseFailAlloc_3743_, 4, v_forbiddenNatModules_3733_);
lean_ctor_set(v_reuseFailAlloc_3743_, 5, v_natStructs_3734_);
lean_ctor_set(v_reuseFailAlloc_3743_, 6, v_natTypeIdOf_3735_);
lean_ctor_set(v_reuseFailAlloc_3743_, 7, v_exprToNatStructId_3736_);
v___x_3742_ = v_reuseFailAlloc_3743_;
goto v_reusejp_3741_;
}
v_reusejp_3741_:
{
return v___x_3742_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_3745_, lean_object* v_vals_3746_, lean_object* v_k_3747_, lean_object* v_miss_3748_, size_t v_i_3749_){
_start:
{
size_t v___x_3750_; uint8_t v___x_3751_; 
v___x_3750_ = lean_array_size(v_keys_3745_);
v___x_3751_ = lean_usize_dec_lt(v_i_3749_, v___x_3750_);
if (v___x_3751_ == 0)
{
lean_inc(v_miss_3748_);
return v_miss_3748_;
}
else
{
lean_object* v_key_3752_; size_t v___x_3753_; size_t v___x_3754_; uint8_t v___x_3755_; 
v_key_3752_ = lean_array_uget_borrowed(v_keys_3745_, v_i_3749_);
v___x_3753_ = lean_ptr_addr(v_k_3747_);
v___x_3754_ = lean_ptr_addr(v_key_3752_);
v___x_3755_ = lean_usize_dec_eq(v___x_3753_, v___x_3754_);
if (v___x_3755_ == 0)
{
size_t v___x_3756_; size_t v___x_3757_; 
v___x_3756_ = ((size_t)1ULL);
v___x_3757_ = lean_usize_add(v_i_3749_, v___x_3756_);
v_i_3749_ = v___x_3757_;
goto _start;
}
else
{
lean_object* v___x_3759_; lean_object* v___x_3760_; 
v___x_3759_ = lean_array_uget_borrowed(v_vals_3746_, v_i_3749_);
lean_inc(v___x_3759_);
v___x_3760_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3760_, 0, v___x_3759_);
return v___x_3760_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_3761_, lean_object* v_vals_3762_, lean_object* v_k_3763_, lean_object* v_miss_3764_, lean_object* v_i_3765_){
_start:
{
size_t v_i_boxed_3766_; lean_object* v_res_3767_; 
v_i_boxed_3766_ = lean_unbox_usize(v_i_3765_);
lean_dec(v_i_3765_);
v_res_3767_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_3761_, v_vals_3762_, v_k_3763_, v_miss_3764_, v_i_boxed_3766_);
lean_dec(v_miss_3764_);
lean_dec_ref(v_k_3763_);
lean_dec_ref(v_vals_3762_);
lean_dec_ref(v_keys_3761_);
return v_res_3767_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0___redArg(lean_object* v_x_3768_, size_t v_x_3769_, lean_object* v_x_3770_){
_start:
{
if (lean_ptr_tag(v_x_3768_) == 0)
{
lean_object* v_es_3771_; lean_object* v___x_3772_; size_t v___x_3773_; size_t v___x_3774_; lean_object* v_j_3775_; lean_object* v___x_3776_; 
v_es_3771_ = lean_ctor_get(v_x_3768_, 0);
v___x_3772_ = lean_box(2);
v___x_3773_ = ((size_t)31ULL);
v___x_3774_ = lean_usize_land(v_x_3769_, v___x_3773_);
v_j_3775_ = lean_usize_to_nat(v___x_3774_);
v___x_3776_ = lean_array_get_borrowed(v___x_3772_, v_es_3771_, v_j_3775_);
lean_dec(v_j_3775_);
switch(lean_obj_tag(v___x_3776_))
{
case 0:
{
lean_object* v_key_3777_; lean_object* v_val_3778_; size_t v___x_3779_; size_t v___x_3780_; uint8_t v___x_3781_; 
v_key_3777_ = lean_ctor_get(v___x_3776_, 0);
v_val_3778_ = lean_ctor_get(v___x_3776_, 1);
v___x_3779_ = lean_ptr_addr(v_x_3770_);
v___x_3780_ = lean_ptr_addr(v_key_3777_);
v___x_3781_ = lean_usize_dec_eq(v___x_3779_, v___x_3780_);
if (v___x_3781_ == 0)
{
lean_object* v___x_3782_; 
v___x_3782_ = lean_box(0);
return v___x_3782_;
}
else
{
lean_object* v___x_3783_; 
lean_inc(v_val_3778_);
v___x_3783_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3783_, 0, v_val_3778_);
return v___x_3783_;
}
}
case 1:
{
lean_object* v_node_3784_; size_t v___x_3785_; size_t v___x_3786_; 
v_node_3784_ = lean_ctor_get(v___x_3776_, 0);
v___x_3785_ = ((size_t)5ULL);
v___x_3786_ = lean_usize_shift_right(v_x_3769_, v___x_3785_);
v_x_3768_ = v_node_3784_;
v_x_3769_ = v___x_3786_;
goto _start;
}
case 2:
{
lean_object* v___x_3788_; 
v___x_3788_ = lean_box(0);
return v___x_3788_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_3789_; lean_object* v_vs_3790_; lean_object* v___x_3791_; size_t v_i_3792_; lean_object* v___x_3793_; 
v_ks_3789_ = lean_ctor_get(v_x_3768_, 0);
v_vs_3790_ = lean_ctor_get(v_x_3768_, 1);
v___x_3791_ = lean_box(0);
v_i_3792_ = ((size_t)0ULL);
v___x_3793_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0_spec__1___redArg(v_ks_3789_, v_vs_3790_, v_x_3770_, v___x_3791_, v_i_3792_);
return v___x_3793_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_3794_, lean_object* v_x_3795_, lean_object* v_x_3796_){
_start:
{
size_t v_x_5743__boxed_3797_; lean_object* v_res_3798_; 
v_x_5743__boxed_3797_ = lean_unbox_usize(v_x_3795_);
lean_dec(v_x_3795_);
v_res_3798_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0___redArg(v_x_3794_, v_x_5743__boxed_3797_, v_x_3796_);
lean_dec_ref(v_x_3796_);
lean_dec_ref(v_x_3794_);
return v_res_3798_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0___redArg(lean_object* v_x_3799_, lean_object* v_x_3800_){
_start:
{
size_t v___x_3801_; size_t v___x_3802_; size_t v___x_3803_; uint64_t v___x_3804_; size_t v___x_3805_; lean_object* v___x_3806_; 
v___x_3801_ = lean_ptr_addr(v_x_3800_);
v___x_3802_ = ((size_t)3ULL);
v___x_3803_ = lean_usize_shift_right(v___x_3801_, v___x_3802_);
v___x_3804_ = lean_usize_to_uint64(v___x_3803_);
v___x_3805_ = lean_uint64_to_usize(v___x_3804_);
v___x_3806_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0___redArg(v_x_3799_, v___x_3805_, v_x_3800_);
return v___x_3806_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0___redArg___boxed(lean_object* v_x_3807_, lean_object* v_x_3808_){
_start:
{
lean_object* v_res_3809_; 
v_res_3809_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0___redArg(v_x_3807_, v_x_3808_);
lean_dec_ref(v_x_3808_);
lean_dec_ref(v_x_3807_);
return v_res_3809_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getStructId_x3f(lean_object* v_type_3810_, lean_object* v_a_3811_, lean_object* v_a_3812_, lean_object* v_a_3813_, lean_object* v_a_3814_, lean_object* v_a_3815_, lean_object* v_a_3816_, lean_object* v_a_3817_, lean_object* v_a_3818_, lean_object* v_a_3819_, lean_object* v_a_3820_){
_start:
{
lean_object* v___y_3822_; uint8_t v___y_3823_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_3813_);
v___y_3822_ = _res.v0;
v___y_3823_ = _res.v1;
}
if (v___y_3823_ == 0)
{
uint8_t v_linarith_3824_; 
v_linarith_3824_ = lean_ctor_get_uint8(v___y_3822_, sizeof(void*)*19 + 24);
lean_dec(v___y_3822_);
if (v_linarith_3824_ == 0)
{
lean_object* v___x_3825_; uint8_t v_tag_3826_; 
lean_dec_ref(v_type_3810_);
v___x_3825_ = lean_box(0);
v_tag_3826_ = 0;
struct lean_results_1 _res = {v___x_3825_, v_tag_3826_};
return _res;
}
else
{
lean_object* v___y_3827_; uint8_t v___y_3828_; 
lean_inc_ref(v_type_3810_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___redArg(v_type_3810_, v_a_3813_, v_a_3818_);
v___y_3827_ = _res.v0;
v___y_3828_ = _res.v1;
}
if (v___y_3828_ == 0)
{
uint8_t v___x_3829_; 
v___x_3829_ = lean_unbox(v___y_3827_);
lean_dec(v___y_3827_);
if (v___x_3829_ == 0)
{
lean_object* v___y_3830_; uint8_t v___y_3831_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(v_a_3811_, v_a_3819_);
v___y_3830_ = _res.v0;
v___y_3831_ = _res.v1;
}
if (v___y_3831_ == 0)
{
lean_object* v_typeIdOf_3832_; lean_object* v___x_3833_; 
v_typeIdOf_3832_ = lean_ctor_get(v___y_3830_, 1);
lean_inc_ref(v_typeIdOf_3832_);
lean_dec(v___y_3830_);
v___x_3833_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0___redArg(v_typeIdOf_3832_, v_type_3810_);
lean_dec_ref(v_typeIdOf_3832_);
if (lean_obj_tag(v___x_3833_) == 1)
{
lean_object* v_val_3834_; uint8_t v_tag_3835_; 
lean_dec_ref(v_type_3810_);
v_val_3834_ = lean_ctor_get(v___x_3833_, 0);
lean_inc(v_val_3834_);
lean_dec_ref_known(v___x_3833_, 1);
v_tag_3835_ = 0;
struct lean_results_1 _res = {v_val_3834_, v_tag_3835_};
return _res;
}
else
{
lean_object* v___y_3836_; uint8_t v___y_3837_; 
lean_dec(v___x_3833_);
lean_inc_ref(v_type_3810_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f(v_type_3810_, v_a_3811_, v_a_3812_, v_a_3813_, v_a_3814_, v_a_3815_, v_a_3816_, v_a_3817_, v_a_3818_, v_a_3819_, v_a_3820_);
v___y_3836_ = _res.v0;
v___y_3837_ = _res.v1;
}
if (v___y_3837_ == 0)
{
lean_object* v___f_3838_; lean_object* v___x_3839_; lean_object* v___y_3840_; uint8_t v___y_3841_; 
lean_inc(v___y_3836_);
v___f_3838_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_getStructId_x3f___lam__0), 3, 2);
lean_closure_set(v___f_3838_, 0, v_type_3810_);
lean_closure_set(v___f_3838_, 1, v___y_3836_);
v___x_3839_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_3839_, v___f_3838_, v_a_3811_);
v___y_3840_ = _res.v0;
v___y_3841_ = _res.v1;
}
if (v___y_3841_ == 0)
{
uint8_t v_tag_3842_; 
lean_dec(v___y_3840_);
v_tag_3842_ = 0;
struct lean_results_1 _res = {v___y_3836_, v_tag_3842_};
return _res;
}
else
{
uint8_t v_tag_3843_; 
lean_dec(v___y_3836_);
v_tag_3843_ = 1;
struct lean_results_1 _res = {v___y_3840_, v_tag_3843_};
return _res;
}
}
else
{
lean_dec_ref(v_type_3810_);
struct lean_results_1 _res = {v___y_3836_, v___y_3837_};
return _res;
}
}
}
else
{
uint8_t v_tag_3844_; 
lean_dec_ref(v_type_3810_);
v_tag_3844_ = 1;
struct lean_results_1 _res = {v___y_3830_, v_tag_3844_};
return _res;
}
}
else
{
lean_object* v___x_3845_; uint8_t v_tag_3846_; 
lean_dec_ref(v_type_3810_);
v___x_3845_ = lean_box(0);
v_tag_3846_ = 0;
struct lean_results_1 _res = {v___x_3845_, v_tag_3846_};
return _res;
}
}
else
{
uint8_t v_tag_3847_; 
lean_dec_ref(v_type_3810_);
v_tag_3847_ = 1;
struct lean_results_1 _res = {v___y_3827_, v_tag_3847_};
return _res;
}
}
}
else
{
uint8_t v_tag_3848_; 
lean_dec_ref(v_type_3810_);
v_tag_3848_ = 1;
struct lean_results_1 _res = {v___y_3822_, v_tag_3848_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getStructId_x3f___boxed(lean_object* v_type_3849_, lean_object* v_a_3850_, lean_object* v_a_3851_, lean_object* v_a_3852_, lean_object* v_a_3853_, lean_object* v_a_3854_, lean_object* v_a_3855_, lean_object* v_a_3856_, lean_object* v_a_3857_, lean_object* v_a_3858_, lean_object* v_a_3859_, lean_object* v_a_3860_){
_start:
{
lean_object* v_res_3861_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getStructId_x3f(v_type_3849_, v_a_3850_, v_a_3851_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_, v_a_3856_, v_a_3857_, v_a_3858_, v_a_3859_);
v_res_3861_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3861_, 0, _res.v0);
}
lean_dec(v_a_3859_);
lean_dec_ref(v_a_3858_);
lean_dec(v_a_3857_);
lean_dec_ref(v_a_3856_);
lean_dec(v_a_3855_);
lean_dec_ref(v_a_3854_);
lean_dec(v_a_3853_);
lean_dec_ref(v_a_3852_);
lean_dec(v_a_3851_);
lean_dec(v_a_3850_);
return v_res_3861_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0(lean_object* v_00_u03b2_3862_, lean_object* v_x_3863_, lean_object* v_x_3864_){
_start:
{
lean_object* v___x_3865_; 
v___x_3865_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0___redArg(v_x_3863_, v_x_3864_);
return v___x_3865_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0___boxed(lean_object* v_00_u03b2_3866_, lean_object* v_x_3867_, lean_object* v_x_3868_){
_start:
{
lean_object* v_res_3869_; 
v_res_3869_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0(v_00_u03b2_3866_, v_x_3867_, v_x_3868_);
lean_dec_ref(v_x_3868_);
lean_dec_ref(v_x_3867_);
return v_res_3869_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0(lean_object* v_00_u03b2_3870_, lean_object* v_x_3871_, size_t v_x_3872_, lean_object* v_x_3873_){
_start:
{
lean_object* v___x_3874_; 
v___x_3874_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0___redArg(v_x_3871_, v_x_3872_, v_x_3873_);
return v___x_3874_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_3875_, lean_object* v_x_3876_, lean_object* v_x_3877_, lean_object* v_x_3878_){
_start:
{
size_t v_x_5891__boxed_3879_; lean_object* v_res_3880_; 
v_x_5891__boxed_3879_ = lean_unbox_usize(v_x_3877_);
lean_dec(v_x_3877_);
v_res_3880_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0(v_00_u03b2_3875_, v_x_3876_, v_x_5891__boxed_3879_, v_x_3878_);
lean_dec_ref(v_x_3878_);
lean_dec_ref(v_x_3876_);
return v_res_3880_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3881_, lean_object* v_keys_3882_, lean_object* v_vals_3883_, lean_object* v_heq_3884_, lean_object* v_k_3885_, lean_object* v_miss_3886_, size_t v_i_3887_){
_start:
{
lean_object* v___x_3888_; 
v___x_3888_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_3882_, v_vals_3883_, v_k_3885_, v_miss_3886_, v_i_3887_);
return v___x_3888_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3889_, lean_object* v_keys_3890_, lean_object* v_vals_3891_, lean_object* v_heq_3892_, lean_object* v_k_3893_, lean_object* v_miss_3894_, lean_object* v_i_3895_){
_start:
{
size_t v_i_boxed_3896_; lean_object* v_res_3897_; 
v_i_boxed_3896_ = lean_unbox_usize(v_i_3895_);
lean_dec(v_i_3895_);
v_res_3897_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0_spec__0_spec__1(v_00_u03b2_3889_, v_keys_3890_, v_vals_3891_, v_heq_3892_, v_k_3893_, v_miss_3894_, v_i_boxed_3896_);
lean_dec(v_miss_3894_);
lean_dec_ref(v_k_3893_);
lean_dec_ref(v_vals_3891_);
lean_dec_ref(v_keys_3890_);
return v_res_3897_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNatModuleInst_x3f___redArg(lean_object* v_u_3898_, lean_object* v_type_3899_, lean_object* v_a_3900_, lean_object* v_a_3901_, lean_object* v_a_3902_, lean_object* v_a_3903_, lean_object* v_a_3904_){
_start:
{
lean_object* v___x_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; 
v___x_3906_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNoNatZeroDivInst_x3f___redArg___closed__1));
v___x_3907_ = lean_box(0);
v___x_3908_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3908_, 0, v_u_3898_);
lean_ctor_set(v___x_3908_, 1, v___x_3907_);
v___x_3909_ = l_Lean_mkConst(v___x_3906_, v___x_3908_);
v___x_3910_ = l_Lean_Expr_app___override(v___x_3909_, v_type_3899_);
return l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_3910_, v_a_3900_, v_a_3901_, v_a_3902_, v_a_3903_, v_a_3904_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNatModuleInst_x3f___redArg___boxed(lean_object* v_u_3913_, lean_object* v_type_3914_, lean_object* v_a_3915_, lean_object* v_a_3916_, lean_object* v_a_3917_, lean_object* v_a_3918_, lean_object* v_a_3919_, lean_object* v_a_3920_){
_start:
{
lean_object* v_res_3921_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNatModuleInst_x3f___redArg(v_u_3913_, v_type_3914_, v_a_3915_, v_a_3916_, v_a_3917_, v_a_3918_, v_a_3919_);
v_res_3921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3921_, 0, _res.v0);
}
lean_dec(v_a_3919_);
lean_dec_ref(v_a_3918_);
lean_dec(v_a_3917_);
lean_dec_ref(v_a_3916_);
lean_dec(v_a_3915_);
return v_res_3921_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNatModuleInst_x3f(lean_object* v_u_3922_, lean_object* v_type_3923_, lean_object* v_a_3924_, lean_object* v_a_3925_, lean_object* v_a_3926_, lean_object* v_a_3927_, lean_object* v_a_3928_, lean_object* v_a_3929_, lean_object* v_a_3930_, lean_object* v_a_3931_, lean_object* v_a_3932_, lean_object* v_a_3933_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNatModuleInst_x3f___redArg(v_u_3922_, v_type_3923_, v_a_3929_, v_a_3930_, v_a_3931_, v_a_3932_, v_a_3933_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNatModuleInst_x3f___boxed(lean_object* v_u_3937_, lean_object* v_type_3938_, lean_object* v_a_3939_, lean_object* v_a_3940_, lean_object* v_a_3941_, lean_object* v_a_3942_, lean_object* v_a_3943_, lean_object* v_a_3944_, lean_object* v_a_3945_, lean_object* v_a_3946_, lean_object* v_a_3947_, lean_object* v_a_3948_, lean_object* v_a_3949_){
_start:
{
lean_object* v_res_3950_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNatModuleInst_x3f(v_u_3937_, v_type_3938_, v_a_3939_, v_a_3940_, v_a_3941_, v_a_3942_, v_a_3943_, v_a_3944_, v_a_3945_, v_a_3946_, v_a_3947_, v_a_3948_);
v_res_3950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3950_, 0, _res.v0);
}
lean_dec(v_a_3948_);
lean_dec_ref(v_a_3947_);
lean_dec(v_a_3946_);
lean_dec_ref(v_a_3945_);
lean_dec(v_a_3944_);
lean_dec_ref(v_a_3943_);
lean_dec(v_a_3942_);
lean_dec_ref(v_a_3941_);
lean_dec(v_a_3940_);
lean_dec(v_a_3939_);
return v_res_3950_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___lam__0(lean_object* v___x_3951_, lean_object* v_s_3952_){
_start:
{
lean_object* v_structs_3953_; lean_object* v_typeIdOf_3954_; lean_object* v_exprToStructId_3955_; lean_object* v_exprToStructIdEntries_3956_; lean_object* v_forbiddenNatModules_3957_; lean_object* v_natStructs_3958_; lean_object* v_natTypeIdOf_3959_; lean_object* v_exprToNatStructId_3960_; lean_object* v___x_3962_; uint8_t v_isShared_3963_; uint8_t v_isSharedCheck_3968_; 
v_structs_3953_ = lean_ctor_get(v_s_3952_, 0);
v_typeIdOf_3954_ = lean_ctor_get(v_s_3952_, 1);
v_exprToStructId_3955_ = lean_ctor_get(v_s_3952_, 2);
v_exprToStructIdEntries_3956_ = lean_ctor_get(v_s_3952_, 3);
v_forbiddenNatModules_3957_ = lean_ctor_get(v_s_3952_, 4);
v_natStructs_3958_ = lean_ctor_get(v_s_3952_, 5);
v_natTypeIdOf_3959_ = lean_ctor_get(v_s_3952_, 6);
v_exprToNatStructId_3960_ = lean_ctor_get(v_s_3952_, 7);
v_isSharedCheck_3968_ = !lean_is_exclusive(v_s_3952_);
if (v_isSharedCheck_3968_ == 0)
{
v___x_3962_ = v_s_3952_;
v_isShared_3963_ = v_isSharedCheck_3968_;
goto v_resetjp_3961_;
}
else
{
lean_inc(v_exprToNatStructId_3960_);
lean_inc(v_natTypeIdOf_3959_);
lean_inc(v_natStructs_3958_);
lean_inc(v_forbiddenNatModules_3957_);
lean_inc(v_exprToStructIdEntries_3956_);
lean_inc(v_exprToStructId_3955_);
lean_inc(v_typeIdOf_3954_);
lean_inc(v_structs_3953_);
lean_dec(v_s_3952_);
v___x_3962_ = lean_box(0);
v_isShared_3963_ = v_isSharedCheck_3968_;
goto v_resetjp_3961_;
}
v_resetjp_3961_:
{
lean_object* v___x_3964_; lean_object* v___x_3966_; 
v___x_3964_ = lean_array_push(v_natStructs_3958_, v___x_3951_);
if (v_isShared_3963_ == 0)
{
lean_ctor_set(v___x_3962_, 5, v___x_3964_);
v___x_3966_ = v___x_3962_;
goto v_reusejp_3965_;
}
else
{
lean_object* v_reuseFailAlloc_3967_; 
v_reuseFailAlloc_3967_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_3967_, 0, v_structs_3953_);
lean_ctor_set(v_reuseFailAlloc_3967_, 1, v_typeIdOf_3954_);
lean_ctor_set(v_reuseFailAlloc_3967_, 2, v_exprToStructId_3955_);
lean_ctor_set(v_reuseFailAlloc_3967_, 3, v_exprToStructIdEntries_3956_);
lean_ctor_set(v_reuseFailAlloc_3967_, 4, v_forbiddenNatModules_3957_);
lean_ctor_set(v_reuseFailAlloc_3967_, 5, v___x_3964_);
lean_ctor_set(v_reuseFailAlloc_3967_, 6, v_natTypeIdOf_3959_);
lean_ctor_set(v_reuseFailAlloc_3967_, 7, v_exprToNatStructId_3960_);
v___x_3966_ = v_reuseFailAlloc_3967_;
goto v_reusejp_3965_;
}
v_reusejp_3965_:
{
return v___x_3966_;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f_spec__0___redArg(lean_object* v_msg_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_, lean_object* v___y_3972_, lean_object* v___y_3973_){
_start:
{
lean_object* v_ref_3975_; lean_object* v___y_3976_; uint8_t v___y_3977_; lean_object* v___x_3978_; uint8_t v_tag_3979_; 
v_ref_3975_ = lean_ctor_get(v___y_3972_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_ensureDefEq_spec__0_spec__0(v_msg_3969_, v___y_3970_, v___y_3971_, v___y_3972_, v___y_3973_);
v___y_3976_ = _res.v0;
v___y_3977_ = _res.v1;
}
lean_inc(v_ref_3975_);
v___x_3978_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3978_, 0, v_ref_3975_);
lean_ctor_set(v___x_3978_, 1, v___y_3976_);
v_tag_3979_ = 1;
struct lean_results_1 _res = {v___x_3978_, v_tag_3979_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f_spec__0___redArg___boxed(lean_object* v_msg_3980_, lean_object* v___y_3981_, lean_object* v___y_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_, lean_object* v___y_3985_){
_start:
{
lean_object* v_res_3986_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f_spec__0___redArg(v_msg_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
v_res_3986_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3986_, 0, _res.v0);
}
lean_dec(v___y_3984_);
lean_dec_ref(v___y_3983_);
lean_dec(v___y_3982_);
lean_dec_ref(v___y_3981_);
return v_res_3986_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__5(void){
_start:
{
lean_object* v___x_3999_; lean_object* v___x_4000_; 
v___x_3999_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__5);
v___x_4000_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4000_, 0, v___x_3999_);
return v___x_4000_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__7(void){
_start:
{
lean_object* v___x_4002_; lean_object* v___x_4003_; 
v___x_4002_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__6));
v___x_4003_ = l_Lean_stringToMessageData(v___x_4002_);
return v___x_4003_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f(lean_object* v_type_4004_, lean_object* v_a_4005_, lean_object* v_a_4006_, lean_object* v_a_4007_, lean_object* v_a_4008_, lean_object* v_a_4009_, lean_object* v_a_4010_, lean_object* v_a_4011_, lean_object* v_a_4012_, lean_object* v_a_4013_, lean_object* v_a_4014_){
_start:
{
lean_object* v___y_4016_; uint8_t v___y_4017_; 
lean_inc_ref(v_type_4004_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel(v_type_4004_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_);
v___y_4016_ = _res.v0;
v___y_4017_ = _res.v1;
}
if (v___y_4017_ == 0)
{
lean_object* v___y_4018_; uint8_t v___y_4019_; 
lean_inc_ref(v_type_4004_);
lean_inc(v___y_4016_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_mkNatModuleInst_x3f___redArg(v___y_4016_, v_type_4004_, v_a_4010_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_);
v___y_4018_ = _res.v0;
v___y_4019_ = _res.v1;
}
if (v___y_4019_ == 0)
{
if (lean_obj_tag(v___y_4018_) == 1)
{
lean_object* v_val_4020_; lean_object* v___x_4021_; lean_object* v___x_4022_; lean_object* v___x_4023_; lean_object* v___x_4024_; lean_object* v___x_4025_; lean_object* v___y_4026_; uint8_t v___y_4027_; 
v_val_4020_ = lean_ctor_get(v___y_4018_, 0);
lean_inc_n(v_val_4020_, 2);
lean_dec_ref_known(v___y_4018_, 1);
v___x_4021_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_go_x3f___closed__1));
v___x_4022_ = lean_box(0);
lean_inc(v___y_4016_);
v___x_4023_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4023_, 0, v___y_4016_);
lean_ctor_set(v___x_4023_, 1, v___x_4022_);
lean_inc_ref(v___x_4023_);
v___x_4024_ = l_Lean_mkConst(v___x_4021_, v___x_4023_);
lean_inc_ref(v_type_4004_);
v___x_4025_ = l_Lean_mkAppB(v___x_4024_, v_type_4004_, v_val_4020_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v___x_4025_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_);
v___y_4026_ = _res.v0;
v___y_4027_ = _res.v1;
}
if (v___y_4027_ == 0)
{
lean_object* v___y_4028_; uint8_t v___y_4029_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_4026_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_);
v___y_4028_ = _res.v0;
v___y_4029_ = _res.v1;
}
if (v___y_4029_ == 0)
{
lean_object* v___y_4030_; uint8_t v___y_4031_; 
lean_inc(v___y_4028_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getStructId_x3f(v___y_4028_, v_a_4005_, v_a_4006_, v_a_4007_, v_a_4008_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_);
v___y_4030_ = _res.v0;
v___y_4031_ = _res.v1;
}
if (v___y_4031_ == 0)
{
if (lean_obj_tag(v___y_4030_) == 1)
{
lean_object* v_val_4032_; lean_object* v___x_4034_; uint8_t v_isShared_4035_; uint8_t v_isSharedCheck_4158_; 
v_val_4032_ = lean_ctor_get(v___y_4030_, 0);
v_isSharedCheck_4158_ = !lean_is_exclusive(v___y_4030_);
if (v_isSharedCheck_4158_ == 0)
{
v___x_4034_ = v___y_4030_;
v_isShared_4035_ = v_isSharedCheck_4158_;
goto v_resetjp_4033_;
}
else
{
lean_inc(v_val_4032_);
lean_dec(v___y_4030_);
v___x_4034_ = lean_box(0);
v_isShared_4035_ = v_isSharedCheck_4158_;
goto v_resetjp_4033_;
}
v_resetjp_4033_:
{
lean_object* v___x_4036_; lean_object* v___y_4037_; uint8_t v___y_4038_; 
v___x_4036_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__1));
lean_inc_ref(v_type_4004_);
lean_inc(v___y_4016_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f___redArg(v___x_4036_, v___y_4016_, v_type_4004_, v_a_4010_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_);
v___y_4037_ = _res.v0;
v___y_4038_ = _res.v1;
}
if (v___y_4038_ == 0)
{
lean_object* v___x_4039_; lean_object* v___y_4040_; uint8_t v___y_4041_; 
v___x_4039_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__3));
lean_inc_ref(v_type_4004_);
lean_inc(v___y_4016_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst_x3f___redArg(v___x_4039_, v___y_4016_, v_type_4004_, v_a_4010_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_);
v___y_4040_ = _res.v0;
v___y_4041_ = _res.v1;
}
if (v___y_4041_ == 0)
{
lean_object* v___y_4042_; uint8_t v___y_4043_; 
lean_inc(v___y_4037_);
lean_inc_ref(v_type_4004_);
lean_inc(v___y_4016_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkIsPreorderInst_x3f(v___y_4016_, v_type_4004_, v___y_4037_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_);
v___y_4042_ = _res.v0;
v___y_4043_ = _res.v1;
}
if (v___y_4043_ == 0)
{
lean_object* v___y_4044_; uint8_t v___y_4045_; 
lean_inc(v___y_4037_);
lean_inc(v___y_4040_);
lean_inc_ref(v_type_4004_);
lean_inc(v___y_4016_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkLawfulOrderLTInst_x3f(v___y_4016_, v_type_4004_, v___y_4040_, v___y_4037_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_);
v___y_4044_ = _res.v0;
v___y_4045_ = _res.v1;
}
if (v___y_4045_ == 0)
{
lean_object* v___y_4046_; uint8_t v___y_4047_; 
lean_inc(v___y_4037_);
lean_inc_ref(v_type_4004_);
lean_inc(v___y_4016_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkIsLinearOrderInst_x3f(v___y_4016_, v_type_4004_, v___y_4037_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_);
v___y_4046_ = _res.v0;
v___y_4047_ = _res.v1;
}
if (v___y_4047_ == 0)
{
lean_object* v___x_4048_; lean_object* v___y_4049_; uint8_t v___y_4050_; 
v___x_4048_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__62));
lean_inc_ref(v_type_4004_);
lean_inc(v___y_4016_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getBinHomoInst___redArg(v___x_4048_, v___y_4016_, v_type_4004_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_);
v___y_4049_ = _res.v0;
v___y_4050_ = _res.v1;
}
if (v___y_4050_ == 0)
{
lean_object* v___x_4051_; lean_object* v___x_4052_; lean_object* v___x_4053_; lean_object* v___x_4054_; lean_object* v___x_4055_; lean_object* v___y_4056_; uint8_t v___y_4057_; 
v___x_4051_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__64));
lean_inc_ref(v___x_4023_);
lean_inc_n(v___y_4016_, 2);
v___x_4052_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4052_, 0, v___y_4016_);
lean_ctor_set(v___x_4052_, 1, v___x_4023_);
lean_inc_ref(v___x_4052_);
v___x_4053_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4053_, 0, v___y_4016_);
lean_ctor_set(v___x_4053_, 1, v___x_4052_);
v___x_4054_ = l_Lean_mkConst(v___x_4051_, v___x_4053_);
lean_inc(v___y_4049_);
lean_inc_ref_n(v_type_4004_, 3);
v___x_4055_ = l_Lean_mkApp4(v___x_4054_, v_type_4004_, v_type_4004_, v_type_4004_, v___y_4049_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_4055_, v_a_4009_, v_a_4010_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_);
v___y_4056_ = _res.v0;
v___y_4057_ = _res.v1;
}
if (v___y_4057_ == 0)
{
lean_object* v_orderedAddInst_x3f_4059_; lean_object* v___y_4060_; lean_object* v___y_4061_; lean_object* v___y_4062_; lean_object* v___y_4063_; lean_object* v___y_4064_; lean_object* v___y_4065_; lean_object* v___y_4066_; lean_object* v___y_4067_; lean_object* v___y_4068_; lean_object* v___y_4069_; lean_object* v___y_4132_; lean_object* v___y_4133_; lean_object* v___y_4134_; lean_object* v___y_4135_; lean_object* v___y_4136_; lean_object* v___y_4137_; lean_object* v___y_4138_; lean_object* v___y_4139_; lean_object* v___y_4140_; lean_object* v___y_4141_; 
if (lean_obj_tag(v___y_4037_) == 1)
{
if (lean_obj_tag(v___y_4042_) == 1)
{
lean_object* v_val_4143_; lean_object* v_val_4144_; lean_object* v___x_4145_; lean_object* v___x_4146_; lean_object* v___x_4147_; lean_object* v___y_4148_; uint8_t v___y_4149_; 
v_val_4143_ = lean_ctor_get(v___y_4037_, 0);
v_val_4144_ = lean_ctor_get(v___y_4042_, 0);
v___x_4145_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__66));
lean_inc_ref(v___x_4023_);
v___x_4146_ = l_Lean_mkConst(v___x_4145_, v___x_4023_);
lean_inc(v_val_4144_);
lean_inc(v_val_4143_);
lean_inc_ref(v_type_4004_);
v___x_4147_ = l_Lean_mkApp4(v___x_4146_, v_type_4004_, v___y_4049_, v_val_4143_, v_val_4144_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_4147_, v_a_4010_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_);
v___y_4148_ = _res.v0;
v___y_4149_ = _res.v1;
}
if (v___y_4149_ == 0)
{
v_orderedAddInst_x3f_4059_ = v___y_4148_;
v___y_4060_ = v_a_4005_;
v___y_4061_ = v_a_4006_;
v___y_4062_ = v_a_4007_;
v___y_4063_ = v_a_4008_;
v___y_4064_ = v_a_4009_;
v___y_4065_ = v_a_4010_;
v___y_4066_ = v_a_4011_;
v___y_4067_ = v_a_4012_;
v___y_4068_ = v_a_4013_;
v___y_4069_ = v_a_4014_;
goto v___jp_4058_;
}
else
{
uint8_t v_tag_4150_; 
lean_dec_ref_known(v___y_4042_, 1);
lean_dec_ref_known(v___y_4037_, 1);
lean_dec(v___y_4056_);
lean_dec_ref_known(v___x_4052_, 2);
lean_dec(v___y_4046_);
lean_dec(v___y_4044_);
lean_dec(v___y_4040_);
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v___y_4028_);
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4150_ = 1;
struct lean_results_1 _res = {v___y_4148_, v_tag_4150_};
return _res;
}
}
else
{
lean_dec(v___y_4049_);
v___y_4132_ = v_a_4005_;
v___y_4133_ = v_a_4006_;
v___y_4134_ = v_a_4007_;
v___y_4135_ = v_a_4008_;
v___y_4136_ = v_a_4009_;
v___y_4137_ = v_a_4010_;
v___y_4138_ = v_a_4011_;
v___y_4139_ = v_a_4012_;
v___y_4140_ = v_a_4013_;
v___y_4141_ = v_a_4014_;
goto v___jp_4131_;
}
}
else
{
lean_dec(v___y_4049_);
v___y_4132_ = v_a_4005_;
v___y_4133_ = v_a_4006_;
v___y_4134_ = v_a_4007_;
v___y_4135_ = v_a_4008_;
v___y_4136_ = v_a_4009_;
v___y_4137_ = v_a_4010_;
v___y_4138_ = v_a_4011_;
v___y_4139_ = v_a_4012_;
v___y_4140_ = v_a_4013_;
v___y_4141_ = v_a_4014_;
goto v___jp_4131_;
}
v___jp_4058_:
{
lean_object* v___x_4070_; lean_object* v___x_4071_; lean_object* v___x_4072_; lean_object* v___y_4073_; uint8_t v___y_4074_; 
v___x_4070_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__12));
lean_inc_ref(v___x_4023_);
v___x_4071_ = l_Lean_mkConst(v___x_4070_, v___x_4023_);
lean_inc_ref(v_type_4004_);
v___x_4072_ = l_Lean_Expr_app___override(v___x_4071_, v_type_4004_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance(v___x_4072_, v___y_4064_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_);
v___y_4073_ = _res.v0;
v___y_4074_ = _res.v1;
}
if (v___y_4074_ == 0)
{
lean_object* v___x_4075_; lean_object* v___x_4076_; lean_object* v___x_4077_; lean_object* v___y_4078_; uint8_t v___y_4079_; 
v___x_4075_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goQ_x3f___closed__14));
lean_inc_ref(v___x_4023_);
v___x_4076_ = l_Lean_mkConst(v___x_4075_, v___x_4023_);
lean_inc_ref(v_type_4004_);
v___x_4077_ = l_Lean_mkAppB(v___x_4076_, v_type_4004_, v___y_4073_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_4077_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_);
v___y_4078_ = _res.v0;
v___y_4079_ = _res.v1;
}
if (v___y_4079_ == 0)
{
lean_object* v___x_4080_; lean_object* v___x_4081_; lean_object* v___x_4082_; lean_object* v___y_4083_; uint8_t v___y_4084_; 
v___x_4080_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__1));
lean_inc_ref(v___x_4023_);
v___x_4081_ = l_Lean_mkConst(v___x_4080_, v___x_4023_);
lean_inc(v_val_4020_);
lean_inc_ref(v_type_4004_);
v___x_4082_ = l_Lean_mkAppB(v___x_4081_, v_type_4004_, v_val_4020_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_4082_, v___y_4064_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_);
v___y_4083_ = _res.v0;
v___y_4084_ = _res.v1;
}
if (v___y_4084_ == 0)
{
lean_object* v___x_4085_; lean_object* v___y_4086_; uint8_t v___y_4087_; 
v___x_4085_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__14));
lean_inc_ref(v_type_4004_);
lean_inc(v___y_4016_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getInst___redArg(v___x_4085_, v___y_4016_, v_type_4004_, v___y_4064_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_);
v___y_4086_ = _res.v0;
v___y_4087_ = _res.v1;
}
if (v___y_4087_ == 0)
{
lean_object* v___x_4088_; lean_object* v___x_4089_; lean_object* v___x_4090_; lean_object* v___y_4091_; uint8_t v___y_4092_; 
v___x_4088_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f___closed__16));
v___x_4089_ = l_Lean_mkConst(v___x_4088_, v___x_4023_);
lean_inc_ref(v_type_4004_);
v___x_4090_ = l_Lean_mkAppB(v___x_4089_, v_type_4004_, v___y_4086_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_internalizeConst(v___x_4090_, v___y_4060_, v___y_4061_, v___y_4062_, v___y_4063_, v___y_4064_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_);
v___y_4091_ = _res.v0;
v___y_4092_ = _res.v1;
}
if (v___y_4092_ == 0)
{
lean_object* v___y_4093_; uint8_t v___y_4094_; 
lean_inc_ref(v_type_4004_);
lean_inc(v___y_4016_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulNatInst___redArg(v___y_4016_, v_type_4004_, v___y_4064_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_);
v___y_4093_ = _res.v0;
v___y_4094_ = _res.v1;
}
if (v___y_4094_ == 0)
{
lean_object* v___x_4095_; lean_object* v___x_4096_; lean_object* v___x_4097_; lean_object* v___x_4098_; lean_object* v___x_4099_; lean_object* v___x_4100_; lean_object* v___y_4101_; uint8_t v___y_4102_; 
v___x_4095_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntFn_x3f___redArg___closed__1));
v___x_4096_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getHSMulIntInst___redArg___closed__2);
v___x_4097_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4097_, 0, v___x_4096_);
lean_ctor_set(v___x_4097_, 1, v___x_4052_);
v___x_4098_ = l_Lean_mkConst(v___x_4095_, v___x_4097_);
v___x_4099_ = l_Lean_Nat_mkType;
lean_inc_ref_n(v_type_4004_, 2);
v___x_4100_ = l_Lean_mkApp4(v___x_4098_, v___x_4099_, v_type_4004_, v_type_4004_, v___y_4093_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_preprocess___redArg(v___x_4100_, v___y_4064_, v___y_4065_, v___y_4066_, v___y_4067_, v___y_4068_, v___y_4069_);
v___y_4101_ = _res.v0;
v___y_4102_ = _res.v1;
}
if (v___y_4102_ == 0)
{
lean_object* v___x_4103_; lean_object* v___x_4104_; lean_object* v___x_4105_; lean_object* v___x_4106_; lean_object* v___x_4107_; lean_object* v___y_4108_; uint8_t v___y_4109_; 
v___x_4103_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__4));
lean_inc(v___y_4016_);
v___x_4104_ = l_Lean_Level_succ___override(v___y_4016_);
v___x_4105_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4105_, 0, v___x_4104_);
lean_ctor_set(v___x_4105_, 1, v___x_4022_);
v___x_4106_ = l_Lean_mkConst(v___x_4103_, v___x_4105_);
v___x_4107_ = l_Lean_Expr_app___override(v___x_4106_, v___y_4028_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(v___y_4060_, v___y_4068_);
v___y_4108_ = _res.v0;
v___y_4109_ = _res.v1;
}
if (v___y_4109_ == 0)
{
lean_object* v_natStructs_4110_; lean_object* v___x_4111_; lean_object* v___x_4112_; lean_object* v___x_4113_; lean_object* v___f_4114_; lean_object* v___x_4115_; lean_object* v___y_4116_; uint8_t v___y_4117_; 
v_natStructs_4110_ = lean_ctor_get(v___y_4108_, 5);
lean_inc_ref(v_natStructs_4110_);
lean_dec(v___y_4108_);
v___x_4111_ = lean_array_get_size(v_natStructs_4110_);
lean_dec_ref(v_natStructs_4110_);
v___x_4112_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__5, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__5);
v___x_4113_ = lean_alloc_ctor(0, 18, 0);
lean_ctor_set(v___x_4113_, 0, v___x_4111_);
lean_ctor_set(v___x_4113_, 1, v_val_4032_);
lean_ctor_set(v___x_4113_, 2, v_type_4004_);
lean_ctor_set(v___x_4113_, 3, v___y_4016_);
lean_ctor_set(v___x_4113_, 4, v_val_4020_);
lean_ctor_set(v___x_4113_, 5, v___y_4037_);
lean_ctor_set(v___x_4113_, 6, v___y_4040_);
lean_ctor_set(v___x_4113_, 7, v___y_4044_);
lean_ctor_set(v___x_4113_, 8, v___y_4042_);
lean_ctor_set(v___x_4113_, 9, v_orderedAddInst_x3f_4059_);
lean_ctor_set(v___x_4113_, 10, v___y_4046_);
lean_ctor_set(v___x_4113_, 11, v___y_4078_);
lean_ctor_set(v___x_4113_, 12, v___x_4107_);
lean_ctor_set(v___x_4113_, 13, v___y_4091_);
lean_ctor_set(v___x_4113_, 14, v___y_4083_);
lean_ctor_set(v___x_4113_, 15, v___y_4056_);
lean_ctor_set(v___x_4113_, 16, v___y_4101_);
lean_ctor_set(v___x_4113_, 17, v___x_4112_);
v___f_4114_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___lam__0), 2, 1);
lean_closure_set(v___f_4114_, 0, v___x_4113_);
v___x_4115_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_4115_, v___f_4114_, v___y_4060_);
v___y_4116_ = _res.v0;
v___y_4117_ = _res.v1;
}
if (v___y_4117_ == 0)
{
lean_object* v___x_4119_; 
lean_dec(v___y_4116_);
if (v_isShared_4035_ == 0)
{
lean_ctor_set(v___x_4034_, 0, v___x_4111_);
v___x_4119_ = v___x_4034_;
goto v_reusejp_4118_;
}
else
{
lean_object* v_reuseFailAlloc_4121_; 
v_reuseFailAlloc_4121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4121_, 0, v___x_4111_);
v___x_4119_ = v_reuseFailAlloc_4121_;
goto v_reusejp_4118_;
}
v_reusejp_4118_:
{
uint8_t v_tag_4120_; 
v_tag_4120_ = 0;
struct lean_results_1 _res = {v___x_4119_, v_tag_4120_};
return _res;
}
}
else
{
uint8_t v_tag_4122_; 
lean_del_object(v___x_4034_);
v_tag_4122_ = 1;
struct lean_results_1 _res = {v___y_4116_, v_tag_4122_};
return _res;
}
}
else
{
uint8_t v_tag_4123_; 
lean_dec_ref(v___x_4107_);
lean_dec(v___y_4101_);
lean_dec(v___y_4091_);
lean_dec(v___y_4083_);
lean_dec(v___y_4078_);
lean_dec(v_orderedAddInst_x3f_4059_);
lean_dec(v___y_4056_);
lean_dec(v___y_4046_);
lean_dec(v___y_4044_);
lean_dec(v___y_4042_);
lean_dec(v___y_4040_);
lean_dec(v___y_4037_);
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4123_ = 1;
struct lean_results_1 _res = {v___y_4108_, v_tag_4123_};
return _res;
}
}
else
{
uint8_t v_tag_4124_; 
lean_dec(v___y_4091_);
lean_dec(v___y_4083_);
lean_dec(v___y_4078_);
lean_dec(v_orderedAddInst_x3f_4059_);
lean_dec(v___y_4056_);
lean_dec(v___y_4046_);
lean_dec(v___y_4044_);
lean_dec(v___y_4042_);
lean_dec(v___y_4040_);
lean_dec(v___y_4037_);
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v___y_4028_);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4124_ = 1;
struct lean_results_1 _res = {v___y_4101_, v_tag_4124_};
return _res;
}
}
else
{
uint8_t v_tag_4125_; 
lean_dec(v___y_4091_);
lean_dec(v___y_4083_);
lean_dec(v___y_4078_);
lean_dec(v_orderedAddInst_x3f_4059_);
lean_dec(v___y_4056_);
lean_dec_ref_known(v___x_4052_, 2);
lean_dec(v___y_4046_);
lean_dec(v___y_4044_);
lean_dec(v___y_4042_);
lean_dec(v___y_4040_);
lean_dec(v___y_4037_);
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v___y_4028_);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4125_ = 1;
struct lean_results_1 _res = {v___y_4093_, v_tag_4125_};
return _res;
}
}
else
{
uint8_t v_tag_4126_; 
lean_dec(v___y_4083_);
lean_dec(v___y_4078_);
lean_dec(v_orderedAddInst_x3f_4059_);
lean_dec(v___y_4056_);
lean_dec_ref_known(v___x_4052_, 2);
lean_dec(v___y_4046_);
lean_dec(v___y_4044_);
lean_dec(v___y_4042_);
lean_dec(v___y_4040_);
lean_dec(v___y_4037_);
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v___y_4028_);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4126_ = 1;
struct lean_results_1 _res = {v___y_4091_, v_tag_4126_};
return _res;
}
}
else
{
uint8_t v_tag_4127_; 
lean_dec(v___y_4083_);
lean_dec(v___y_4078_);
lean_dec(v_orderedAddInst_x3f_4059_);
lean_dec(v___y_4056_);
lean_dec_ref_known(v___x_4052_, 2);
lean_dec(v___y_4046_);
lean_dec(v___y_4044_);
lean_dec(v___y_4042_);
lean_dec(v___y_4040_);
lean_dec(v___y_4037_);
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v___y_4028_);
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4127_ = 1;
struct lean_results_1 _res = {v___y_4086_, v_tag_4127_};
return _res;
}
}
else
{
uint8_t v_tag_4128_; 
lean_dec(v___y_4078_);
lean_dec(v_orderedAddInst_x3f_4059_);
lean_dec(v___y_4056_);
lean_dec_ref_known(v___x_4052_, 2);
lean_dec(v___y_4046_);
lean_dec(v___y_4044_);
lean_dec(v___y_4042_);
lean_dec(v___y_4040_);
lean_dec(v___y_4037_);
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v___y_4028_);
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4128_ = 1;
struct lean_results_1 _res = {v___y_4083_, v_tag_4128_};
return _res;
}
}
else
{
uint8_t v_tag_4129_; 
lean_dec(v_orderedAddInst_x3f_4059_);
lean_dec(v___y_4056_);
lean_dec_ref_known(v___x_4052_, 2);
lean_dec(v___y_4046_);
lean_dec(v___y_4044_);
lean_dec(v___y_4042_);
lean_dec(v___y_4040_);
lean_dec(v___y_4037_);
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v___y_4028_);
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4129_ = 1;
struct lean_results_1 _res = {v___y_4078_, v_tag_4129_};
return _res;
}
}
else
{
uint8_t v_tag_4130_; 
lean_dec(v_orderedAddInst_x3f_4059_);
lean_dec(v___y_4056_);
lean_dec_ref_known(v___x_4052_, 2);
lean_dec(v___y_4046_);
lean_dec(v___y_4044_);
lean_dec(v___y_4042_);
lean_dec(v___y_4040_);
lean_dec(v___y_4037_);
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v___y_4028_);
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4130_ = 1;
struct lean_results_1 _res = {v___y_4073_, v_tag_4130_};
return _res;
}
}
v___jp_4131_:
{
lean_object* v___x_4142_; 
v___x_4142_ = lean_box(0);
v_orderedAddInst_x3f_4059_ = v___x_4142_;
v___y_4060_ = v___y_4132_;
v___y_4061_ = v___y_4133_;
v___y_4062_ = v___y_4134_;
v___y_4063_ = v___y_4135_;
v___y_4064_ = v___y_4136_;
v___y_4065_ = v___y_4137_;
v___y_4066_ = v___y_4138_;
v___y_4067_ = v___y_4139_;
v___y_4068_ = v___y_4140_;
v___y_4069_ = v___y_4141_;
goto v___jp_4058_;
}
}
else
{
uint8_t v_tag_4151_; 
lean_dec_ref_known(v___x_4052_, 2);
lean_dec(v___y_4049_);
lean_dec(v___y_4046_);
lean_dec(v___y_4044_);
lean_dec(v___y_4042_);
lean_dec(v___y_4040_);
lean_dec(v___y_4037_);
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v___y_4028_);
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4151_ = 1;
struct lean_results_1 _res = {v___y_4056_, v_tag_4151_};
return _res;
}
}
else
{
uint8_t v_tag_4152_; 
lean_dec(v___y_4046_);
lean_dec(v___y_4044_);
lean_dec(v___y_4042_);
lean_dec(v___y_4040_);
lean_dec(v___y_4037_);
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v___y_4028_);
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4152_ = 1;
struct lean_results_1 _res = {v___y_4049_, v_tag_4152_};
return _res;
}
}
else
{
uint8_t v_tag_4153_; 
lean_dec(v___y_4044_);
lean_dec(v___y_4042_);
lean_dec(v___y_4040_);
lean_dec(v___y_4037_);
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v___y_4028_);
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4153_ = 1;
struct lean_results_1 _res = {v___y_4046_, v_tag_4153_};
return _res;
}
}
else
{
uint8_t v_tag_4154_; 
lean_dec(v___y_4042_);
lean_dec(v___y_4040_);
lean_dec(v___y_4037_);
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v___y_4028_);
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4154_ = 1;
struct lean_results_1 _res = {v___y_4044_, v_tag_4154_};
return _res;
}
}
else
{
uint8_t v_tag_4155_; 
lean_dec(v___y_4040_);
lean_dec(v___y_4037_);
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v___y_4028_);
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4155_ = 1;
struct lean_results_1 _res = {v___y_4042_, v_tag_4155_};
return _res;
}
}
else
{
uint8_t v_tag_4156_; 
lean_dec(v___y_4037_);
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v___y_4028_);
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4156_ = 1;
struct lean_results_1 _res = {v___y_4040_, v_tag_4156_};
return _res;
}
}
else
{
uint8_t v_tag_4157_; 
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v___y_4028_);
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4157_ = 1;
struct lean_results_1 _res = {v___y_4037_, v_tag_4157_};
return _res;
}
}
}
else
{
lean_object* v___x_4159_; lean_object* v___x_4160_; lean_object* v___x_4161_; 
lean_dec(v___y_4030_);
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v___x_4159_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__7, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___closed__7);
v___x_4160_ = l_Lean_indentExpr(v___y_4028_);
v___x_4161_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4161_, 0, v___x_4159_);
lean_ctor_set(v___x_4161_, 1, v___x_4160_);
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f_spec__0___redArg(v___x_4161_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_);
}
}
else
{
lean_dec(v___y_4028_);
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
struct lean_results_1 _res = {v___y_4030_, v___y_4031_};
return _res;
}
}
else
{
uint8_t v_tag_4164_; 
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4164_ = 1;
struct lean_results_1 _res = {v___y_4028_, v_tag_4164_};
return _res;
}
}
else
{
uint8_t v_tag_4165_; 
lean_dec_ref_known(v___x_4023_, 2);
lean_dec(v_val_4020_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4165_ = 1;
struct lean_results_1 _res = {v___y_4026_, v_tag_4165_};
return _res;
}
}
else
{
lean_object* v___x_4166_; uint8_t v_tag_4167_; 
lean_dec(v___y_4018_);
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v___x_4166_ = lean_box(0);
v_tag_4167_ = 0;
struct lean_results_1 _res = {v___x_4166_, v_tag_4167_};
return _res;
}
}
else
{
uint8_t v_tag_4168_; 
lean_dec(v___y_4016_);
lean_dec_ref(v_type_4004_);
v_tag_4168_ = 1;
struct lean_results_1 _res = {v___y_4018_, v_tag_4168_};
return _res;
}
}
else
{
uint8_t v_tag_4169_; 
lean_dec_ref(v_type_4004_);
v_tag_4169_ = 1;
struct lean_results_1 _res = {v___y_4016_, v_tag_4169_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f___boxed(lean_object* v_type_4170_, lean_object* v_a_4171_, lean_object* v_a_4172_, lean_object* v_a_4173_, lean_object* v_a_4174_, lean_object* v_a_4175_, lean_object* v_a_4176_, lean_object* v_a_4177_, lean_object* v_a_4178_, lean_object* v_a_4179_, lean_object* v_a_4180_, lean_object* v_a_4181_){
_start:
{
lean_object* v_res_4182_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f(v_type_4170_, v_a_4171_, v_a_4172_, v_a_4173_, v_a_4174_, v_a_4175_, v_a_4176_, v_a_4177_, v_a_4178_, v_a_4179_, v_a_4180_);
v_res_4182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4182_, 0, _res.v0);
}
lean_dec(v_a_4180_);
lean_dec_ref(v_a_4179_);
lean_dec(v_a_4178_);
lean_dec_ref(v_a_4177_);
lean_dec(v_a_4176_);
lean_dec_ref(v_a_4175_);
lean_dec(v_a_4174_);
lean_dec_ref(v_a_4173_);
lean_dec(v_a_4172_);
lean_dec(v_a_4171_);
return v_res_4182_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f_spec__0(lean_object* v_00_u03b1_4183_, lean_object* v_msg_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_, lean_object* v___y_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_, lean_object* v___y_4190_, lean_object* v___y_4191_, lean_object* v___y_4192_, lean_object* v___y_4193_, lean_object* v___y_4194_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f_spec__0___redArg(v_msg_4184_, v___y_4191_, v___y_4192_, v___y_4193_, v___y_4194_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f_spec__0___boxed(lean_object* v_00_u03b1_4198_, lean_object* v_msg_4199_, lean_object* v___y_4200_, lean_object* v___y_4201_, lean_object* v___y_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_, lean_object* v___y_4207_, lean_object* v___y_4208_, lean_object* v___y_4209_, lean_object* v___y_4210_){
_start:
{
lean_object* v_res_4211_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f_spec__0(v_00_u03b1_4198_, v_msg_4199_, v___y_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_, v___y_4208_, v___y_4209_);
v_res_4211_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4211_, 0, _res.v0);
}
lean_dec(v___y_4209_);
lean_dec_ref(v___y_4208_);
lean_dec(v___y_4207_);
lean_dec_ref(v___y_4206_);
lean_dec(v___y_4205_);
lean_dec_ref(v___y_4204_);
lean_dec(v___y_4203_);
lean_dec_ref(v___y_4202_);
lean_dec(v___y_4201_);
lean_dec(v___y_4200_);
return v_res_4211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f___lam__0(lean_object* v_type_4212_, lean_object* v_a_4213_, lean_object* v_s_4214_){
_start:
{
lean_object* v_structs_4215_; lean_object* v_typeIdOf_4216_; lean_object* v_exprToStructId_4217_; lean_object* v_exprToStructIdEntries_4218_; lean_object* v_forbiddenNatModules_4219_; lean_object* v_natStructs_4220_; lean_object* v_natTypeIdOf_4221_; lean_object* v_exprToNatStructId_4222_; lean_object* v___x_4224_; uint8_t v_isShared_4225_; uint8_t v_isSharedCheck_4230_; 
v_structs_4215_ = lean_ctor_get(v_s_4214_, 0);
v_typeIdOf_4216_ = lean_ctor_get(v_s_4214_, 1);
v_exprToStructId_4217_ = lean_ctor_get(v_s_4214_, 2);
v_exprToStructIdEntries_4218_ = lean_ctor_get(v_s_4214_, 3);
v_forbiddenNatModules_4219_ = lean_ctor_get(v_s_4214_, 4);
v_natStructs_4220_ = lean_ctor_get(v_s_4214_, 5);
v_natTypeIdOf_4221_ = lean_ctor_get(v_s_4214_, 6);
v_exprToNatStructId_4222_ = lean_ctor_get(v_s_4214_, 7);
v_isSharedCheck_4230_ = !lean_is_exclusive(v_s_4214_);
if (v_isSharedCheck_4230_ == 0)
{
v___x_4224_ = v_s_4214_;
v_isShared_4225_ = v_isSharedCheck_4230_;
goto v_resetjp_4223_;
}
else
{
lean_inc(v_exprToNatStructId_4222_);
lean_inc(v_natTypeIdOf_4221_);
lean_inc(v_natStructs_4220_);
lean_inc(v_forbiddenNatModules_4219_);
lean_inc(v_exprToStructIdEntries_4218_);
lean_inc(v_exprToStructId_4217_);
lean_inc(v_typeIdOf_4216_);
lean_inc(v_structs_4215_);
lean_dec(v_s_4214_);
v___x_4224_ = lean_box(0);
v_isShared_4225_ = v_isSharedCheck_4230_;
goto v_resetjp_4223_;
}
v_resetjp_4223_:
{
lean_object* v___x_4226_; lean_object* v___x_4228_; 
v___x_4226_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getStructId_x3f_goCore_x3f_spec__0___redArg(v_natTypeIdOf_4221_, v_type_4212_, v_a_4213_);
if (v_isShared_4225_ == 0)
{
lean_ctor_set(v___x_4224_, 6, v___x_4226_);
v___x_4228_ = v___x_4224_;
goto v_reusejp_4227_;
}
else
{
lean_object* v_reuseFailAlloc_4229_; 
v_reuseFailAlloc_4229_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_4229_, 0, v_structs_4215_);
lean_ctor_set(v_reuseFailAlloc_4229_, 1, v_typeIdOf_4216_);
lean_ctor_set(v_reuseFailAlloc_4229_, 2, v_exprToStructId_4217_);
lean_ctor_set(v_reuseFailAlloc_4229_, 3, v_exprToStructIdEntries_4218_);
lean_ctor_set(v_reuseFailAlloc_4229_, 4, v_forbiddenNatModules_4219_);
lean_ctor_set(v_reuseFailAlloc_4229_, 5, v_natStructs_4220_);
lean_ctor_set(v_reuseFailAlloc_4229_, 6, v___x_4226_);
lean_ctor_set(v_reuseFailAlloc_4229_, 7, v_exprToNatStructId_4222_);
v___x_4228_ = v_reuseFailAlloc_4229_;
goto v_reusejp_4227_;
}
v_reusejp_4227_:
{
return v___x_4228_;
}
}
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_4231_, lean_object* v_k_4232_, uint8_t v_miss_4233_, size_t v_i_4234_){
_start:
{
size_t v___x_4235_; uint8_t v___x_4236_; 
v___x_4235_ = lean_array_size(v_keys_4231_);
v___x_4236_ = lean_usize_dec_lt(v_i_4234_, v___x_4235_);
if (v___x_4236_ == 0)
{
return v_miss_4233_;
}
else
{
lean_object* v_key_4237_; size_t v___x_4238_; size_t v___x_4239_; uint8_t v___x_4240_; 
v_key_4237_ = lean_array_uget_borrowed(v_keys_4231_, v_i_4234_);
v___x_4238_ = lean_ptr_addr(v_k_4232_);
v___x_4239_ = lean_ptr_addr(v_key_4237_);
v___x_4240_ = lean_usize_dec_eq(v___x_4238_, v___x_4239_);
if (v___x_4240_ == 0)
{
size_t v___x_4241_; size_t v___x_4242_; 
v___x_4241_ = ((size_t)1ULL);
v___x_4242_ = lean_usize_add(v_i_4234_, v___x_4241_);
v_i_4234_ = v___x_4242_;
goto _start;
}
else
{
return v___x_4240_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_4244_, lean_object* v_k_4245_, lean_object* v_miss_4246_, lean_object* v_i_4247_){
_start:
{
uint8_t v_miss_boxed_4248_; size_t v_i_boxed_4249_; uint8_t v_res_4250_; lean_object* v_r_4251_; 
v_miss_boxed_4248_ = lean_unbox(v_miss_4246_);
v_i_boxed_4249_ = lean_unbox_usize(v_i_4247_);
lean_dec(v_i_4247_);
v_res_4250_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_4244_, v_k_4245_, v_miss_boxed_4248_, v_i_boxed_4249_);
lean_dec_ref(v_k_4245_);
lean_dec_ref(v_keys_4244_);
v_r_4251_ = lean_box(v_res_4250_);
return v_r_4251_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0___redArg(lean_object* v_x_4252_, size_t v_x_4253_, lean_object* v_x_4254_){
_start:
{
if (lean_ptr_tag(v_x_4252_) == 0)
{
lean_object* v_es_4255_; lean_object* v___x_4256_; size_t v___x_4257_; size_t v___x_4258_; lean_object* v_j_4259_; lean_object* v___x_4260_; 
v_es_4255_ = lean_ctor_get(v_x_4252_, 0);
v___x_4256_ = lean_box(2);
v___x_4257_ = ((size_t)31ULL);
v___x_4258_ = lean_usize_land(v_x_4253_, v___x_4257_);
v_j_4259_ = lean_usize_to_nat(v___x_4258_);
v___x_4260_ = lean_array_get_borrowed(v___x_4256_, v_es_4255_, v_j_4259_);
lean_dec(v_j_4259_);
switch(lean_obj_tag(v___x_4260_))
{
case 0:
{
lean_object* v_key_4261_; size_t v___x_4262_; size_t v___x_4263_; uint8_t v___x_4264_; 
v_key_4261_ = lean_ctor_get(v___x_4260_, 0);
v___x_4262_ = lean_ptr_addr(v_x_4254_);
v___x_4263_ = lean_ptr_addr(v_key_4261_);
v___x_4264_ = lean_usize_dec_eq(v___x_4262_, v___x_4263_);
return v___x_4264_;
}
case 1:
{
lean_object* v_node_4265_; size_t v___x_4266_; size_t v___x_4267_; 
v_node_4265_ = lean_ctor_get(v___x_4260_, 0);
v___x_4266_ = ((size_t)5ULL);
v___x_4267_ = lean_usize_shift_right(v_x_4253_, v___x_4266_);
v_x_4252_ = v_node_4265_;
v_x_4253_ = v___x_4267_;
goto _start;
}
case 2:
{
uint8_t v___x_4269_; 
v___x_4269_ = 0;
return v___x_4269_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_4270_; uint8_t v___x_4271_; size_t v_i_4272_; uint8_t v___x_4273_; 
v_ks_4270_ = lean_ctor_get(v_x_4252_, 0);
v___x_4271_ = 0;
v_i_4272_ = ((size_t)0ULL);
v___x_4273_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0_spec__1___redArg(v_ks_4270_, v_x_4254_, v___x_4271_, v_i_4272_);
return v___x_4273_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_4274_, lean_object* v_x_4275_, lean_object* v_x_4276_){
_start:
{
size_t v_x_7451__boxed_4277_; uint8_t v_res_4278_; lean_object* v_r_4279_; 
v_x_7451__boxed_4277_ = lean_unbox_usize(v_x_4275_);
lean_dec(v_x_4275_);
v_res_4278_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0___redArg(v_x_4274_, v_x_7451__boxed_4277_, v_x_4276_);
lean_dec_ref(v_x_4276_);
lean_dec_ref(v_x_4274_);
v_r_4279_ = lean_box(v_res_4278_);
return v_r_4279_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0___redArg(lean_object* v_x_4280_, lean_object* v_x_4281_){
_start:
{
size_t v___x_4282_; size_t v___x_4283_; size_t v___x_4284_; uint64_t v___x_4285_; size_t v___x_4286_; uint8_t v___x_4287_; 
v___x_4282_ = lean_ptr_addr(v_x_4281_);
v___x_4283_ = ((size_t)3ULL);
v___x_4284_ = lean_usize_shift_right(v___x_4282_, v___x_4283_);
v___x_4285_ = lean_usize_to_uint64(v___x_4284_);
v___x_4286_ = lean_uint64_to_usize(v___x_4285_);
v___x_4287_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0___redArg(v_x_4280_, v___x_4286_, v_x_4281_);
return v___x_4287_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0___redArg___boxed(lean_object* v_x_4288_, lean_object* v_x_4289_){
_start:
{
uint8_t v_res_4290_; lean_object* v_r_4291_; 
v_res_4290_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0___redArg(v_x_4288_, v_x_4289_);
lean_dec_ref(v_x_4289_);
lean_dec_ref(v_x_4288_);
v_r_4291_ = lean_box(v_res_4290_);
return v_r_4291_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f(lean_object* v_type_4292_, lean_object* v_a_4293_, lean_object* v_a_4294_, lean_object* v_a_4295_, lean_object* v_a_4296_, lean_object* v_a_4297_, lean_object* v_a_4298_, lean_object* v_a_4299_, lean_object* v_a_4300_, lean_object* v_a_4301_, lean_object* v_a_4302_){
_start:
{
lean_object* v___y_4304_; uint8_t v___y_4305_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_4295_);
v___y_4304_ = _res.v0;
v___y_4305_ = _res.v1;
}
if (v___y_4305_ == 0)
{
uint8_t v_linarith_4306_; 
v_linarith_4306_ = lean_ctor_get_uint8(v___y_4304_, sizeof(void*)*19 + 24);
lean_dec(v___y_4304_);
if (v_linarith_4306_ == 0)
{
lean_object* v___x_4307_; uint8_t v_tag_4308_; 
lean_dec_ref(v_type_4292_);
v___x_4307_ = lean_box(0);
v_tag_4308_ = 0;
struct lean_results_1 _res = {v___x_4307_, v_tag_4308_};
return _res;
}
else
{
lean_object* v___y_4309_; uint8_t v___y_4310_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(v_a_4293_, v_a_4301_);
v___y_4309_ = _res.v0;
v___y_4310_ = _res.v1;
}
if (v___y_4310_ == 0)
{
lean_object* v_forbiddenNatModules_4311_; uint8_t v___x_4312_; 
v_forbiddenNatModules_4311_ = lean_ctor_get(v___y_4309_, 4);
lean_inc_ref(v_forbiddenNatModules_4311_);
lean_dec(v___y_4309_);
v___x_4312_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0___redArg(v_forbiddenNatModules_4311_, v_type_4292_);
lean_dec_ref(v_forbiddenNatModules_4311_);
if (v___x_4312_ == 0)
{
lean_object* v___y_4313_; uint8_t v___y_4314_; 
lean_inc_ref(v_type_4292_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Cutsat_isCutsatType___redArg(v_type_4292_, v_a_4295_, v_a_4300_);
v___y_4313_ = _res.v0;
v___y_4314_ = _res.v1;
}
if (v___y_4314_ == 0)
{
uint8_t v___x_4315_; 
v___x_4315_ = lean_unbox(v___y_4313_);
lean_dec(v___y_4313_);
if (v___x_4315_ == 0)
{
lean_object* v___y_4316_; uint8_t v___y_4317_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(v_a_4293_, v_a_4301_);
v___y_4316_ = _res.v0;
v___y_4317_ = _res.v1;
}
if (v___y_4317_ == 0)
{
lean_object* v_natTypeIdOf_4318_; lean_object* v___x_4319_; 
v_natTypeIdOf_4318_ = lean_ctor_get(v___y_4316_, 6);
lean_inc_ref(v_natTypeIdOf_4318_);
lean_dec(v___y_4316_);
v___x_4319_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getStructId_x3f_spec__0___redArg(v_natTypeIdOf_4318_, v_type_4292_);
lean_dec_ref(v_natTypeIdOf_4318_);
if (lean_obj_tag(v___x_4319_) == 1)
{
lean_object* v_val_4320_; uint8_t v_tag_4321_; 
lean_dec_ref(v_type_4292_);
v_val_4320_ = lean_ctor_get(v___x_4319_, 0);
lean_inc(v_val_4320_);
lean_dec_ref_known(v___x_4319_, 1);
v_tag_4321_ = 0;
struct lean_results_1 _res = {v_val_4320_, v_tag_4321_};
return _res;
}
else
{
lean_object* v___y_4322_; uint8_t v___y_4323_; 
lean_dec(v___x_4319_);
lean_inc_ref(v_type_4292_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_StructId_0__Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_go_x3f(v_type_4292_, v_a_4293_, v_a_4294_, v_a_4295_, v_a_4296_, v_a_4297_, v_a_4298_, v_a_4299_, v_a_4300_, v_a_4301_, v_a_4302_);
v___y_4322_ = _res.v0;
v___y_4323_ = _res.v1;
}
if (v___y_4323_ == 0)
{
lean_object* v___f_4324_; lean_object* v___x_4325_; lean_object* v___y_4326_; uint8_t v___y_4327_; 
lean_inc(v___y_4322_);
v___f_4324_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f___lam__0), 3, 2);
lean_closure_set(v___f_4324_, 0, v_type_4292_);
lean_closure_set(v___f_4324_, 1, v___y_4322_);
v___x_4325_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_4325_, v___f_4324_, v_a_4293_);
v___y_4326_ = _res.v0;
v___y_4327_ = _res.v1;
}
if (v___y_4327_ == 0)
{
uint8_t v_tag_4328_; 
lean_dec(v___y_4326_);
v_tag_4328_ = 0;
struct lean_results_1 _res = {v___y_4322_, v_tag_4328_};
return _res;
}
else
{
uint8_t v_tag_4329_; 
lean_dec(v___y_4322_);
v_tag_4329_ = 1;
struct lean_results_1 _res = {v___y_4326_, v_tag_4329_};
return _res;
}
}
else
{
lean_dec_ref(v_type_4292_);
struct lean_results_1 _res = {v___y_4322_, v___y_4323_};
return _res;
}
}
}
else
{
uint8_t v_tag_4330_; 
lean_dec_ref(v_type_4292_);
v_tag_4330_ = 1;
struct lean_results_1 _res = {v___y_4316_, v_tag_4330_};
return _res;
}
}
else
{
lean_object* v___x_4331_; uint8_t v_tag_4332_; 
lean_dec_ref(v_type_4292_);
v___x_4331_ = lean_box(0);
v_tag_4332_ = 0;
struct lean_results_1 _res = {v___x_4331_, v_tag_4332_};
return _res;
}
}
else
{
uint8_t v_tag_4333_; 
lean_dec_ref(v_type_4292_);
v_tag_4333_ = 1;
struct lean_results_1 _res = {v___y_4313_, v_tag_4333_};
return _res;
}
}
else
{
lean_object* v___x_4334_; uint8_t v_tag_4335_; 
lean_dec_ref(v_type_4292_);
v___x_4334_ = lean_box(0);
v_tag_4335_ = 0;
struct lean_results_1 _res = {v___x_4334_, v_tag_4335_};
return _res;
}
}
else
{
uint8_t v_tag_4336_; 
lean_dec_ref(v_type_4292_);
v_tag_4336_ = 1;
struct lean_results_1 _res = {v___y_4309_, v_tag_4336_};
return _res;
}
}
}
else
{
uint8_t v_tag_4337_; 
lean_dec_ref(v_type_4292_);
v_tag_4337_ = 1;
struct lean_results_1 _res = {v___y_4304_, v_tag_4337_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f___boxed(lean_object* v_type_4338_, lean_object* v_a_4339_, lean_object* v_a_4340_, lean_object* v_a_4341_, lean_object* v_a_4342_, lean_object* v_a_4343_, lean_object* v_a_4344_, lean_object* v_a_4345_, lean_object* v_a_4346_, lean_object* v_a_4347_, lean_object* v_a_4348_, lean_object* v_a_4349_){
_start:
{
lean_object* v_res_4350_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f(v_type_4338_, v_a_4339_, v_a_4340_, v_a_4341_, v_a_4342_, v_a_4343_, v_a_4344_, v_a_4345_, v_a_4346_, v_a_4347_, v_a_4348_);
v_res_4350_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4350_, 0, _res.v0);
}
lean_dec(v_a_4348_);
lean_dec_ref(v_a_4347_);
lean_dec(v_a_4346_);
lean_dec_ref(v_a_4345_);
lean_dec(v_a_4344_);
lean_dec_ref(v_a_4343_);
lean_dec(v_a_4342_);
lean_dec_ref(v_a_4341_);
lean_dec(v_a_4340_);
lean_dec(v_a_4339_);
return v_res_4350_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0(lean_object* v_00_u03b2_4351_, lean_object* v_x_4352_, lean_object* v_x_4353_){
_start:
{
uint8_t v___x_4354_; 
v___x_4354_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0___redArg(v_x_4352_, v_x_4353_);
return v___x_4354_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0___boxed(lean_object* v_00_u03b2_4355_, lean_object* v_x_4356_, lean_object* v_x_4357_){
_start:
{
uint8_t v_res_4358_; lean_object* v_r_4359_; 
v_res_4358_ = l_Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0(v_00_u03b2_4355_, v_x_4356_, v_x_4357_);
lean_dec_ref(v_x_4357_);
lean_dec_ref(v_x_4356_);
v_r_4359_ = lean_box(v_res_4358_);
return v_r_4359_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0(lean_object* v_00_u03b2_4360_, lean_object* v_x_4361_, size_t v_x_4362_, lean_object* v_x_4363_){
_start:
{
uint8_t v___x_4364_; 
v___x_4364_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0___redArg(v_x_4361_, v_x_4362_, v_x_4363_);
return v___x_4364_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_4365_, lean_object* v_x_4366_, lean_object* v_x_4367_, lean_object* v_x_4368_){
_start:
{
size_t v_x_7609__boxed_4369_; uint8_t v_res_4370_; lean_object* v_r_4371_; 
v_x_7609__boxed_4369_ = lean_unbox_usize(v_x_4367_);
lean_dec(v_x_4367_);
v_res_4370_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0(v_00_u03b2_4365_, v_x_4366_, v_x_7609__boxed_4369_, v_x_4368_);
lean_dec_ref(v_x_4368_);
lean_dec_ref(v_x_4366_);
v_r_4371_ = lean_box(v_res_4370_);
return v_r_4371_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_4372_, lean_object* v_keys_4373_, lean_object* v_vals_4374_, lean_object* v_heq_4375_, lean_object* v_k_4376_, uint8_t v_miss_4377_, size_t v_i_4378_){
_start:
{
uint8_t v___x_4379_; 
v___x_4379_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_4373_, v_k_4376_, v_miss_4377_, v_i_4378_);
return v___x_4379_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_4380_, lean_object* v_keys_4381_, lean_object* v_vals_4382_, lean_object* v_heq_4383_, lean_object* v_k_4384_, lean_object* v_miss_4385_, lean_object* v_i_4386_){
_start:
{
uint8_t v_miss_boxed_4387_; size_t v_i_boxed_4388_; uint8_t v_res_4389_; lean_object* v_r_4390_; 
v_miss_boxed_4387_ = lean_unbox(v_miss_4385_);
v_i_boxed_4388_ = lean_unbox_usize(v_i_4386_);
lean_dec(v_i_4386_);
v_res_4389_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_Meta_Grind_Arith_Linear_getNatStructId_x3f_spec__0_spec__0_spec__1(v_00_u03b2_4380_, v_keys_4381_, v_vals_4382_, v_heq_4383_, v_k_4384_, v_miss_boxed_4387_, v_i_boxed_4388_);
lean_dec_ref(v_k_4384_);
lean_dec_ref(v_vals_4382_);
lean_dec_ref(v_keys_4381_);
v_r_4390_ = lean_box(v_res_4389_);
return v_r_4390_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Var(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Insts(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Module_Envelope(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_StructId(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Var(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Insts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Module_Envelope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_StructId(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Var(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_Insts(uint8_t builtin);
lean_object* initialize_Init_Grind_Module_Envelope(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_StructId(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Cutsat_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_RingId(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_Var(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_Insts(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Module_Envelope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_StructId(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_StructId(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Linear_StructId(builtin);
}
#ifdef __cplusplus
}
#endif
