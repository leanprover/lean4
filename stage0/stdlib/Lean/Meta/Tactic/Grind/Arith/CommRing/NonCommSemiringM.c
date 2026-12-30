// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.CommRing.NonCommSemiringM
// Imports: public import Lean.Meta.Tactic.Grind.Arith.CommRing.SemiringM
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
extern lean_object* l_Lean_Core_instMonadQuotationCoreM;
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadFunctor___aux__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadLift___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadFunctor___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_instAddMessageContextMetaM;
lean_object* l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Sym_Arith_arithExt;
struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_CommRing_ringExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instMonadExceptOfExceptionCoreM;
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_alreadyInternalized___redArg(lean_object*, lean_object*);
lean_object* l_Lean_throwError___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_CommRing_mkSVarCore___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_instMonadEIO___redArg();
lean_object* l_Lean_Meta_Grind_Arith_CommRing_State_getNCSemiring(lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default;
lean_object* l_Array_rightpad___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Arith_getArithState___redArg(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_instMonadLiftT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instMonadMetaM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_instMonadLiftTOfMonadLift___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___closed__0_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__1___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___closed__0_value),((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___closed__1_value)}};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___closed__2_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "`grind` internal error, invalid semiringId"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringNonCommSemiringM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringNonCommSemiringM___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringNonCommSemiringM___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringNonCommSemiringM___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringNonCommSemiringM___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringNonCommSemiringM;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiringState___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiringState___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiringState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiringState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM___closed__1;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM;
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "expression in two different semirings"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommSemiringM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommSemiringM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommSemiringM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommSemiringM___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommSemiringM___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommSemiringM___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommSemiringM = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommSemiringM___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "`grind` internal error, semiring term has not been internalized"};
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0___boxed(lean_object**);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__0;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__1;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__2_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__3_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__4_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instMonadMetaM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__5_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadLift___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__6_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__7;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__8;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__9;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__10;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__11;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__12;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__13;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__14;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__15;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__16;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__17;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__18;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__19;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__20;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__21;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__22;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__23;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__24;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__25;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__26;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__27;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__28;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__29;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__30;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__31_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__31;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__32_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__32;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__33_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__33;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_ReaderT_instMonadFunctor___redArg___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__34 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__34_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_instMonadFunctor___aux__1___boxed, .m_arity = 7, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__35 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__35_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*3, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 3, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__36 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__36_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__37_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__37;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__38_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__38;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__39_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__39;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__40;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__41_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__41;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__42_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__42;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__43_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__43;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__44_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__44;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__45_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__45;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__46_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftT___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__46 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__46_value;
static const lean_closure_object l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instMonadLiftTOfMonadLift___redArg___lam__0, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__46_value),((lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__6_value)} };
static const lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__47 = (const lean_object*)&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__47_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__48_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__48;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__49_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__49;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__50_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__50;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__51_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__51;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__52_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__52;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__53_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__53;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__54_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__54;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_run___redArg(lean_object* v_semiringId_1_, lean_object* v_x_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_14_; 
lean_inc(v_a_12_);
lean_inc_ref(v_a_11_);
lean_inc(v_a_10_);
lean_inc_ref(v_a_9_);
lean_inc(v_a_8_);
lean_inc_ref(v_a_7_);
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
lean_inc(v_a_3_);
v___x_14_ = lean_apply_12(v_x_2_, v_semiringId_1_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_, v_a_12_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_14_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_14_);
lean_dec_ref(v___x_14_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_run___redArg___boxed(lean_object* v_semiringId_15_, lean_object* v_x_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_){
_start:
{
lean_object* v_res_28_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_run___redArg(v_semiringId_15_, v_x_16_, v_a_17_, v_a_18_, v_a_19_, v_a_20_, v_a_21_, v_a_22_, v_a_23_, v_a_24_, v_a_25_, v_a_26_);
v_res_28_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_28_, 0, _res.v0);
}
lean_dec(v_a_26_);
lean_dec_ref(v_a_25_);
lean_dec(v_a_24_);
lean_dec_ref(v_a_23_);
lean_dec(v_a_22_);
lean_dec_ref(v_a_21_);
lean_dec(v_a_20_);
lean_dec_ref(v_a_19_);
lean_dec(v_a_18_);
lean_dec(v_a_17_);
return v_res_28_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_run(lean_object* v_00_u03b1_29_, lean_object* v_semiringId_30_, lean_object* v_x_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
lean_object* v___x_43_; 
lean_inc(v_a_41_);
lean_inc_ref(v_a_40_);
lean_inc(v_a_39_);
lean_inc_ref(v_a_38_);
lean_inc(v_a_37_);
lean_inc_ref(v_a_36_);
lean_inc(v_a_35_);
lean_inc_ref(v_a_34_);
lean_inc(v_a_33_);
lean_inc(v_a_32_);
v___x_43_ = lean_apply_12(v_x_31_, v_semiringId_30_, v_a_32_, v_a_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_43_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_43_);
lean_dec_ref(v___x_43_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_run___boxed(lean_object* v_00_u03b1_44_, lean_object* v_semiringId_45_, lean_object* v_x_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_){
_start:
{
lean_object* v_res_58_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_run(v_00_u03b1_44_, v_semiringId_45_, v_x_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec(v_a_56_);
lean_dec_ref(v_a_55_);
lean_dec(v_a_54_);
lean_dec_ref(v_a_53_);
lean_dec(v_a_52_);
lean_dec_ref(v_a_51_);
lean_dec(v_a_50_);
lean_dec_ref(v_a_49_);
lean_dec(v_a_48_);
lean_dec(v_a_47_);
return v_res_58_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__0(lean_object* v_e_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_){
_start:
{
lean_object* v___y_72_; uint8_t v___y_73_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v_e_59_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_);
v___y_72_ = _res.v0;
v___y_73_ = _res.v1;
}
if (v___y_73_ == 0)
{
return l_Lean_Meta_Sym_shareCommon(v___y_72_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_);
}
else
{
struct lean_results_1 _res = {v___y_72_, v___y_73_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__0___boxed(lean_object* v_e_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_){
_start:
{
lean_object* v_res_89_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__0(v_e_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_, v___y_87_);
v_res_89_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_89_, 0, _res.v0);
}
lean_dec(v___y_87_);
lean_dec_ref(v___y_86_);
lean_dec(v___y_85_);
lean_dec_ref(v___y_84_);
lean_dec(v___y_83_);
lean_dec_ref(v___y_82_);
lean_dec(v___y_81_);
lean_dec_ref(v___y_80_);
lean_dec(v___y_79_);
lean_dec(v___y_78_);
lean_dec(v___y_77_);
return v_res_89_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__1(lean_object* v_e_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_){
_start:
{
return l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_e_90_, v___y_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__1___boxed(lean_object* v_e_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_){
_start:
{
lean_object* v_res_118_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_instMonadCanonNonCommSemiringM___lam__1(v_e_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_, v___y_116_);
v_res_118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_118_, 0, _res.v0);
}
lean_dec(v___y_116_);
lean_dec_ref(v___y_115_);
lean_dec(v___y_114_);
lean_dec_ref(v___y_113_);
lean_dec(v___y_112_);
lean_dec_ref(v___y_111_);
lean_dec(v___y_110_);
lean_dec_ref(v___y_109_);
lean_dec(v___y_108_);
lean_dec(v___y_107_);
lean_dec(v___y_106_);
return v_res_118_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0_spec__0(lean_object* v_msgData_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_){
_start:
{
lean_object* v___x_131_; lean_object* v_env_132_; uint8_t v___x_133_; lean_object* v_env_134_; lean_object* v___x_135_; lean_object* v_toCold_136_; lean_object* v_mctx_137_; lean_object* v_lctx_138_; lean_object* v_options_139_; lean_object* v___x_140_; lean_object* v___x_141_; uint8_t v_tag_142_; 
v___x_131_ = lean_st_ref_get(v___y_129_);
v_env_132_ = lean_ctor_get(v___x_131_, 0);
lean_inc_ref(v_env_132_);
lean_dec(v___x_131_);
v___x_133_ = 0;
v_env_134_ = l_Lean_Environment_setRecordingDeps(v_env_132_, v___x_133_);
v___x_135_ = lean_st_ref_get(v___y_127_);
v_toCold_136_ = lean_ctor_get(v___y_128_, 0);
v_mctx_137_ = lean_ctor_get(v___x_135_, 0);
lean_inc_ref(v_mctx_137_);
lean_dec(v___x_135_);
v_lctx_138_ = lean_ctor_get(v___y_126_, 2);
v_options_139_ = lean_ctor_get(v_toCold_136_, 2);
lean_inc_ref(v_options_139_);
lean_inc_ref(v_lctx_138_);
v___x_140_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_140_, 0, v_env_134_);
lean_ctor_set(v___x_140_, 1, v_mctx_137_);
lean_ctor_set(v___x_140_, 2, v_lctx_138_);
lean_ctor_set(v___x_140_, 3, v_options_139_);
v___x_141_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_141_, 0, v___x_140_);
lean_ctor_set(v___x_141_, 1, v_msgData_125_);
v_tag_142_ = 0;
struct lean_results_1 _res = {v___x_141_, v_tag_142_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0_spec__0___boxed(lean_object* v_msgData_143_, lean_object* v___y_144_, lean_object* v___y_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_){
_start:
{
lean_object* v_res_149_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0_spec__0(v_msgData_143_, v___y_144_, v___y_145_, v___y_146_, v___y_147_);
v_res_149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_149_, 0, _res.v0);
}
lean_dec(v___y_147_);
lean_dec_ref(v___y_146_);
lean_dec(v___y_145_);
lean_dec_ref(v___y_144_);
return v_res_149_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0___redArg(lean_object* v_msg_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_){
_start:
{
lean_object* v_ref_156_; lean_object* v___y_157_; uint8_t v___y_158_; lean_object* v___x_159_; uint8_t v_tag_160_; 
v_ref_156_ = lean_ctor_get(v___y_153_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0_spec__0(v_msg_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_);
v___y_157_ = _res.v0;
v___y_158_ = _res.v1;
}
lean_inc(v_ref_156_);
v___x_159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_159_, 0, v_ref_156_);
lean_ctor_set(v___x_159_, 1, v___y_157_);
v_tag_160_ = 1;
struct lean_results_1 _res = {v___x_159_, v_tag_160_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0___redArg___boxed(lean_object* v_msg_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_){
_start:
{
lean_object* v_res_167_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0___redArg(v_msg_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_);
v_res_167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_167_, 0, _res.v0);
}
lean_dec(v___y_165_);
lean_dec_ref(v___y_164_);
lean_dec(v___y_163_);
lean_dec_ref(v___y_162_);
return v_res_167_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring___closed__1(void){
_start:
{
lean_object* v___x_169_; lean_object* v___x_170_; 
v___x_169_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring___closed__0));
v___x_170_ = l_Lean_stringToMessageData(v___x_169_);
return v___x_170_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring(lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_){
_start:
{
lean_object* v___y_183_; uint8_t v___y_184_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_177_, v_a_180_);
v___y_183_ = _res.v0;
v___y_184_ = _res.v1;
}
if (v___y_184_ == 0)
{
lean_object* v_ncSemirings_185_; lean_object* v___x_186_; uint8_t v___x_187_; 
v_ncSemirings_185_ = lean_ctor_get(v___y_183_, 4);
lean_inc_ref(v_ncSemirings_185_);
lean_dec(v___y_183_);
v___x_186_ = lean_array_get_size(v_ncSemirings_185_);
v___x_187_ = lean_nat_dec_lt(v_a_171_, v___x_186_);
if (v___x_187_ == 0)
{
lean_object* v___x_188_; 
lean_dec_ref(v_ncSemirings_185_);
v___x_188_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0___redArg(v___x_188_, v_a_178_, v_a_179_, v_a_180_, v_a_181_);
}
else
{
lean_object* v___x_191_; uint8_t v_tag_192_; 
v___x_191_ = lean_array_fget(v_ncSemirings_185_, v_a_171_);
lean_dec_ref(v_ncSemirings_185_);
v_tag_192_ = 0;
struct lean_results_1 _res = {v___x_191_, v_tag_192_};
return _res;
}
}
else
{
uint8_t v_tag_193_; 
v_tag_193_ = 1;
struct lean_results_1 _res = {v___y_183_, v_tag_193_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring___boxed(lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_){
_start:
{
lean_object* v_res_206_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring(v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_, v_a_202_, v_a_203_, v_a_204_);
v_res_206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_206_, 0, _res.v0);
}
lean_dec(v_a_204_);
lean_dec_ref(v_a_203_);
lean_dec(v_a_202_);
lean_dec_ref(v_a_201_);
lean_dec(v_a_200_);
lean_dec_ref(v_a_199_);
lean_dec(v_a_198_);
lean_dec_ref(v_a_197_);
lean_dec(v_a_196_);
lean_dec(v_a_195_);
lean_dec(v_a_194_);
return v_res_206_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0(lean_object* v_00_u03b1_207_, lean_object* v_msg_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0___redArg(v_msg_208_, v___y_216_, v___y_217_, v___y_218_, v___y_219_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0___boxed(lean_object* v_00_u03b1_223_, lean_object* v_msg_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v___y_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_){
_start:
{
lean_object* v_res_237_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring_spec__0(v_00_u03b1_223_, v_msg_224_, v___y_225_, v___y_226_, v___y_227_, v___y_228_, v___y_229_, v___y_230_, v___y_231_, v___y_232_, v___y_233_, v___y_234_, v___y_235_);
v_res_237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_237_, 0, _res.v0);
}
lean_dec(v___y_235_);
lean_dec_ref(v___y_234_);
lean_dec(v___y_233_);
lean_dec_ref(v___y_232_);
lean_dec(v___y_231_);
lean_dec_ref(v___y_230_);
lean_dec(v___y_229_);
lean_dec_ref(v___y_228_);
lean_dec(v___y_227_);
lean_dec(v___y_226_);
lean_dec(v___y_225_);
return v_res_237_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___redArg___lam__0(lean_object* v_a_238_, lean_object* v_f_239_, lean_object* v_s_240_){
_start:
{
lean_object* v_exp_241_; lean_object* v_rings_242_; lean_object* v_semirings_243_; lean_object* v_ncRings_244_; lean_object* v_ncSemirings_245_; lean_object* v_typeClassify_246_; lean_object* v_orders_247_; lean_object* v_typeOrderClassify_248_; lean_object* v_modules_249_; lean_object* v_typeModuleClassify_250_; lean_object* v___x_251_; uint8_t v___x_252_; 
v_exp_241_ = lean_ctor_get(v_s_240_, 0);
v_rings_242_ = lean_ctor_get(v_s_240_, 1);
v_semirings_243_ = lean_ctor_get(v_s_240_, 2);
v_ncRings_244_ = lean_ctor_get(v_s_240_, 3);
v_ncSemirings_245_ = lean_ctor_get(v_s_240_, 4);
v_typeClassify_246_ = lean_ctor_get(v_s_240_, 5);
v_orders_247_ = lean_ctor_get(v_s_240_, 6);
v_typeOrderClassify_248_ = lean_ctor_get(v_s_240_, 7);
v_modules_249_ = lean_ctor_get(v_s_240_, 8);
v_typeModuleClassify_250_ = lean_ctor_get(v_s_240_, 9);
v___x_251_ = lean_array_get_size(v_ncSemirings_245_);
v___x_252_ = lean_nat_dec_lt(v_a_238_, v___x_251_);
if (v___x_252_ == 0)
{
lean_dec_ref(v_f_239_);
return v_s_240_;
}
else
{
lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_265_; 
lean_inc_ref(v_typeModuleClassify_250_);
lean_inc_ref(v_modules_249_);
lean_inc_ref(v_typeOrderClassify_248_);
lean_inc_ref(v_orders_247_);
lean_inc_ref(v_typeClassify_246_);
lean_inc_ref(v_ncSemirings_245_);
lean_inc_ref(v_ncRings_244_);
lean_inc_ref(v_semirings_243_);
lean_inc_ref(v_rings_242_);
lean_inc(v_exp_241_);
v_isSharedCheck_265_ = !lean_is_exclusive(v_s_240_);
if (v_isSharedCheck_265_ == 0)
{
lean_object* v_unused_266_; lean_object* v_unused_267_; lean_object* v_unused_268_; lean_object* v_unused_269_; lean_object* v_unused_270_; lean_object* v_unused_271_; lean_object* v_unused_272_; lean_object* v_unused_273_; lean_object* v_unused_274_; lean_object* v_unused_275_; 
v_unused_266_ = lean_ctor_get(v_s_240_, 9);
lean_dec(v_unused_266_);
v_unused_267_ = lean_ctor_get(v_s_240_, 8);
lean_dec(v_unused_267_);
v_unused_268_ = lean_ctor_get(v_s_240_, 7);
lean_dec(v_unused_268_);
v_unused_269_ = lean_ctor_get(v_s_240_, 6);
lean_dec(v_unused_269_);
v_unused_270_ = lean_ctor_get(v_s_240_, 5);
lean_dec(v_unused_270_);
v_unused_271_ = lean_ctor_get(v_s_240_, 4);
lean_dec(v_unused_271_);
v_unused_272_ = lean_ctor_get(v_s_240_, 3);
lean_dec(v_unused_272_);
v_unused_273_ = lean_ctor_get(v_s_240_, 2);
lean_dec(v_unused_273_);
v_unused_274_ = lean_ctor_get(v_s_240_, 1);
lean_dec(v_unused_274_);
v_unused_275_ = lean_ctor_get(v_s_240_, 0);
lean_dec(v_unused_275_);
v___x_254_ = v_s_240_;
v_isShared_255_ = v_isSharedCheck_265_;
goto v_resetjp_253_;
}
else
{
lean_dec(v_s_240_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_265_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
lean_object* v_xs_256_; lean_object* v_v_257_; lean_object* v___x_258_; lean_object* v_xs_x27_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_263_; 
v_xs_256_ = lean_ensure_exclusive_array(v_ncSemirings_245_);
v_v_257_ = lean_array_fget_borrowed(v_xs_256_, v_a_238_);
v___x_258_ = lean_box(0);
v_xs_x27_259_ = lean_array_fset_exclusive_no_dec(v_xs_256_, v_a_238_, v___x_258_);
v___x_260_ = lean_apply_1(v_f_239_, v_v_257_);
v___x_261_ = lean_array_fset(v_xs_x27_259_, v_a_238_, v___x_260_);
if (v_isShared_255_ == 0)
{
lean_ctor_set(v___x_254_, 4, v___x_261_);
v___x_263_ = v___x_254_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_264_; 
v_reuseFailAlloc_264_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_264_, 0, v_exp_241_);
lean_ctor_set(v_reuseFailAlloc_264_, 1, v_rings_242_);
lean_ctor_set(v_reuseFailAlloc_264_, 2, v_semirings_243_);
lean_ctor_set(v_reuseFailAlloc_264_, 3, v_ncRings_244_);
lean_ctor_set(v_reuseFailAlloc_264_, 4, v___x_261_);
lean_ctor_set(v_reuseFailAlloc_264_, 5, v_typeClassify_246_);
lean_ctor_set(v_reuseFailAlloc_264_, 6, v_orders_247_);
lean_ctor_set(v_reuseFailAlloc_264_, 7, v_typeOrderClassify_248_);
lean_ctor_set(v_reuseFailAlloc_264_, 8, v_modules_249_);
lean_ctor_set(v_reuseFailAlloc_264_, 9, v_typeModuleClassify_250_);
v___x_263_ = v_reuseFailAlloc_264_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
return v___x_263_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___redArg___lam__0___boxed(lean_object* v_a_276_, lean_object* v_f_277_, lean_object* v_s_278_){
_start:
{
lean_object* v_res_279_; 
v_res_279_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___redArg___lam__0(v_a_276_, v_f_277_, v_s_278_);
lean_dec(v_a_276_);
return v_res_279_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___redArg(lean_object* v_f_280_, lean_object* v_a_281_, lean_object* v_a_282_){
_start:
{
lean_object* v___f_284_; lean_object* v___x_285_; 
lean_inc(v_a_281_);
v___f_284_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_284_, 0, v_a_281_);
lean_closure_set(v___f_284_, 1, v_f_280_);
v___x_285_ = l_Lean_Meta_Sym_Arith_arithExt;
return l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_285_, v___f_284_, v_a_282_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___redArg___boxed(lean_object* v_f_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_){
_start:
{
lean_object* v_res_292_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___redArg(v_f_288_, v_a_289_, v_a_290_);
v_res_292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_292_, 0, _res.v0);
}
lean_dec(v_a_290_);
lean_dec(v_a_289_);
return v_res_292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring(lean_object* v_f_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___redArg(v_f_293_, v_a_294_, v_a_300_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring___boxed(lean_object* v_f_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_){
_start:
{
lean_object* v_res_321_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiring(v_f_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_, v_a_313_, v_a_314_, v_a_315_, v_a_316_, v_a_317_, v_a_318_, v_a_319_);
v_res_321_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_321_, 0, _res.v0);
}
lean_dec(v_a_319_);
lean_dec_ref(v_a_318_);
lean_dec(v_a_317_);
lean_dec_ref(v_a_316_);
lean_dec(v_a_315_);
lean_dec_ref(v_a_314_);
lean_dec(v_a_313_);
lean_dec_ref(v_a_312_);
lean_dec(v_a_311_);
lean_dec(v_a_310_);
lean_dec(v_a_309_);
return v_res_321_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringNonCommSemiringM___closed__1(void){
_start:
{
lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; 
v___x_323_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringNonCommSemiringM___closed__0));
v___x_324_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiring___boxed), 12, 0);
v___x_325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_325_, 0, v___x_324_);
lean_ctor_set(v___x_325_, 1, v___x_323_);
return v___x_325_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringNonCommSemiringM(void){
_start:
{
lean_object* v___x_326_; 
v___x_326_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringNonCommSemiringM___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringNonCommSemiringM___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringNonCommSemiringM___closed__1);
return v___x_326_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiringState___redArg(lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_){
_start:
{
lean_object* v___y_331_; uint8_t v___y_332_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(v_a_328_, v_a_329_);
v___y_331_ = _res.v0;
v___y_332_ = _res.v1;
}
if (v___y_332_ == 0)
{
lean_object* v___x_333_; uint8_t v_tag_334_; 
v___x_333_ = l_Lean_Meta_Grind_Arith_CommRing_State_getNCSemiring(v___y_331_, v_a_327_);
lean_dec(v___y_331_);
v_tag_334_ = 0;
struct lean_results_1 _res = {v___x_333_, v_tag_334_};
return _res;
}
else
{
uint8_t v_tag_335_; 
v_tag_335_ = 1;
struct lean_results_1 _res = {v___y_331_, v_tag_335_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiringState___redArg___boxed(lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_){
_start:
{
lean_object* v_res_340_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiringState___redArg(v_a_336_, v_a_337_, v_a_338_);
v_res_340_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_340_, 0, _res.v0);
}
lean_dec_ref(v_a_338_);
lean_dec(v_a_337_);
lean_dec(v_a_336_);
return v_res_340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiringState(lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiringState___redArg(v_a_341_, v_a_342_, v_a_350_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiringState___boxed(lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_){
_start:
{
lean_object* v_res_367_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiringState(v_a_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_, v_a_360_, v_a_361_, v_a_362_, v_a_363_, v_a_364_, v_a_365_);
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
lean_dec(v_a_355_);
return v_res_367_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg___lam__0(lean_object* v_a_368_, lean_object* v_f_369_, lean_object* v_s_370_){
_start:
{
lean_object* v_rings_371_; lean_object* v_exprToRingId_372_; lean_object* v_semirings_373_; lean_object* v_exprToSemiringId_374_; lean_object* v_ncRings_375_; lean_object* v_exprToNCRingId_376_; lean_object* v_ncSemirings_377_; lean_object* v_exprToNCSemiringId_378_; lean_object* v_steps_379_; uint8_t v_reportedMaxDegreeIssue_380_; lean_object* v___x_382_; uint8_t v_isShared_383_; uint8_t v_isSharedCheck_402_; 
v_rings_371_ = lean_ctor_get(v_s_370_, 0);
v_exprToRingId_372_ = lean_ctor_get(v_s_370_, 1);
v_semirings_373_ = lean_ctor_get(v_s_370_, 2);
v_exprToSemiringId_374_ = lean_ctor_get(v_s_370_, 3);
v_ncRings_375_ = lean_ctor_get(v_s_370_, 4);
v_exprToNCRingId_376_ = lean_ctor_get(v_s_370_, 5);
v_ncSemirings_377_ = lean_ctor_get(v_s_370_, 6);
v_exprToNCSemiringId_378_ = lean_ctor_get(v_s_370_, 7);
v_steps_379_ = lean_ctor_get(v_s_370_, 8);
v_reportedMaxDegreeIssue_380_ = lean_ctor_get_uint8(v_s_370_, sizeof(void*)*9);
v_isSharedCheck_402_ = !lean_is_exclusive(v_s_370_);
if (v_isSharedCheck_402_ == 0)
{
v___x_382_ = v_s_370_;
v_isShared_383_ = v_isSharedCheck_402_;
goto v_resetjp_381_;
}
else
{
lean_inc(v_steps_379_);
lean_inc(v_exprToNCSemiringId_378_);
lean_inc(v_ncSemirings_377_);
lean_inc(v_exprToNCRingId_376_);
lean_inc(v_ncRings_375_);
lean_inc(v_exprToSemiringId_374_);
lean_inc(v_semirings_373_);
lean_inc(v_exprToRingId_372_);
lean_inc(v_rings_371_);
lean_dec(v_s_370_);
v___x_382_ = lean_box(0);
v_isShared_383_ = v_isSharedCheck_402_;
goto v_resetjp_381_;
}
v_resetjp_381_:
{
lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; uint8_t v___x_389_; 
v___x_384_ = lean_unsigned_to_nat(1u);
v___x_385_ = lean_nat_add(v_a_368_, v___x_384_);
v___x_386_ = l_Lean_Meta_Grind_Arith_CommRing_instInhabitedSemiringState_default;
v___x_387_ = l_Array_rightpad___redArg(v___x_385_, v___x_386_, v_ncSemirings_377_);
lean_dec(v___x_385_);
v___x_388_ = lean_array_get_size(v___x_387_);
v___x_389_ = lean_nat_dec_lt(v_a_368_, v___x_388_);
if (v___x_389_ == 0)
{
lean_object* v___x_391_; 
lean_dec_ref(v_f_369_);
if (v_isShared_383_ == 0)
{
lean_ctor_set(v___x_382_, 6, v___x_387_);
v___x_391_ = v___x_382_;
goto v_reusejp_390_;
}
else
{
lean_object* v_reuseFailAlloc_392_; 
v_reuseFailAlloc_392_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_392_, 0, v_rings_371_);
lean_ctor_set(v_reuseFailAlloc_392_, 1, v_exprToRingId_372_);
lean_ctor_set(v_reuseFailAlloc_392_, 2, v_semirings_373_);
lean_ctor_set(v_reuseFailAlloc_392_, 3, v_exprToSemiringId_374_);
lean_ctor_set(v_reuseFailAlloc_392_, 4, v_ncRings_375_);
lean_ctor_set(v_reuseFailAlloc_392_, 5, v_exprToNCRingId_376_);
lean_ctor_set(v_reuseFailAlloc_392_, 6, v___x_387_);
lean_ctor_set(v_reuseFailAlloc_392_, 7, v_exprToNCSemiringId_378_);
lean_ctor_set(v_reuseFailAlloc_392_, 8, v_steps_379_);
lean_ctor_set_uint8(v_reuseFailAlloc_392_, sizeof(void*)*9, v_reportedMaxDegreeIssue_380_);
v___x_391_ = v_reuseFailAlloc_392_;
goto v_reusejp_390_;
}
v_reusejp_390_:
{
return v___x_391_;
}
}
else
{
lean_object* v_xs_393_; lean_object* v_v_394_; lean_object* v___x_395_; lean_object* v_xs_x27_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_400_; 
v_xs_393_ = lean_ensure_exclusive_array(v___x_387_);
v_v_394_ = lean_array_fget_borrowed(v_xs_393_, v_a_368_);
v___x_395_ = lean_box(0);
v_xs_x27_396_ = lean_array_fset_exclusive_no_dec(v_xs_393_, v_a_368_, v___x_395_);
v___x_397_ = lean_apply_1(v_f_369_, v_v_394_);
v___x_398_ = lean_array_fset(v_xs_x27_396_, v_a_368_, v___x_397_);
if (v_isShared_383_ == 0)
{
lean_ctor_set(v___x_382_, 6, v___x_398_);
v___x_400_ = v___x_382_;
goto v_reusejp_399_;
}
else
{
lean_object* v_reuseFailAlloc_401_; 
v_reuseFailAlloc_401_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_401_, 0, v_rings_371_);
lean_ctor_set(v_reuseFailAlloc_401_, 1, v_exprToRingId_372_);
lean_ctor_set(v_reuseFailAlloc_401_, 2, v_semirings_373_);
lean_ctor_set(v_reuseFailAlloc_401_, 3, v_exprToSemiringId_374_);
lean_ctor_set(v_reuseFailAlloc_401_, 4, v_ncRings_375_);
lean_ctor_set(v_reuseFailAlloc_401_, 5, v_exprToNCRingId_376_);
lean_ctor_set(v_reuseFailAlloc_401_, 6, v___x_398_);
lean_ctor_set(v_reuseFailAlloc_401_, 7, v_exprToNCSemiringId_378_);
lean_ctor_set(v_reuseFailAlloc_401_, 8, v_steps_379_);
lean_ctor_set_uint8(v_reuseFailAlloc_401_, sizeof(void*)*9, v_reportedMaxDegreeIssue_380_);
v___x_400_ = v_reuseFailAlloc_401_;
goto v_reusejp_399_;
}
v_reusejp_399_:
{
return v___x_400_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg___lam__0___boxed(lean_object* v_a_403_, lean_object* v_f_404_, lean_object* v_s_405_){
_start:
{
lean_object* v_res_406_; 
v_res_406_ = l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg___lam__0(v_a_403_, v_f_404_, v_s_405_);
lean_dec(v_a_403_);
return v_res_406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg(lean_object* v_f_407_, lean_object* v_a_408_, lean_object* v_a_409_){
_start:
{
lean_object* v___f_411_; lean_object* v___x_412_; 
lean_inc(v_a_408_);
v___f_411_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_411_, 0, v_a_408_);
lean_closure_set(v___f_411_, 1, v_f_407_);
v___x_412_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_412_, v___f_411_, v_a_409_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg___boxed(lean_object* v_f_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_){
_start:
{
lean_object* v_res_419_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg(v_f_415_, v_a_416_, v_a_417_);
v_res_419_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_419_, 0, _res.v0);
}
lean_dec(v_a_417_);
lean_dec(v_a_416_);
return v_res_419_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState(lean_object* v_f_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___redArg(v_f_420_, v_a_421_, v_a_422_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState___boxed(lean_object* v_f_435_, lean_object* v_a_436_, lean_object* v_a_437_, lean_object* v_a_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_){
_start:
{
lean_object* v_res_448_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_modifySemiringState(v_f_435_, v_a_436_, v_a_437_, v_a_438_, v_a_439_, v_a_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_);
v_res_448_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_448_, 0, _res.v0);
}
lean_dec(v_a_446_);
lean_dec_ref(v_a_445_);
lean_dec(v_a_444_);
lean_dec_ref(v_a_443_);
lean_dec(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec(v_a_440_);
lean_dec_ref(v_a_439_);
lean_dec(v_a_438_);
lean_dec(v_a_437_);
lean_dec(v_a_436_);
return v_res_448_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM___closed__1(void){
_start:
{
lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_450_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM___closed__0));
v___x_451_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_NonCommSemiringM_getSemiringState___boxed), 12, 0);
v___x_452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_452_, 0, v___x_451_);
lean_ctor_set(v___x_452_, 1, v___x_450_);
return v___x_452_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM(void){
_start:
{
lean_object* v___x_453_; 
v___x_453_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM___closed__1);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_454_, lean_object* v_vals_455_, lean_object* v_k_456_, lean_object* v_miss_457_, size_t v_i_458_){
_start:
{
size_t v___x_459_; uint8_t v___x_460_; 
v___x_459_ = lean_array_size(v_keys_454_);
v___x_460_ = lean_usize_dec_lt(v_i_458_, v___x_459_);
if (v___x_460_ == 0)
{
lean_inc(v_miss_457_);
return v_miss_457_;
}
else
{
lean_object* v_key_461_; size_t v___x_462_; size_t v___x_463_; uint8_t v___x_464_; 
v_key_461_ = lean_array_uget_borrowed(v_keys_454_, v_i_458_);
v___x_462_ = lean_ptr_addr(v_k_456_);
v___x_463_ = lean_ptr_addr(v_key_461_);
v___x_464_ = lean_usize_dec_eq(v___x_462_, v___x_463_);
if (v___x_464_ == 0)
{
size_t v___x_465_; size_t v___x_466_; 
v___x_465_ = ((size_t)1ULL);
v___x_466_ = lean_usize_add(v_i_458_, v___x_465_);
v_i_458_ = v___x_466_;
goto _start;
}
else
{
lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_468_ = lean_array_uget_borrowed(v_vals_455_, v_i_458_);
lean_inc(v___x_468_);
v___x_469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_469_, 0, v___x_468_);
return v___x_469_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_470_, lean_object* v_vals_471_, lean_object* v_k_472_, lean_object* v_miss_473_, lean_object* v_i_474_){
_start:
{
size_t v_i_boxed_475_; lean_object* v_res_476_; 
v_i_boxed_475_ = lean_unbox_usize(v_i_474_);
lean_dec(v_i_474_);
v_res_476_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_470_, v_vals_471_, v_k_472_, v_miss_473_, v_i_boxed_475_);
lean_dec(v_miss_473_);
lean_dec_ref(v_k_472_);
lean_dec_ref(v_vals_471_);
lean_dec_ref(v_keys_470_);
return v_res_476_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0___redArg(lean_object* v_x_477_, size_t v_x_478_, lean_object* v_x_479_){
_start:
{
if (lean_ptr_tag(v_x_477_) == 0)
{
lean_object* v_es_480_; lean_object* v___x_481_; size_t v___x_482_; size_t v___x_483_; lean_object* v_j_484_; lean_object* v___x_485_; 
v_es_480_ = lean_ctor_get(v_x_477_, 0);
v___x_481_ = lean_box(2);
v___x_482_ = ((size_t)31ULL);
v___x_483_ = lean_usize_land(v_x_478_, v___x_482_);
v_j_484_ = lean_usize_to_nat(v___x_483_);
v___x_485_ = lean_array_get_borrowed(v___x_481_, v_es_480_, v_j_484_);
lean_dec(v_j_484_);
switch(lean_obj_tag(v___x_485_))
{
case 0:
{
lean_object* v_key_486_; lean_object* v_val_487_; size_t v___x_488_; size_t v___x_489_; uint8_t v___x_490_; 
v_key_486_ = lean_ctor_get(v___x_485_, 0);
v_val_487_ = lean_ctor_get(v___x_485_, 1);
v___x_488_ = lean_ptr_addr(v_x_479_);
v___x_489_ = lean_ptr_addr(v_key_486_);
v___x_490_ = lean_usize_dec_eq(v___x_488_, v___x_489_);
if (v___x_490_ == 0)
{
lean_object* v___x_491_; 
v___x_491_ = lean_box(0);
return v___x_491_;
}
else
{
lean_object* v___x_492_; 
lean_inc(v_val_487_);
v___x_492_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_492_, 0, v_val_487_);
return v___x_492_;
}
}
case 1:
{
lean_object* v_node_493_; size_t v___x_494_; size_t v___x_495_; 
v_node_493_ = lean_ctor_get(v___x_485_, 0);
v___x_494_ = ((size_t)5ULL);
v___x_495_ = lean_usize_shift_right(v_x_478_, v___x_494_);
v_x_477_ = v_node_493_;
v_x_478_ = v___x_495_;
goto _start;
}
case 2:
{
lean_object* v___x_497_; 
v___x_497_ = lean_box(0);
return v___x_497_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_498_; lean_object* v_vs_499_; lean_object* v___x_500_; size_t v_i_501_; lean_object* v___x_502_; 
v_ks_498_ = lean_ctor_get(v_x_477_, 0);
v_vs_499_ = lean_ctor_get(v_x_477_, 1);
v___x_500_ = lean_box(0);
v_i_501_ = ((size_t)0ULL);
v___x_502_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0_spec__1___redArg(v_ks_498_, v_vs_499_, v_x_479_, v___x_500_, v_i_501_);
return v___x_502_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_503_, lean_object* v_x_504_, lean_object* v_x_505_){
_start:
{
size_t v_x_672__boxed_506_; lean_object* v_res_507_; 
v_x_672__boxed_506_ = lean_unbox_usize(v_x_504_);
lean_dec(v_x_504_);
v_res_507_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0___redArg(v_x_503_, v_x_672__boxed_506_, v_x_505_);
lean_dec_ref(v_x_505_);
lean_dec_ref(v_x_503_);
return v_res_507_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0___redArg(lean_object* v_x_508_, lean_object* v_x_509_){
_start:
{
size_t v___x_510_; size_t v___x_511_; size_t v___x_512_; uint64_t v___x_513_; size_t v___x_514_; lean_object* v___x_515_; 
v___x_510_ = lean_ptr_addr(v_x_509_);
v___x_511_ = ((size_t)3ULL);
v___x_512_ = lean_usize_shift_right(v___x_510_, v___x_511_);
v___x_513_ = lean_usize_to_uint64(v___x_512_);
v___x_514_ = lean_uint64_to_usize(v___x_513_);
v___x_515_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0___redArg(v_x_508_, v___x_514_, v_x_509_);
return v___x_515_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0___redArg___boxed(lean_object* v_x_516_, lean_object* v_x_517_){
_start:
{
lean_object* v_res_518_; 
v_res_518_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0___redArg(v_x_516_, v_x_517_);
lean_dec_ref(v_x_517_);
lean_dec_ref(v_x_516_);
return v_res_518_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f___redArg(lean_object* v_e_519_, lean_object* v_a_520_, lean_object* v_a_521_){
_start:
{
lean_object* v___y_523_; uint8_t v___y_524_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_get_x27___redArg(v_a_520_, v_a_521_);
v___y_523_ = _res.v0;
v___y_524_ = _res.v1;
}
if (v___y_524_ == 0)
{
lean_object* v_exprToNCSemiringId_525_; lean_object* v___x_526_; uint8_t v_tag_527_; 
v_exprToNCSemiringId_525_ = lean_ctor_get(v___y_523_, 7);
lean_inc_ref(v_exprToNCSemiringId_525_);
lean_dec(v___y_523_);
v___x_526_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0___redArg(v_exprToNCSemiringId_525_, v_e_519_);
lean_dec_ref(v_exprToNCSemiringId_525_);
v_tag_527_ = 0;
struct lean_results_1 _res = {v___x_526_, v_tag_527_};
return _res;
}
else
{
uint8_t v_tag_528_; 
v_tag_528_ = 1;
struct lean_results_1 _res = {v___y_523_, v_tag_528_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f___redArg___boxed(lean_object* v_e_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_){
_start:
{
lean_object* v_res_533_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f___redArg(v_e_529_, v_a_530_, v_a_531_);
v_res_533_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_533_, 0, _res.v0);
}
lean_dec_ref(v_a_531_);
lean_dec(v_a_530_);
lean_dec_ref(v_e_529_);
return v_res_533_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f(lean_object* v_e_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_, lean_object* v_a_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f___redArg(v_e_534_, v_a_535_, v_a_543_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f___boxed(lean_object* v_e_548_, lean_object* v_a_549_, lean_object* v_a_550_, lean_object* v_a_551_, lean_object* v_a_552_, lean_object* v_a_553_, lean_object* v_a_554_, lean_object* v_a_555_, lean_object* v_a_556_, lean_object* v_a_557_, lean_object* v_a_558_, lean_object* v_a_559_){
_start:
{
lean_object* v_res_560_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f(v_e_548_, v_a_549_, v_a_550_, v_a_551_, v_a_552_, v_a_553_, v_a_554_, v_a_555_, v_a_556_, v_a_557_, v_a_558_);
v_res_560_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_560_, 0, _res.v0);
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
lean_dec_ref(v_e_548_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0(lean_object* v_00_u03b2_561_, lean_object* v_x_562_, lean_object* v_x_563_){
_start:
{
lean_object* v___x_564_; 
v___x_564_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0___redArg(v_x_562_, v_x_563_);
return v___x_564_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0___boxed(lean_object* v_00_u03b2_565_, lean_object* v_x_566_, lean_object* v_x_567_){
_start:
{
lean_object* v_res_568_; 
v_res_568_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0(v_00_u03b2_565_, v_x_566_, v_x_567_);
lean_dec_ref(v_x_567_);
lean_dec_ref(v_x_566_);
return v_res_568_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0(lean_object* v_00_u03b2_569_, lean_object* v_x_570_, size_t v_x_571_, lean_object* v_x_572_){
_start:
{
lean_object* v___x_573_; 
v___x_573_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0___redArg(v_x_570_, v_x_571_, v_x_572_);
return v___x_573_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_574_, lean_object* v_x_575_, lean_object* v_x_576_, lean_object* v_x_577_){
_start:
{
size_t v_x_775__boxed_578_; lean_object* v_res_579_; 
v_x_775__boxed_578_ = lean_unbox_usize(v_x_576_);
lean_dec(v_x_576_);
v_res_579_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0(v_00_u03b2_574_, v_x_575_, v_x_775__boxed_578_, v_x_577_);
lean_dec_ref(v_x_577_);
lean_dec_ref(v_x_575_);
return v_res_579_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_580_, lean_object* v_keys_581_, lean_object* v_vals_582_, lean_object* v_heq_583_, lean_object* v_k_584_, lean_object* v_miss_585_, size_t v_i_586_){
_start:
{
lean_object* v___x_587_; 
v___x_587_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_581_, v_vals_582_, v_k_584_, v_miss_585_, v_i_586_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_588_, lean_object* v_keys_589_, lean_object* v_vals_590_, lean_object* v_heq_591_, lean_object* v_k_592_, lean_object* v_miss_593_, lean_object* v_i_594_){
_start:
{
size_t v_i_boxed_595_; lean_object* v_res_596_; 
v_i_boxed_595_ = lean_unbox_usize(v_i_594_);
lean_dec(v_i_594_);
v_res_596_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f_spec__0_spec__0_spec__1(v_00_u03b2_588_, v_keys_589_, v_vals_590_, v_heq_591_, v_k_592_, v_miss_593_, v_i_boxed_595_);
lean_dec(v_miss_593_);
lean_dec_ref(v_k_592_);
lean_dec_ref(v_vals_590_);
lean_dec_ref(v_keys_589_);
return v_res_596_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_597_, lean_object* v_x_598_, lean_object* v_x_599_, lean_object* v_x_600_){
_start:
{
lean_object* v_ks_601_; lean_object* v_vs_602_; lean_object* v___x_604_; uint8_t v_isShared_605_; uint8_t v_isSharedCheck_628_; 
v_ks_601_ = lean_ctor_get(v_x_597_, 0);
v_vs_602_ = lean_ctor_get(v_x_597_, 1);
v_isSharedCheck_628_ = !lean_is_exclusive(v_x_597_);
if (v_isSharedCheck_628_ == 0)
{
v___x_604_ = v_x_597_;
v_isShared_605_ = v_isSharedCheck_628_;
goto v_resetjp_603_;
}
else
{
lean_inc(v_vs_602_);
lean_inc(v_ks_601_);
lean_dec(v_x_597_);
v___x_604_ = lean_box(0);
v_isShared_605_ = v_isSharedCheck_628_;
goto v_resetjp_603_;
}
v_resetjp_603_:
{
lean_object* v___x_606_; uint8_t v___x_607_; 
v___x_606_ = lean_array_get_size(v_ks_601_);
v___x_607_ = lean_nat_dec_lt(v_x_598_, v___x_606_);
if (v___x_607_ == 0)
{
lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_611_; 
lean_dec(v_x_598_);
v___x_608_ = lean_array_push(v_ks_601_, v_x_599_);
v___x_609_ = lean_array_push(v_vs_602_, v_x_600_);
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 1, v___x_609_);
lean_ctor_set(v___x_604_, 0, v___x_608_);
v___x_611_ = v___x_604_;
goto v_reusejp_610_;
}
else
{
lean_object* v_reuseFailAlloc_612_; 
v_reuseFailAlloc_612_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_612_, 0, v___x_608_);
lean_ctor_set(v_reuseFailAlloc_612_, 1, v___x_609_);
v___x_611_ = v_reuseFailAlloc_612_;
goto v_reusejp_610_;
}
v_reusejp_610_:
{
return v___x_611_;
}
}
else
{
lean_object* v_k_x27_613_; size_t v___x_614_; size_t v___x_615_; uint8_t v___x_616_; 
v_k_x27_613_ = lean_array_fget_borrowed(v_ks_601_, v_x_598_);
v___x_614_ = lean_ptr_addr(v_x_599_);
v___x_615_ = lean_ptr_addr(v_k_x27_613_);
v___x_616_ = lean_usize_dec_eq(v___x_614_, v___x_615_);
if (v___x_616_ == 0)
{
lean_object* v___x_618_; 
if (v_isShared_605_ == 0)
{
v___x_618_ = v___x_604_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_622_; 
v_reuseFailAlloc_622_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_622_, 0, v_ks_601_);
lean_ctor_set(v_reuseFailAlloc_622_, 1, v_vs_602_);
v___x_618_ = v_reuseFailAlloc_622_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
lean_object* v___x_619_; lean_object* v___x_620_; 
v___x_619_ = lean_unsigned_to_nat(1u);
v___x_620_ = lean_nat_add(v_x_598_, v___x_619_);
lean_dec(v_x_598_);
v_x_597_ = v___x_618_;
v_x_598_ = v___x_620_;
goto _start;
}
}
else
{
lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_626_; 
v___x_623_ = lean_array_fset(v_ks_601_, v_x_598_, v_x_599_);
v___x_624_ = lean_array_fset(v_vs_602_, v_x_598_, v_x_600_);
lean_dec(v_x_598_);
if (v_isShared_605_ == 0)
{
lean_ctor_set(v___x_604_, 1, v___x_624_);
lean_ctor_set(v___x_604_, 0, v___x_623_);
v___x_626_ = v___x_604_;
goto v_reusejp_625_;
}
else
{
lean_object* v_reuseFailAlloc_627_; 
v_reuseFailAlloc_627_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_627_, 0, v___x_623_);
lean_ctor_set(v_reuseFailAlloc_627_, 1, v___x_624_);
v___x_626_ = v_reuseFailAlloc_627_;
goto v_reusejp_625_;
}
v_reusejp_625_:
{
return v___x_626_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__1___redArg(lean_object* v_n_629_, lean_object* v_k_630_, lean_object* v_v_631_){
_start:
{
lean_object* v___x_632_; lean_object* v___x_633_; 
v___x_632_ = lean_unsigned_to_nat(0u);
v___x_633_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__1_spec__2___redArg(v_n_629_, v___x_632_, v_k_630_, v_v_631_);
return v___x_633_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_634_; 
v___x_634_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_634_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___redArg(lean_object* v_x_635_, size_t v_x_636_, size_t v_x_637_, lean_object* v_x_638_, lean_object* v_x_639_){
_start:
{
if (lean_ptr_tag(v_x_635_) == 0)
{
lean_object* v_es_640_; size_t v___x_641_; size_t v___x_642_; lean_object* v_j_643_; lean_object* v___x_644_; uint8_t v___x_645_; 
v_es_640_ = lean_ctor_get(v_x_635_, 0);
v___x_641_ = ((size_t)31ULL);
v___x_642_ = lean_usize_land(v_x_636_, v___x_641_);
v_j_643_ = lean_usize_to_nat(v___x_642_);
v___x_644_ = lean_array_get_size(v_es_640_);
v___x_645_ = lean_nat_dec_lt(v_j_643_, v___x_644_);
if (v___x_645_ == 0)
{
lean_dec(v_j_643_);
lean_dec(v_x_639_);
lean_dec_ref(v_x_638_);
return v_x_635_;
}
else
{
lean_object* v___x_647_; uint8_t v_isShared_648_; uint8_t v_isSharedCheck_687_; 
lean_inc_ref(v_es_640_);
v_isSharedCheck_687_ = !lean_is_exclusive(v_x_635_);
if (v_isSharedCheck_687_ == 0)
{
lean_object* v_unused_688_; 
v_unused_688_ = lean_ctor_get(v_x_635_, 0);
lean_dec(v_unused_688_);
v___x_647_ = v_x_635_;
v_isShared_648_ = v_isSharedCheck_687_;
goto v_resetjp_646_;
}
else
{
lean_dec(v_x_635_);
v___x_647_ = lean_box(0);
v_isShared_648_ = v_isSharedCheck_687_;
goto v_resetjp_646_;
}
v_resetjp_646_:
{
lean_object* v_xs_649_; lean_object* v_v_650_; lean_object* v___x_651_; lean_object* v_xs_x27_652_; lean_object* v___y_654_; 
v_xs_649_ = lean_ensure_exclusive_array(v_es_640_);
v_v_650_ = lean_array_fget_borrowed(v_xs_649_, v_j_643_);
v___x_651_ = lean_box(0);
v_xs_x27_652_ = lean_array_fset_exclusive_no_dec(v_xs_649_, v_j_643_, v___x_651_);
switch(lean_obj_tag(v_v_650_))
{
case 0:
{
lean_object* v_key_659_; lean_object* v_val_660_; lean_object* v___x_662_; uint8_t v_isShared_663_; uint8_t v_isSharedCheck_672_; 
v_key_659_ = lean_ctor_get(v_v_650_, 0);
v_val_660_ = lean_ctor_get(v_v_650_, 1);
v_isSharedCheck_672_ = !lean_is_exclusive(v_v_650_);
if (v_isSharedCheck_672_ == 0)
{
v___x_662_ = v_v_650_;
v_isShared_663_ = v_isSharedCheck_672_;
goto v_resetjp_661_;
}
else
{
lean_inc(v_val_660_);
lean_inc(v_key_659_);
lean_dec(v_v_650_);
v___x_662_ = lean_box(0);
v_isShared_663_ = v_isSharedCheck_672_;
goto v_resetjp_661_;
}
v_resetjp_661_:
{
size_t v___x_664_; size_t v___x_665_; uint8_t v___x_666_; 
v___x_664_ = lean_ptr_addr(v_x_638_);
v___x_665_ = lean_ptr_addr(v_key_659_);
v___x_666_ = lean_usize_dec_eq(v___x_664_, v___x_665_);
if (v___x_666_ == 0)
{
lean_object* v___x_667_; lean_object* v___x_668_; 
lean_del_object(v___x_662_);
v___x_667_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_659_, v_val_660_, v_x_638_, v_x_639_);
v___x_668_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_668_, 0, v___x_667_);
v___y_654_ = v___x_668_;
goto v___jp_653_;
}
else
{
lean_object* v___x_670_; 
lean_dec(v_val_660_);
lean_dec(v_key_659_);
if (v_isShared_663_ == 0)
{
lean_ctor_set(v___x_662_, 1, v_x_639_);
lean_ctor_set(v___x_662_, 0, v_x_638_);
v___x_670_ = v___x_662_;
goto v_reusejp_669_;
}
else
{
lean_object* v_reuseFailAlloc_671_; 
v_reuseFailAlloc_671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_671_, 0, v_x_638_);
lean_ctor_set(v_reuseFailAlloc_671_, 1, v_x_639_);
v___x_670_ = v_reuseFailAlloc_671_;
goto v_reusejp_669_;
}
v_reusejp_669_:
{
v___y_654_ = v___x_670_;
goto v___jp_653_;
}
}
}
}
case 1:
{
lean_object* v_node_673_; lean_object* v___x_675_; uint8_t v_isShared_676_; uint8_t v_isSharedCheck_685_; 
v_node_673_ = lean_ctor_get(v_v_650_, 0);
v_isSharedCheck_685_ = !lean_is_exclusive(v_v_650_);
if (v_isSharedCheck_685_ == 0)
{
v___x_675_ = v_v_650_;
v_isShared_676_ = v_isSharedCheck_685_;
goto v_resetjp_674_;
}
else
{
lean_inc(v_node_673_);
lean_dec(v_v_650_);
v___x_675_ = lean_box(0);
v_isShared_676_ = v_isSharedCheck_685_;
goto v_resetjp_674_;
}
v_resetjp_674_:
{
size_t v___x_677_; size_t v___x_678_; size_t v___x_679_; size_t v___x_680_; lean_object* v___x_681_; lean_object* v___x_683_; 
v___x_677_ = ((size_t)5ULL);
v___x_678_ = lean_usize_shift_right(v_x_636_, v___x_677_);
v___x_679_ = ((size_t)1ULL);
v___x_680_ = lean_usize_add(v_x_637_, v___x_679_);
v___x_681_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___redArg(v_node_673_, v___x_678_, v___x_680_, v_x_638_, v_x_639_);
if (v_isShared_676_ == 0)
{
lean_ctor_set(v___x_675_, 0, v___x_681_);
v___x_683_ = v___x_675_;
goto v_reusejp_682_;
}
else
{
lean_object* v_reuseFailAlloc_684_; 
v_reuseFailAlloc_684_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_684_, 0, v___x_681_);
v___x_683_ = v_reuseFailAlloc_684_;
goto v_reusejp_682_;
}
v_reusejp_682_:
{
v___y_654_ = v___x_683_;
goto v___jp_653_;
}
}
}
case 2:
{
lean_object* v___x_686_; 
v___x_686_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_686_, 0, v_x_638_);
lean_ctor_set(v___x_686_, 1, v_x_639_);
v___y_654_ = v___x_686_;
goto v___jp_653_;
}
default: LEAN_UNREACHABLE();
}
v___jp_653_:
{
lean_object* v___x_655_; lean_object* v___x_657_; 
v___x_655_ = lean_array_fset(v_xs_x27_652_, v_j_643_, v___y_654_);
lean_dec(v_j_643_);
if (v_isShared_648_ == 0)
{
lean_ctor_set(v___x_647_, 0, v___x_655_);
v___x_657_ = v___x_647_;
goto v_reusejp_656_;
}
else
{
lean_object* v_reuseFailAlloc_658_; 
v_reuseFailAlloc_658_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_658_, 0, v___x_655_);
v___x_657_ = v_reuseFailAlloc_658_;
goto v_reusejp_656_;
}
v_reusejp_656_:
{
return v___x_657_;
}
}
}
}
}
else
{
lean_object* v_ks_689_; lean_object* v_vs_690_; lean_object* v___x_692_; uint8_t v_isShared_693_; uint8_t v_isSharedCheck_708_; 
v_ks_689_ = lean_ctor_get(v_x_635_, 0);
v_vs_690_ = lean_ctor_get(v_x_635_, 1);
v_isSharedCheck_708_ = !lean_is_exclusive(v_x_635_);
if (v_isSharedCheck_708_ == 0)
{
v___x_692_ = v_x_635_;
v_isShared_693_ = v_isSharedCheck_708_;
goto v_resetjp_691_;
}
else
{
lean_inc(v_vs_690_);
lean_inc(v_ks_689_);
lean_dec(v_x_635_);
v___x_692_ = lean_box(0);
v_isShared_693_ = v_isSharedCheck_708_;
goto v_resetjp_691_;
}
v_resetjp_691_:
{
lean_object* v___x_695_; 
if (v_isShared_693_ == 0)
{
v___x_695_ = v___x_692_;
goto v_reusejp_694_;
}
else
{
lean_object* v_reuseFailAlloc_707_; 
v_reuseFailAlloc_707_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_707_, 0, v_ks_689_);
lean_ctor_set(v_reuseFailAlloc_707_, 1, v_vs_690_);
v___x_695_ = v_reuseFailAlloc_707_;
goto v_reusejp_694_;
}
v_reusejp_694_:
{
lean_object* v_newNode_696_; size_t v___x_697_; uint8_t v___x_698_; 
v_newNode_696_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__1___redArg(v___x_695_, v_x_638_, v_x_639_);
v___x_697_ = ((size_t)7ULL);
v___x_698_ = lean_usize_dec_le(v___x_697_, v_x_637_);
if (v___x_698_ == 0)
{
lean_object* v___x_699_; lean_object* v___x_700_; uint8_t v___x_701_; 
v___x_699_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_696_);
v___x_700_ = lean_unsigned_to_nat(4u);
v___x_701_ = lean_nat_dec_lt(v___x_699_, v___x_700_);
lean_dec(v___x_699_);
if (v___x_701_ == 0)
{
lean_object* v_ks_702_; lean_object* v_vs_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; 
v_ks_702_ = lean_ctor_get(v_newNode_696_, 0);
lean_inc_ref(v_ks_702_);
v_vs_703_ = lean_ctor_get(v_newNode_696_, 1);
lean_inc_ref(v_vs_703_);
lean_dec_ref(v_newNode_696_);
v___x_704_ = lean_unsigned_to_nat(0u);
v___x_705_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___redArg___closed__0);
v___x_706_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__2___redArg(v_x_637_, v_ks_702_, v_vs_703_, v___x_704_, v___x_705_);
lean_dec_ref(v_vs_703_);
lean_dec_ref(v_ks_702_);
return v___x_706_;
}
else
{
return v_newNode_696_;
}
}
else
{
return v_newNode_696_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__2___redArg(size_t v_depth_709_, lean_object* v_keys_710_, lean_object* v_vals_711_, lean_object* v_i_712_, lean_object* v_entries_713_){
_start:
{
lean_object* v___x_714_; uint8_t v___x_715_; 
v___x_714_ = lean_array_get_size(v_keys_710_);
v___x_715_ = lean_nat_dec_lt(v_i_712_, v___x_714_);
if (v___x_715_ == 0)
{
lean_dec(v_i_712_);
return v_entries_713_;
}
else
{
lean_object* v_k_716_; lean_object* v_v_717_; size_t v___x_718_; size_t v___x_719_; size_t v___x_720_; uint64_t v___x_721_; size_t v_h_722_; size_t v___x_723_; lean_object* v___x_724_; size_t v___x_725_; size_t v___x_726_; size_t v___x_727_; size_t v_h_728_; lean_object* v___x_729_; lean_object* v___x_730_; 
v_k_716_ = lean_array_fget_borrowed(v_keys_710_, v_i_712_);
v_v_717_ = lean_array_fget_borrowed(v_vals_711_, v_i_712_);
v___x_718_ = lean_ptr_addr(v_k_716_);
v___x_719_ = ((size_t)3ULL);
v___x_720_ = lean_usize_shift_right(v___x_718_, v___x_719_);
v___x_721_ = lean_usize_to_uint64(v___x_720_);
v_h_722_ = lean_uint64_to_usize(v___x_721_);
v___x_723_ = ((size_t)5ULL);
v___x_724_ = lean_unsigned_to_nat(1u);
v___x_725_ = ((size_t)1ULL);
v___x_726_ = lean_usize_sub(v_depth_709_, v___x_725_);
v___x_727_ = lean_usize_mul(v___x_723_, v___x_726_);
v_h_728_ = lean_usize_shift_right(v_h_722_, v___x_727_);
v___x_729_ = lean_nat_add(v_i_712_, v___x_724_);
lean_dec(v_i_712_);
lean_inc(v_v_717_);
lean_inc(v_k_716_);
v___x_730_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___redArg(v_entries_713_, v_h_728_, v_depth_709_, v_k_716_, v_v_717_);
v_i_712_ = v___x_729_;
v_entries_713_ = v___x_730_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_732_, lean_object* v_keys_733_, lean_object* v_vals_734_, lean_object* v_i_735_, lean_object* v_entries_736_){
_start:
{
size_t v_depth_boxed_737_; lean_object* v_res_738_; 
v_depth_boxed_737_ = lean_unbox_usize(v_depth_732_);
lean_dec(v_depth_732_);
v_res_738_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__2___redArg(v_depth_boxed_737_, v_keys_733_, v_vals_734_, v_i_735_, v_entries_736_);
lean_dec_ref(v_vals_734_);
lean_dec_ref(v_keys_733_);
return v_res_738_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___redArg___boxed(lean_object* v_x_739_, lean_object* v_x_740_, lean_object* v_x_741_, lean_object* v_x_742_, lean_object* v_x_743_){
_start:
{
size_t v_x_6386__boxed_744_; size_t v_x_6387__boxed_745_; lean_object* v_res_746_; 
v_x_6386__boxed_744_ = lean_unbox_usize(v_x_740_);
lean_dec(v_x_740_);
v_x_6387__boxed_745_ = lean_unbox_usize(v_x_741_);
lean_dec(v_x_741_);
v_res_746_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___redArg(v_x_739_, v_x_6386__boxed_744_, v_x_6387__boxed_745_, v_x_742_, v_x_743_);
return v_res_746_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0___redArg(lean_object* v_x_747_, lean_object* v_x_748_, lean_object* v_x_749_){
_start:
{
size_t v___x_750_; size_t v___x_751_; size_t v___x_752_; uint64_t v___x_753_; size_t v___x_754_; size_t v___x_755_; lean_object* v___x_756_; 
v___x_750_ = lean_ptr_addr(v_x_748_);
v___x_751_ = ((size_t)3ULL);
v___x_752_ = lean_usize_shift_right(v___x_750_, v___x_751_);
v___x_753_ = lean_usize_to_uint64(v___x_752_);
v___x_754_ = lean_uint64_to_usize(v___x_753_);
v___x_755_ = ((size_t)1ULL);
v___x_756_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___redArg(v_x_747_, v___x_754_, v___x_755_, v_x_748_, v_x_749_);
return v___x_756_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___lam__0(lean_object* v_e_757_, lean_object* v_a_758_, lean_object* v_s_759_){
_start:
{
lean_object* v_rings_760_; lean_object* v_exprToRingId_761_; lean_object* v_semirings_762_; lean_object* v_exprToSemiringId_763_; lean_object* v_ncRings_764_; lean_object* v_exprToNCRingId_765_; lean_object* v_ncSemirings_766_; lean_object* v_exprToNCSemiringId_767_; lean_object* v_steps_768_; uint8_t v_reportedMaxDegreeIssue_769_; lean_object* v___x_771_; uint8_t v_isShared_772_; uint8_t v_isSharedCheck_777_; 
v_rings_760_ = lean_ctor_get(v_s_759_, 0);
v_exprToRingId_761_ = lean_ctor_get(v_s_759_, 1);
v_semirings_762_ = lean_ctor_get(v_s_759_, 2);
v_exprToSemiringId_763_ = lean_ctor_get(v_s_759_, 3);
v_ncRings_764_ = lean_ctor_get(v_s_759_, 4);
v_exprToNCRingId_765_ = lean_ctor_get(v_s_759_, 5);
v_ncSemirings_766_ = lean_ctor_get(v_s_759_, 6);
v_exprToNCSemiringId_767_ = lean_ctor_get(v_s_759_, 7);
v_steps_768_ = lean_ctor_get(v_s_759_, 8);
v_reportedMaxDegreeIssue_769_ = lean_ctor_get_uint8(v_s_759_, sizeof(void*)*9);
v_isSharedCheck_777_ = !lean_is_exclusive(v_s_759_);
if (v_isSharedCheck_777_ == 0)
{
v___x_771_ = v_s_759_;
v_isShared_772_ = v_isSharedCheck_777_;
goto v_resetjp_770_;
}
else
{
lean_inc(v_steps_768_);
lean_inc(v_exprToNCSemiringId_767_);
lean_inc(v_ncSemirings_766_);
lean_inc(v_exprToNCRingId_765_);
lean_inc(v_ncRings_764_);
lean_inc(v_exprToSemiringId_763_);
lean_inc(v_semirings_762_);
lean_inc(v_exprToRingId_761_);
lean_inc(v_rings_760_);
lean_dec(v_s_759_);
v___x_771_ = lean_box(0);
v_isShared_772_ = v_isSharedCheck_777_;
goto v_resetjp_770_;
}
v_resetjp_770_:
{
lean_object* v___x_773_; lean_object* v___x_775_; 
lean_inc(v_a_758_);
v___x_773_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0___redArg(v_exprToNCSemiringId_767_, v_e_757_, v_a_758_);
if (v_isShared_772_ == 0)
{
lean_ctor_set(v___x_771_, 7, v___x_773_);
v___x_775_ = v___x_771_;
goto v_reusejp_774_;
}
else
{
lean_object* v_reuseFailAlloc_776_; 
v_reuseFailAlloc_776_ = lean_alloc_ctor(0, 9, 1);
lean_ctor_set(v_reuseFailAlloc_776_, 0, v_rings_760_);
lean_ctor_set(v_reuseFailAlloc_776_, 1, v_exprToRingId_761_);
lean_ctor_set(v_reuseFailAlloc_776_, 2, v_semirings_762_);
lean_ctor_set(v_reuseFailAlloc_776_, 3, v_exprToSemiringId_763_);
lean_ctor_set(v_reuseFailAlloc_776_, 4, v_ncRings_764_);
lean_ctor_set(v_reuseFailAlloc_776_, 5, v_exprToNCRingId_765_);
lean_ctor_set(v_reuseFailAlloc_776_, 6, v_ncSemirings_766_);
lean_ctor_set(v_reuseFailAlloc_776_, 7, v___x_773_);
lean_ctor_set(v_reuseFailAlloc_776_, 8, v_steps_768_);
lean_ctor_set_uint8(v_reuseFailAlloc_776_, sizeof(void*)*9, v_reportedMaxDegreeIssue_769_);
v___x_775_ = v_reuseFailAlloc_776_;
goto v_reusejp_774_;
}
v_reusejp_774_:
{
return v___x_775_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___lam__0___boxed(lean_object* v_e_778_, lean_object* v_a_779_, lean_object* v_s_780_){
_start:
{
lean_object* v_res_781_; 
v_res_781_ = l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___lam__0(v_e_778_, v_a_779_, v_s_780_);
lean_dec(v_a_779_);
return v_res_781_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___closed__1(void){
_start:
{
lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_783_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___closed__0));
v___x_784_ = l_Lean_stringToMessageData(v___x_783_);
return v___x_784_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg(lean_object* v_e_785_, lean_object* v_a_786_, lean_object* v_a_787_, lean_object* v_a_788_, lean_object* v_a_789_, lean_object* v_a_790_, lean_object* v_a_791_, lean_object* v_a_792_, lean_object* v_a_793_){
_start:
{
lean_object* v___f_798_; lean_object* v___y_799_; uint8_t v___y_800_; 
lean_inc(v_a_786_);
lean_inc_ref(v_e_785_);
v___f_798_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_798_, 0, v_e_785_);
lean_closure_set(v___f_798_, 1, v_a_786_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_getTermNonCommSemiringId_x3f___redArg(v_e_785_, v_a_787_, v_a_792_);
v___y_799_ = _res.v0;
v___y_800_ = _res.v1;
}
if (v___y_800_ == 0)
{
if (lean_obj_tag(v___y_799_) == 1)
{
lean_object* v_val_801_; uint8_t v___x_802_; 
lean_dec_ref(v___f_798_);
v_val_801_ = lean_ctor_get(v___y_799_, 0);
lean_inc(v_val_801_);
lean_dec_ref_known(v___y_799_, 1);
v___x_802_ = lean_nat_dec_eq(v_val_801_, v_a_786_);
lean_dec(v_val_801_);
if (v___x_802_ == 0)
{
lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___y_806_; uint8_t v___y_807_; 
v___x_803_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___closed__1);
v___x_804_ = l_Lean_indentExpr(v_e_785_);
v___x_805_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_805_, 0, v___x_803_);
lean_ctor_set(v___x_805_, 1, v___x_804_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_788_);
v___y_806_ = _res.v0;
v___y_807_ = _res.v1;
}
if (v___y_807_ == 0)
{
uint8_t v_verbose_808_; 
v_verbose_808_ = lean_ctor_get_uint8(v___y_806_, 0);
lean_dec(v___y_806_);
if (v_verbose_808_ == 0)
{
lean_dec_ref_known(v___x_805_, 2);
goto v___jp_795_;
}
else
{
lean_object* v___y_809_; uint8_t v___y_810_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_805_, v_a_788_, v_a_789_, v_a_790_, v_a_791_, v_a_792_, v_a_793_);
v___y_809_ = _res.v0;
v___y_810_ = _res.v1;
}
if (v___y_810_ == 0)
{
lean_dec(v___y_809_);
goto v___jp_795_;
}
else
{
struct lean_results_1 _res = {v___y_809_, v___y_810_};
return _res;
}
}
}
else
{
uint8_t v_tag_811_; 
lean_dec_ref_known(v___x_805_, 2);
v_tag_811_ = 1;
struct lean_results_1 _res = {v___y_806_, v_tag_811_};
return _res;
}
}
else
{
lean_dec_ref(v_e_785_);
goto v___jp_795_;
}
}
else
{
lean_object* v___x_812_; 
lean_dec(v___y_799_);
lean_dec_ref(v_e_785_);
v___x_812_ = l_Lean_Meta_Grind_Arith_CommRing_ringExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_812_, v___f_798_, v_a_787_);
}
}
else
{
uint8_t v_tag_815_; 
lean_dec_ref(v___f_798_);
lean_dec_ref(v_e_785_);
v_tag_815_ = 1;
struct lean_results_1 _res = {v___y_799_, v_tag_815_};
return _res;
}
v___jp_795_:
{
lean_object* v___x_796_; uint8_t v_tag_797_; 
v___x_796_ = lean_box(0);
v_tag_797_ = 0;
struct lean_results_1 _res = {v___x_796_, v_tag_797_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg___boxed(lean_object* v_e_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_){
_start:
{
lean_object* v_res_826_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg(v_e_816_, v_a_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_);
v_res_826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_826_, 0, _res.v0);
}
lean_dec(v_a_824_);
lean_dec_ref(v_a_823_);
lean_dec(v_a_822_);
lean_dec_ref(v_a_821_);
lean_dec(v_a_820_);
lean_dec_ref(v_a_819_);
lean_dec(v_a_818_);
lean_dec(v_a_817_);
return v_res_826_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId(lean_object* v_e_827_, lean_object* v_a_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_, lean_object* v_a_836_, lean_object* v_a_837_, lean_object* v_a_838_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg(v_e_827_, v_a_828_, v_a_829_, v_a_833_, v_a_834_, v_a_835_, v_a_836_, v_a_837_, v_a_838_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___boxed(lean_object* v_e_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_){
_start:
{
lean_object* v_res_855_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId(v_e_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_, v_a_852_, v_a_853_);
v_res_855_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_855_, 0, _res.v0);
}
lean_dec(v_a_853_);
lean_dec_ref(v_a_852_);
lean_dec(v_a_851_);
lean_dec_ref(v_a_850_);
lean_dec(v_a_849_);
lean_dec_ref(v_a_848_);
lean_dec(v_a_847_);
lean_dec_ref(v_a_846_);
lean_dec(v_a_845_);
lean_dec(v_a_844_);
lean_dec(v_a_843_);
return v_res_855_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0(lean_object* v_00_u03b2_856_, lean_object* v_x_857_, lean_object* v_x_858_, lean_object* v_x_859_){
_start:
{
lean_object* v___x_860_; 
v___x_860_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0___redArg(v_x_857_, v_x_858_, v_x_859_);
return v___x_860_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0(lean_object* v_00_u03b2_861_, lean_object* v_x_862_, size_t v_x_863_, size_t v_x_864_, lean_object* v_x_865_, lean_object* v_x_866_){
_start:
{
lean_object* v___x_867_; 
v___x_867_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___redArg(v_x_862_, v_x_863_, v_x_864_, v_x_865_, v_x_866_);
return v___x_867_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0___boxed(lean_object* v_00_u03b2_868_, lean_object* v_x_869_, lean_object* v_x_870_, lean_object* v_x_871_, lean_object* v_x_872_, lean_object* v_x_873_){
_start:
{
size_t v_x_6663__boxed_874_; size_t v_x_6664__boxed_875_; lean_object* v_res_876_; 
v_x_6663__boxed_874_ = lean_unbox_usize(v_x_870_);
lean_dec(v_x_870_);
v_x_6664__boxed_875_ = lean_unbox_usize(v_x_871_);
lean_dec(v_x_871_);
v_res_876_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0(v_00_u03b2_868_, v_x_869_, v_x_6663__boxed_874_, v_x_6664__boxed_875_, v_x_872_, v_x_873_);
return v_res_876_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_877_, lean_object* v_n_878_, lean_object* v_k_879_, lean_object* v_v_880_){
_start:
{
lean_object* v___x_881_; 
v___x_881_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__1___redArg(v_n_878_, v_k_879_, v_v_880_);
return v___x_881_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_882_, size_t v_depth_883_, lean_object* v_keys_884_, lean_object* v_vals_885_, lean_object* v_heq_886_, lean_object* v_i_887_, lean_object* v_entries_888_){
_start:
{
lean_object* v___x_889_; 
v___x_889_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__2___redArg(v_depth_883_, v_keys_884_, v_vals_885_, v_i_887_, v_entries_888_);
return v___x_889_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_890_, lean_object* v_depth_891_, lean_object* v_keys_892_, lean_object* v_vals_893_, lean_object* v_heq_894_, lean_object* v_i_895_, lean_object* v_entries_896_){
_start:
{
size_t v_depth_boxed_897_; lean_object* v_res_898_; 
v_depth_boxed_897_ = lean_unbox_usize(v_depth_891_);
lean_dec(v_depth_891_);
v_res_898_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__2(v_00_u03b2_890_, v_depth_boxed_897_, v_keys_892_, v_vals_893_, v_heq_894_, v_i_895_, v_entries_896_);
lean_dec_ref(v_vals_893_);
lean_dec_ref(v_keys_892_);
return v_res_898_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_899_, lean_object* v_x_900_, lean_object* v_x_901_, lean_object* v_x_902_, lean_object* v_x_903_){
_start:
{
lean_object* v___x_904_; 
v___x_904_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId_spec__0_spec__0_spec__1_spec__2___redArg(v_x_900_, v_x_901_, v_x_902_, v_x_903_);
return v___x_904_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommSemiringM___lam__0(lean_object* v_e_905_, lean_object* v___y_906_, lean_object* v___y_907_, lean_object* v___y_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_){
_start:
{
return l_Lean_Meta_Grind_Arith_CommRing_setTermNonCommSemiringId___redArg(v_e_905_, v___y_906_, v___y_907_, v___y_911_, v___y_912_, v___y_913_, v___y_914_, v___y_915_, v___y_916_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommSemiringM___lam__0___boxed(lean_object* v_e_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_){
_start:
{
lean_object* v_res_933_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommSemiringM___lam__0(v_e_920_, v___y_921_, v___y_922_, v___y_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_, v___y_929_, v___y_930_, v___y_931_);
v_res_933_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_933_, 0, _res.v0);
}
lean_dec(v___y_931_);
lean_dec_ref(v___y_930_);
lean_dec(v___y_929_);
lean_dec_ref(v___y_928_);
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
lean_dec(v___y_923_);
lean_dec(v___y_922_);
lean_dec(v___y_921_);
return v_res_933_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0___closed__1(void){
_start:
{
lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_937_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0___closed__0));
v___x_938_ = l_Lean_stringToMessageData(v___x_937_);
return v___x_938_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0(lean_object* v___x_939_, lean_object* v___x_940_, lean_object* v___f_941_, lean_object* v___x_942_, lean_object* v___f_943_, lean_object* v_e_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_){
_start:
{
lean_object* v___y_957_; uint8_t v___y_958_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_e_944_, v___y_946_);
v___y_957_ = _res.v0;
v___y_958_ = _res.v1;
}
if (v___y_958_ == 0)
{
uint8_t v___x_959_; 
v___x_959_ = lean_unbox(v___y_957_);
lean_dec(v___y_957_);
if (v___x_959_ == 0)
{
lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_1334__overap_963_; lean_object* v___x_964_; 
v___x_960_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0___closed__1);
lean_inc_ref(v_e_944_);
v___x_961_ = l_Lean_indentExpr(v_e_944_);
v___x_962_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_962_, 0, v___x_960_);
lean_ctor_set(v___x_962_, 1, v___x_961_);
lean_inc_ref(v___x_939_);
v___x_1334__overap_963_ = l_Lean_throwError___redArg(v___x_939_, v___x_940_, v___x_962_);
lean_inc(v___y_955_);
lean_inc_ref(v___y_954_);
lean_inc(v___y_953_);
lean_inc_ref(v___y_952_);
lean_inc(v___y_951_);
lean_inc_ref(v___y_950_);
lean_inc(v___y_949_);
lean_inc_ref(v___y_948_);
lean_inc(v___y_947_);
lean_inc(v___y_946_);
lean_inc(v___y_945_);
v___x_964_ = lean_apply_12(v___x_1334__overap_963_, v___y_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_, lean_box(0));
if (lean_obj_tag(v___x_964_) == 0)
{
lean_object* v___x_1337__overap_965_; lean_object* v___x_966_; 
lean_dec_ref_known(v___x_964_, 1);
v___x_1337__overap_965_ = l_Lean_Meta_Grind_Arith_CommRing_mkSVarCore___redArg(v___f_941_, v___x_939_, v___x_942_, v___f_943_, v_e_944_);
lean_inc(v___y_955_);
lean_inc_ref(v___y_954_);
lean_inc(v___y_953_);
lean_inc_ref(v___y_952_);
lean_inc(v___y_951_);
lean_inc_ref(v___y_950_);
lean_inc(v___y_949_);
lean_inc_ref(v___y_948_);
lean_inc(v___y_947_);
lean_inc(v___y_946_);
lean_inc(v___y_945_);
v___x_966_ = lean_apply_12(v___x_1337__overap_965_, v___y_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_966_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_966_);
lean_dec_ref(v___x_966_);
return _res;
}
else
{
lean_object* v_a_967_; uint8_t v_tag_968_; 
lean_dec_ref(v_e_944_);
lean_dec_ref(v___f_943_);
lean_dec_ref(v___x_942_);
lean_dec(v___f_941_);
lean_dec_ref(v___x_939_);
v_a_967_ = lean_ctor_get(v___x_964_, 0);
lean_inc(v_a_967_);
lean_dec_ref_known(v___x_964_, 1);
v_tag_968_ = 1;
struct lean_results_1 _res = {v_a_967_, v_tag_968_};
return _res;
}
}
else
{
lean_object* v___x_1341__overap_969_; lean_object* v___x_970_; 
lean_dec_ref(v___x_940_);
v___x_1341__overap_969_ = l_Lean_Meta_Grind_Arith_CommRing_mkSVarCore___redArg(v___f_941_, v___x_939_, v___x_942_, v___f_943_, v_e_944_);
lean_inc(v___y_955_);
lean_inc_ref(v___y_954_);
lean_inc(v___y_953_);
lean_inc_ref(v___y_952_);
lean_inc(v___y_951_);
lean_inc_ref(v___y_950_);
lean_inc(v___y_949_);
lean_inc_ref(v___y_948_);
lean_inc(v___y_947_);
lean_inc(v___y_946_);
lean_inc(v___y_945_);
v___x_970_ = lean_apply_12(v___x_1341__overap_969_, v___y_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_, v___y_950_, v___y_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_970_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_970_);
lean_dec_ref(v___x_970_);
return _res;
}
}
else
{
uint8_t v_tag_971_; 
lean_dec_ref(v_e_944_);
lean_dec_ref(v___f_943_);
lean_dec_ref(v___x_942_);
lean_dec(v___f_941_);
lean_dec_ref(v___x_940_);
lean_dec_ref(v___x_939_);
v_tag_971_ = 1;
struct lean_results_1 _res = {v___y_957_, v_tag_971_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0___boxed(lean_object** _args){
lean_object* v___x_972_ = _args[0];
lean_object* v___x_973_ = _args[1];
lean_object* v___f_974_ = _args[2];
lean_object* v___x_975_ = _args[3];
lean_object* v___f_976_ = _args[4];
lean_object* v_e_977_ = _args[5];
lean_object* v___y_978_ = _args[6];
lean_object* v___y_979_ = _args[7];
lean_object* v___y_980_ = _args[8];
lean_object* v___y_981_ = _args[9];
lean_object* v___y_982_ = _args[10];
lean_object* v___y_983_ = _args[11];
lean_object* v___y_984_ = _args[12];
lean_object* v___y_985_ = _args[13];
lean_object* v___y_986_ = _args[14];
lean_object* v___y_987_ = _args[15];
lean_object* v___y_988_ = _args[16];
lean_object* v___y_989_ = _args[17];
_start:
{
lean_object* v_res_990_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0(v___x_972_, v___x_973_, v___f_974_, v___x_975_, v___f_976_, v_e_977_, v___y_978_, v___y_979_, v___y_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_, v___y_987_, v___y_988_);
v_res_990_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_990_, 0, _res.v0);
}
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
lean_dec(v___y_986_);
lean_dec_ref(v___y_985_);
lean_dec(v___y_984_);
lean_dec_ref(v___y_983_);
lean_dec(v___y_982_);
lean_dec_ref(v___y_981_);
lean_dec(v___y_980_);
lean_dec(v___y_979_);
lean_dec(v___y_978_);
return v_res_990_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__0(void){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = l_instMonadEIO___redArg();
return v___x_991_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__1(void){
_start:
{
lean_object* v___x_992_; lean_object* v___x_993_; 
v___x_992_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__0, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__0_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__0);
v___x_993_ = l_StateRefT_x27_instMonad___redArg(v___x_992_);
return v___x_993_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__7(void){
_start:
{
lean_object* v___x_999_; lean_object* v___f_1000_; 
v___x_999_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_1000_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1000_, 0, v___x_999_);
return v___f_1000_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__8(void){
_start:
{
lean_object* v___x_1001_; lean_object* v___f_1002_; 
v___x_1001_ = l_Lean_instMonadExceptOfExceptionCoreM;
v___f_1002_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1002_, 0, v___x_1001_);
return v___f_1002_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__9(void){
_start:
{
lean_object* v___f_1003_; lean_object* v___f_1004_; lean_object* v___x_1005_; 
v___f_1003_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__8, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__8_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__8);
v___f_1004_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__7, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__7_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__7);
v___x_1005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1005_, 0, v___f_1004_);
lean_ctor_set(v___x_1005_, 1, v___f_1003_);
return v___x_1005_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__10(void){
_start:
{
lean_object* v___x_1006_; lean_object* v___f_1007_; 
v___x_1006_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__9, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__9_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__9);
v___f_1007_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1007_, 0, v___x_1006_);
return v___f_1007_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__11(void){
_start:
{
lean_object* v___x_1008_; lean_object* v___f_1009_; 
v___x_1008_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__9, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__9_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__9);
v___f_1009_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1009_, 0, v___x_1008_);
return v___f_1009_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__12(void){
_start:
{
lean_object* v___f_1010_; lean_object* v___f_1011_; lean_object* v___x_1012_; 
v___f_1010_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__11, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__11_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__11);
v___f_1011_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__10, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__10_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__10);
v___x_1012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1012_, 0, v___f_1011_);
lean_ctor_set(v___x_1012_, 1, v___f_1010_);
return v___x_1012_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__13(void){
_start:
{
lean_object* v___x_1013_; lean_object* v___f_1014_; 
v___x_1013_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__12, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__12_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__12);
v___f_1014_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1014_, 0, v___x_1013_);
return v___f_1014_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__14(void){
_start:
{
lean_object* v___x_1015_; lean_object* v___f_1016_; 
v___x_1015_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__12, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__12_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__12);
v___f_1016_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1016_, 0, v___x_1015_);
return v___f_1016_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__15(void){
_start:
{
lean_object* v___f_1017_; lean_object* v___f_1018_; lean_object* v___x_1019_; 
v___f_1017_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__14, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__14_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__14);
v___f_1018_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__13, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__13_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__13);
v___x_1019_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1019_, 0, v___f_1018_);
lean_ctor_set(v___x_1019_, 1, v___f_1017_);
return v___x_1019_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__16(void){
_start:
{
lean_object* v___x_1020_; lean_object* v___f_1021_; 
v___x_1020_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__15, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__15_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__15);
v___f_1021_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1021_, 0, v___x_1020_);
return v___f_1021_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__17(void){
_start:
{
lean_object* v___x_1022_; lean_object* v___f_1023_; 
v___x_1022_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__15, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__15_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__15);
v___f_1023_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1023_, 0, v___x_1022_);
return v___f_1023_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__18(void){
_start:
{
lean_object* v___f_1024_; lean_object* v___f_1025_; lean_object* v___x_1026_; 
v___f_1024_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__17, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__17_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__17);
v___f_1025_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__16, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__16_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__16);
v___x_1026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1026_, 0, v___f_1025_);
lean_ctor_set(v___x_1026_, 1, v___f_1024_);
return v___x_1026_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__19(void){
_start:
{
lean_object* v___x_1027_; lean_object* v___f_1028_; 
v___x_1027_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__18, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__18_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__18);
v___f_1028_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1028_, 0, v___x_1027_);
return v___f_1028_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__20(void){
_start:
{
lean_object* v___x_1029_; lean_object* v___f_1030_; 
v___x_1029_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__18, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__18_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__18);
v___f_1030_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1030_, 0, v___x_1029_);
return v___f_1030_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__21(void){
_start:
{
lean_object* v___f_1031_; lean_object* v___f_1032_; lean_object* v___x_1033_; 
v___f_1031_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__20, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__20_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__20);
v___f_1032_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__19, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__19_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__19);
v___x_1033_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1033_, 0, v___f_1032_);
lean_ctor_set(v___x_1033_, 1, v___f_1031_);
return v___x_1033_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__22(void){
_start:
{
lean_object* v___x_1034_; lean_object* v___f_1035_; 
v___x_1034_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__21, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__21_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__21);
v___f_1035_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1035_, 0, v___x_1034_);
return v___f_1035_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__23(void){
_start:
{
lean_object* v___x_1036_; lean_object* v___f_1037_; 
v___x_1036_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__21, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__21_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__21);
v___f_1037_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1037_, 0, v___x_1036_);
return v___f_1037_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__24(void){
_start:
{
lean_object* v___f_1038_; lean_object* v___f_1039_; lean_object* v___x_1040_; 
v___f_1038_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__23, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__23_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__23);
v___f_1039_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__22, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__22_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__22);
v___x_1040_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1040_, 0, v___f_1039_);
lean_ctor_set(v___x_1040_, 1, v___f_1038_);
return v___x_1040_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__25(void){
_start:
{
lean_object* v___x_1041_; lean_object* v___f_1042_; 
v___x_1041_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__24, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__24_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__24);
v___f_1042_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1042_, 0, v___x_1041_);
return v___f_1042_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__26(void){
_start:
{
lean_object* v___x_1043_; lean_object* v___f_1044_; 
v___x_1043_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__24, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__24_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__24);
v___f_1044_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1044_, 0, v___x_1043_);
return v___f_1044_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__27(void){
_start:
{
lean_object* v___f_1045_; lean_object* v___f_1046_; lean_object* v___x_1047_; 
v___f_1045_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__26, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__26_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__26);
v___f_1046_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__25, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__25_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__25);
v___x_1047_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1047_, 0, v___f_1046_);
lean_ctor_set(v___x_1047_, 1, v___f_1045_);
return v___x_1047_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__28(void){
_start:
{
lean_object* v___x_1048_; lean_object* v___f_1049_; 
v___x_1048_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__27, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__27_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__27);
v___f_1049_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1049_, 0, v___x_1048_);
return v___f_1049_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__29(void){
_start:
{
lean_object* v___x_1050_; lean_object* v___f_1051_; 
v___x_1050_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__27, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__27_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__27);
v___f_1051_ = lean_alloc_closure((void*)(l_StateRefT_x27_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1051_, 0, v___x_1050_);
return v___f_1051_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__30(void){
_start:
{
lean_object* v___f_1052_; lean_object* v___f_1053_; lean_object* v___x_1054_; 
v___f_1052_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__29, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__29_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__29);
v___f_1053_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__28, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__28_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__28);
v___x_1054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1054_, 0, v___f_1053_);
lean_ctor_set(v___x_1054_, 1, v___f_1052_);
return v___x_1054_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__31(void){
_start:
{
lean_object* v___x_1055_; lean_object* v___f_1056_; 
v___x_1055_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__30, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__30_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__30);
v___f_1056_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1056_, 0, v___x_1055_);
return v___f_1056_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__32(void){
_start:
{
lean_object* v___x_1057_; lean_object* v___f_1058_; 
v___x_1057_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__30, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__30_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__30);
v___f_1058_ = lean_alloc_closure((void*)(l_ReaderT_instMonadExceptOf___redArg___lam__2), 5, 1);
lean_closure_set(v___f_1058_, 0, v___x_1057_);
return v___f_1058_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__33(void){
_start:
{
lean_object* v___f_1059_; lean_object* v___f_1060_; lean_object* v___x_1061_; 
v___f_1059_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__32, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__32_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__32);
v___f_1060_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__31, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__31_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__31);
v___x_1061_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1061_, 0, v___f_1060_);
lean_ctor_set(v___x_1061_, 1, v___f_1059_);
return v___x_1061_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__37(void){
_start:
{
lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; 
v___x_1065_ = l_Lean_Core_instMonadQuotationCoreM;
v___x_1066_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__36));
v___x_1067_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__35));
v___x_1068_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1067_, v___x_1066_, v___x_1065_);
return v___x_1068_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__38(void){
_start:
{
lean_object* v___x_1069_; lean_object* v___f_1070_; lean_object* v___f_1071_; lean_object* v___x_1072_; 
v___x_1069_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__37, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__37_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__37);
v___f_1070_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__6));
v___f_1071_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__34));
v___x_1072_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1071_, v___f_1070_, v___x_1069_);
return v___x_1072_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__39(void){
_start:
{
lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; 
v___x_1073_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__38, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__38_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__38);
v___x_1074_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__36));
v___x_1075_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__35));
v___x_1076_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1075_, v___x_1074_, v___x_1073_);
return v___x_1076_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__40(void){
_start:
{
lean_object* v___x_1077_; lean_object* v___f_1078_; lean_object* v___f_1079_; lean_object* v___x_1080_; 
v___x_1077_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__39, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__39_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__39);
v___f_1078_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__6));
v___f_1079_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__34));
v___x_1080_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1079_, v___f_1078_, v___x_1077_);
return v___x_1080_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__41(void){
_start:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1081_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__40, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__40_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__40);
v___x_1082_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__36));
v___x_1083_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__35));
v___x_1084_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1083_, v___x_1082_, v___x_1081_);
return v___x_1084_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__42(void){
_start:
{
lean_object* v___x_1085_; lean_object* v___f_1086_; lean_object* v___f_1087_; lean_object* v___x_1088_; 
v___x_1085_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__41, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__41_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__41);
v___f_1086_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__6));
v___f_1087_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__34));
v___x_1088_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1087_, v___f_1086_, v___x_1085_);
return v___x_1088_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__43(void){
_start:
{
lean_object* v___x_1089_; lean_object* v___f_1090_; lean_object* v___f_1091_; lean_object* v___x_1092_; 
v___x_1089_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__42, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__42_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__42);
v___f_1090_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__6));
v___f_1091_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__34));
v___x_1092_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1091_, v___f_1090_, v___x_1089_);
return v___x_1092_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__44(void){
_start:
{
lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; 
v___x_1093_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__43, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__43_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__43);
v___x_1094_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__36));
v___x_1095_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__35));
v___x_1096_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___x_1095_, v___x_1094_, v___x_1093_);
return v___x_1096_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__45(void){
_start:
{
lean_object* v___x_1097_; lean_object* v___f_1098_; lean_object* v___f_1099_; lean_object* v___x_1100_; 
v___x_1097_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__44, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__44_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__44);
v___f_1098_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__6));
v___f_1099_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__34));
v___x_1100_ = l_Lean_instMonadQuotationOfMonadFunctorOfMonadLift___redArg(v___f_1099_, v___f_1098_, v___x_1097_);
return v___x_1100_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__48(void){
_start:
{
lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___f_1107_; 
v___x_1105_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__36));
v___x_1106_ = l_Lean_Meta_instAddMessageContextMetaM;
v___f_1107_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1107_, 0, v___x_1106_);
lean_closure_set(v___f_1107_, 1, v___x_1105_);
return v___f_1107_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__49(void){
_start:
{
lean_object* v___f_1108_; lean_object* v___f_1109_; lean_object* v___f_1110_; 
v___f_1108_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__6));
v___f_1109_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__48, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__48_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__48);
v___f_1110_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1110_, 0, v___f_1109_);
lean_closure_set(v___f_1110_, 1, v___f_1108_);
return v___f_1110_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__50(void){
_start:
{
lean_object* v___x_1111_; lean_object* v___f_1112_; lean_object* v___f_1113_; 
v___x_1111_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__36));
v___f_1112_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__49, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__49_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__49);
v___f_1113_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1113_, 0, v___f_1112_);
lean_closure_set(v___f_1113_, 1, v___x_1111_);
return v___f_1113_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__51(void){
_start:
{
lean_object* v___f_1114_; lean_object* v___f_1115_; lean_object* v___f_1116_; 
v___f_1114_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__6));
v___f_1115_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__50, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__50_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__50);
v___f_1116_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1116_, 0, v___f_1115_);
lean_closure_set(v___f_1116_, 1, v___f_1114_);
return v___f_1116_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__52(void){
_start:
{
lean_object* v___f_1117_; lean_object* v___f_1118_; lean_object* v___f_1119_; 
v___f_1117_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__6));
v___f_1118_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__51, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__51_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__51);
v___f_1119_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1119_, 0, v___f_1118_);
lean_closure_set(v___f_1119_, 1, v___f_1117_);
return v___f_1119_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__53(void){
_start:
{
lean_object* v___x_1120_; lean_object* v___f_1121_; lean_object* v___f_1122_; 
v___x_1120_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__36));
v___f_1121_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__52, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__52_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__52);
v___f_1122_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1122_, 0, v___f_1121_);
lean_closure_set(v___f_1122_, 1, v___x_1120_);
return v___f_1122_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__54(void){
_start:
{
lean_object* v___f_1123_; lean_object* v___f_1124_; lean_object* v___f_1125_; 
v___f_1123_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__6));
v___f_1124_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__53, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__53_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__53);
v___f_1125_ = lean_alloc_closure((void*)(l_Lean_instAddMessageContextOfMonadLift___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1125_, 0, v___f_1124_);
lean_closure_set(v___f_1125_, 1, v___f_1123_);
return v___f_1125_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM(void){
_start:
{
lean_object* v___x_1126_; lean_object* v_toApplicative_1127_; lean_object* v_toFunctor_1128_; lean_object* v_toSeq_1129_; lean_object* v_toSeqLeft_1130_; lean_object* v_toSeqRight_1131_; lean_object* v___f_1132_; lean_object* v___f_1133_; lean_object* v___f_1134_; lean_object* v___f_1135_; lean_object* v___x_1136_; lean_object* v___f_1137_; lean_object* v___f_1138_; lean_object* v___f_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v_toApplicative_1143_; lean_object* v___x_1145_; uint8_t v_isShared_1146_; uint8_t v_isSharedCheck_1187_; 
v___x_1126_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__1, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__1_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__1);
v_toApplicative_1127_ = lean_ctor_get(v___x_1126_, 0);
v_toFunctor_1128_ = lean_ctor_get(v_toApplicative_1127_, 0);
v_toSeq_1129_ = lean_ctor_get(v_toApplicative_1127_, 2);
v_toSeqLeft_1130_ = lean_ctor_get(v_toApplicative_1127_, 3);
v_toSeqRight_1131_ = lean_ctor_get(v_toApplicative_1127_, 4);
v___f_1132_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__2));
v___f_1133_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__3));
lean_inc_ref_n(v_toFunctor_1128_, 2);
v___f_1134_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1134_, 0, v_toFunctor_1128_);
v___f_1135_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1135_, 0, v_toFunctor_1128_);
v___x_1136_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1136_, 0, v___f_1134_);
lean_ctor_set(v___x_1136_, 1, v___f_1135_);
lean_inc(v_toSeqRight_1131_);
v___f_1137_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1137_, 0, v_toSeqRight_1131_);
lean_inc(v_toSeqLeft_1130_);
v___f_1138_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1138_, 0, v_toSeqLeft_1130_);
lean_inc(v_toSeq_1129_);
v___f_1139_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1139_, 0, v_toSeq_1129_);
v___x_1140_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1140_, 0, v___x_1136_);
lean_ctor_set(v___x_1140_, 1, v___f_1132_);
lean_ctor_set(v___x_1140_, 2, v___f_1139_);
lean_ctor_set(v___x_1140_, 3, v___f_1138_);
lean_ctor_set(v___x_1140_, 4, v___f_1137_);
v___x_1141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1141_, 0, v___x_1140_);
lean_ctor_set(v___x_1141_, 1, v___f_1133_);
v___x_1142_ = l_StateRefT_x27_instMonad___redArg(v___x_1141_);
v_toApplicative_1143_ = lean_ctor_get(v___x_1142_, 0);
v_isSharedCheck_1187_ = !lean_is_exclusive(v___x_1142_);
if (v_isSharedCheck_1187_ == 0)
{
lean_object* v_unused_1188_; 
v_unused_1188_ = lean_ctor_get(v___x_1142_, 1);
lean_dec(v_unused_1188_);
v___x_1145_ = v___x_1142_;
v_isShared_1146_ = v_isSharedCheck_1187_;
goto v_resetjp_1144_;
}
else
{
lean_inc(v_toApplicative_1143_);
lean_dec(v___x_1142_);
v___x_1145_ = lean_box(0);
v_isShared_1146_ = v_isSharedCheck_1187_;
goto v_resetjp_1144_;
}
v_resetjp_1144_:
{
lean_object* v_toFunctor_1147_; lean_object* v_toSeq_1148_; lean_object* v_toSeqLeft_1149_; lean_object* v_toSeqRight_1150_; lean_object* v___x_1152_; uint8_t v_isShared_1153_; uint8_t v_isSharedCheck_1185_; 
v_toFunctor_1147_ = lean_ctor_get(v_toApplicative_1143_, 0);
v_toSeq_1148_ = lean_ctor_get(v_toApplicative_1143_, 2);
v_toSeqLeft_1149_ = lean_ctor_get(v_toApplicative_1143_, 3);
v_toSeqRight_1150_ = lean_ctor_get(v_toApplicative_1143_, 4);
v_isSharedCheck_1185_ = !lean_is_exclusive(v_toApplicative_1143_);
if (v_isSharedCheck_1185_ == 0)
{
lean_object* v_unused_1186_; 
v_unused_1186_ = lean_ctor_get(v_toApplicative_1143_, 1);
lean_dec(v_unused_1186_);
v___x_1152_ = v_toApplicative_1143_;
v_isShared_1153_ = v_isSharedCheck_1185_;
goto v_resetjp_1151_;
}
else
{
lean_inc(v_toSeqRight_1150_);
lean_inc(v_toSeqLeft_1149_);
lean_inc(v_toSeq_1148_);
lean_inc(v_toFunctor_1147_);
lean_dec(v_toApplicative_1143_);
v___x_1152_ = lean_box(0);
v_isShared_1153_ = v_isSharedCheck_1185_;
goto v_resetjp_1151_;
}
v_resetjp_1151_:
{
lean_object* v___f_1154_; lean_object* v___f_1155_; lean_object* v___f_1156_; lean_object* v___f_1157_; lean_object* v___x_1158_; lean_object* v___f_1159_; lean_object* v___f_1160_; lean_object* v___f_1161_; lean_object* v___x_1163_; 
v___f_1154_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__4));
v___f_1155_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__5));
lean_inc_ref(v_toFunctor_1147_);
v___f_1156_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_1156_, 0, v_toFunctor_1147_);
v___f_1157_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1157_, 0, v_toFunctor_1147_);
v___x_1158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1158_, 0, v___f_1156_);
lean_ctor_set(v___x_1158_, 1, v___f_1157_);
v___f_1159_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_1159_, 0, v_toSeqRight_1150_);
v___f_1160_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_1160_, 0, v_toSeqLeft_1149_);
v___f_1161_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_1161_, 0, v_toSeq_1148_);
if (v_isShared_1153_ == 0)
{
lean_ctor_set(v___x_1152_, 4, v___f_1159_);
lean_ctor_set(v___x_1152_, 3, v___f_1160_);
lean_ctor_set(v___x_1152_, 2, v___f_1161_);
lean_ctor_set(v___x_1152_, 1, v___f_1154_);
lean_ctor_set(v___x_1152_, 0, v___x_1158_);
v___x_1163_ = v___x_1152_;
goto v_reusejp_1162_;
}
else
{
lean_object* v_reuseFailAlloc_1184_; 
v_reuseFailAlloc_1184_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1184_, 0, v___x_1158_);
lean_ctor_set(v_reuseFailAlloc_1184_, 1, v___f_1154_);
lean_ctor_set(v_reuseFailAlloc_1184_, 2, v___f_1161_);
lean_ctor_set(v_reuseFailAlloc_1184_, 3, v___f_1160_);
lean_ctor_set(v_reuseFailAlloc_1184_, 4, v___f_1159_);
v___x_1163_ = v_reuseFailAlloc_1184_;
goto v_reusejp_1162_;
}
v_reusejp_1162_:
{
lean_object* v___x_1165_; 
if (v_isShared_1146_ == 0)
{
lean_ctor_set(v___x_1145_, 1, v___f_1155_);
lean_ctor_set(v___x_1145_, 0, v___x_1163_);
v___x_1165_ = v___x_1145_;
goto v_reusejp_1164_;
}
else
{
lean_object* v_reuseFailAlloc_1183_; 
v_reuseFailAlloc_1183_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1183_, 0, v___x_1163_);
lean_ctor_set(v_reuseFailAlloc_1183_, 1, v___f_1155_);
v___x_1165_ = v_reuseFailAlloc_1183_;
goto v_reusejp_1164_;
}
v_reusejp_1164_:
{
lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v_toMonadRef_1176_; lean_object* v___f_1177_; lean_object* v___f_1178_; lean_object* v___f_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___f_1182_; 
v___x_1166_ = l_StateRefT_x27_instMonad___redArg(v___x_1165_);
v___x_1167_ = l_ReaderT_instMonad___redArg(v___x_1166_);
v___x_1168_ = l_StateRefT_x27_instMonad___redArg(v___x_1167_);
v___x_1169_ = l_ReaderT_instMonad___redArg(v___x_1168_);
v___x_1170_ = l_ReaderT_instMonad___redArg(v___x_1169_);
v___x_1171_ = l_StateRefT_x27_instMonad___redArg(v___x_1170_);
v___x_1172_ = l_ReaderT_instMonad___redArg(v___x_1171_);
v___x_1173_ = l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM;
v___x_1174_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__33, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__33_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__33);
v___x_1175_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__45, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__45_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__45);
v_toMonadRef_1176_ = lean_ctor_get(v___x_1175_, 0);
v___f_1177_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__47));
v___f_1178_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadSetTermIdNonCommSemiringM___closed__0));
v___f_1179_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__54, &l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__54_once, _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___closed__54);
lean_inc_ref(v___x_1172_);
v___x_1180_ = l_Lean_instAddErrorMessageContextOfAddMessageContextOfMonad___redArg(v___f_1179_, v___x_1172_);
lean_inc_ref(v_toMonadRef_1176_);
v___x_1181_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1181_, 0, v___x_1174_);
lean_ctor_set(v___x_1181_, 1, v_toMonadRef_1176_);
lean_ctor_set(v___x_1181_, 2, v___x_1180_);
v___f_1182_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM___lam__0___boxed), 18, 5);
lean_closure_set(v___f_1182_, 0, v___x_1172_);
lean_closure_set(v___f_1182_, 1, v___x_1181_);
lean_closure_set(v___f_1182_, 2, v___f_1177_);
lean_closure_set(v___f_1182_, 3, v___x_1173_);
lean_closure_set(v___f_1182_, 4, v___f_1178_);
return v___f_1182_;
}
}
}
}
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_SemiringM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_NonCommSemiringM(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_SemiringM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringNonCommSemiringM = _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringNonCommSemiringM();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringNonCommSemiringM);
l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM = _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instMonadSemiringStateNonCommSemiringM);
l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM = _init_l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM();
lean_mark_persistent(l_Lean_Meta_Grind_Arith_CommRing_instMonadMkVarNonCommSemiringM);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_NonCommSemiringM(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_SemiringM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_NonCommSemiringM(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_SemiringM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_NonCommSemiringM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_NonCommSemiringM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_CommRing_NonCommSemiringM(builtin);
}
#ifdef __cplusplus
}
#endif
