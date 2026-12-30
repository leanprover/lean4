// Lean compiler output
// Module: Lean.Compiler.LCNF.Simp.SimpM
// Imports: public import Lean.Compiler.ImplementedByAttr public import Lean.Compiler.LCNF.Renaming public import Lean.Compiler.LCNF.ElimDead public import Lean.Compiler.LCNF.AlphaEqv public import Lean.Compiler.LCNF.PrettyPrinter public import Lean.Compiler.LCNF.Simp.JpCases public import Lean.Compiler.LCNF.Simp.FunDeclInfo public import Lean.Compiler.LCNF.Simp.Config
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Compiler_LCNF_getPurity___redArg(lean_object*);
lean_object* l_Lean_Compiler_LCNF_LCtx_toLocalContext(lean_object*, uint8_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_FunDeclInfoMap_addHo(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseLetDecl___redArg(uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getBinderName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isInternal(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getConfig___redArg(lean_object*);
uint8_t l_Lean_Compiler_LCNF_Code_sizeLe(uint8_t, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_beq___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Name_hash___override___boxed(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Nat_reprFast(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getPhase___redArg(lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getDeclAt_x3f(lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t l_Lean_Compiler_LCNF_Decl_inlineIfReduceAttr___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Lean_maxRecDepthErrorMessage;
lean_object* l_Lean_Compiler_LCNF_Simp_FunDeclInfoMap_restore(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_FunDeclInfoMap_update(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_FunDeclInfoMap_add(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_instMonadEIO___redArg();
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Code_internalize(uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Simp_FunDeclInfoMap_addMustInline(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_eraseFunDecl___redArg(uint8_t, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_instMonad___redArg(lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Core_instMonadCoreM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instFunctorOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instApplicativeOfMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__1;
static const lean_closure_object l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__2_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Core_instMonadCoreM___lam__1___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__3_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__4_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instMonadCompilerM___lam__1___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__5_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__0___boxed, .m_arity = 10, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__6_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__1___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__7_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstSimpMPureFalse___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstSimpMPureFalse___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstSimpMPureFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstSimpMPureFalse___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstSimpMPureFalse___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstSimpMPureFalse___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstSimpMPureFalse = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstSimpMPureFalse___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstStateSimpMPure___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstStateSimpMPure___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstStateSimpMPure___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstStateSimpMPure___lam__0___boxed, .m_arity = 9, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstStateSimpMPure___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstStateSimpMPure___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstStateSimpMPure = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstStateSimpMPure___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markSimplified___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markSimplified(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markSimplified___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_incVisited___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_incVisited___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_incVisited(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_incVisited___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_incInline___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_incInline___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_incInline(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_incInline___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_incInlineLocal___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_incInlineLocal___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_incInlineLocal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_incInlineLocal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addMustInline___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addMustInline___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addMustInline(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addMustInline___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addFunOcc___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addFunOcc___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addFunOcc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addFunOcc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addFunHoOcc___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addFunHoOcc___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addFunHoOcc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addFunHoOcc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___closed__0;
static lean_once_cell_t l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__0;
static lean_once_cell_t l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__1;
static lean_once_cell_t l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "function `"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__0 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__0_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__1;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "` has been recursively inlined more than #"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__2_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__3;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 156, .m_capacity = 156, .m_length = 155, .m_data = ", consider removing the attribute `[inline_if_reduce]` from this declaration or increasing the limit using `set_option compiler.maxRecInlineIfReduce <num>`"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__4 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__4_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__5;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Compiler"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__6 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__6_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__7 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__7_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "inline"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__8 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__8_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__9_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__6_value),LEAN_SCALAR_PTR_LITERAL(253, 55, 142, 128, 91, 63, 88, 28)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__9_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__9_value_aux_0),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__7_value),LEAN_SCALAR_PTR_LITERAL(5, 122, 96, 221, 209, 205, 68, 156)}};
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__9_value_aux_1),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__8_value),LEAN_SCALAR_PTR_LITERAL(186, 182, 14, 42, 67, 101, 187, 98)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__9 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__9_value;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__10 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__10_value;
static const lean_ctor_object l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__10_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__11 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__11_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__12;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_Simp_withInlining___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Simp_withInlining___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_withInlining___redArg___closed__0_value;
static const lean_closure_object l_Lean_Compiler_LCNF_Simp_withInlining___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Name_hash___override___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_Simp_withInlining___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_withInlining___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_withInlining___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_withInlining___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_withInlining(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_withInlining___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__1;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "...\n"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__2_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__2_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__3_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__3_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__4 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__1;
static const lean_string_object l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 78, .m_capacity = 78, .m_length = 77, .m_data = "maximum recursion depth reached in the code generator\nfunction inline stack:\n"};
static const lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__2 = (const lean_object*)&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_withIncRecDepth___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_withIncRecDepth___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_withIncRecDepth(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_withIncRecDepth___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_withAddMustInline___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_withAddMustInline___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_withAddMustInline___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_withAddMustInline___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_withAddMustInline(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_withAddMustInline___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isSmall___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isSmall___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isSmall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isSmall___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_shouldInlineLocal___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_shouldInlineLocal___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_shouldInlineLocal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_shouldInlineLocal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__1___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_betaReduce(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_betaReduce___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_eraseLetDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_eraseLetDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_eraseFunDecl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_eraseFunDecl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_eraseFunDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_eraseFunDecl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addFVarSubst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addFVarSubst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__0(lean_object* v_00_u03b1_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_, lean_object* v___y_9_){
_start:
{
uint8_t v_tag_11_; 
v_tag_11_ = 0;
struct lean_results_1 _res = {v___y_2_, v_tag_11_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__0___boxed(lean_object* v_00_u03b1_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v___y_20_, lean_object* v___y_21_){
_start:
{
lean_object* v_res_22_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__0(v_00_u03b1_12_, v___y_13_, v___y_14_, v___y_15_, v___y_16_, v___y_17_, v___y_18_, v___y_19_, v___y_20_);
v_res_22_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_22_, 0, _res.v0);
}
lean_dec(v___y_20_);
lean_dec_ref(v___y_19_);
lean_dec(v___y_18_);
lean_dec_ref(v___y_17_);
lean_dec_ref(v___y_16_);
lean_dec(v___y_15_);
lean_dec_ref(v___y_14_);
return v_res_22_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__1(lean_object* v_00_u03b1_23_, lean_object* v_00_u03b2_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_, lean_object* v___y_32_, lean_object* v___y_33_){
_start:
{
lean_object* v___x_35_; 
lean_inc(v___y_33_);
lean_inc_ref(v___y_32_);
lean_inc(v___y_31_);
lean_inc_ref(v___y_30_);
lean_inc_ref(v___y_29_);
lean_inc(v___y_28_);
lean_inc_ref(v___y_27_);
v___x_35_ = lean_apply_8(v___y_25_, v___y_27_, v___y_28_, v___y_29_, v___y_30_, v___y_31_, v___y_32_, v___y_33_, lean_box(0));
if (lean_ptr_tag(v___x_35_) == 0)
{
lean_object* v_a_36_; lean_object* v___x_37_; 
v_a_36_ = lean_ctor_get(v___x_35_, 0);
lean_inc(v_a_36_);
lean_dec_ref_known(v___x_35_, 1);
lean_inc(v___y_33_);
lean_inc_ref(v___y_32_);
lean_inc(v___y_31_);
lean_inc_ref(v___y_30_);
lean_inc_ref(v___y_29_);
lean_inc(v___y_28_);
lean_inc_ref(v___y_27_);
v___x_37_ = lean_apply_9(v___y_26_, v_a_36_, v___y_27_, v___y_28_, v___y_29_, v___y_30_, v___y_31_, v___y_32_, v___y_33_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_37_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_37_);
lean_dec_ref(v___x_37_);
return _res;
}
else
{
lean_object* v_a_38_; uint8_t v_tag_39_; 
lean_dec_ref(v___y_26_);
v_a_38_ = lean_ctor_get(v___x_35_, 0);
lean_inc(v_a_38_);
lean_dec_ref_known(v___x_35_, 1);
v_tag_39_ = 1;
struct lean_results_1 _res = {v_a_38_, v_tag_39_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__1___boxed(lean_object* v_00_u03b1_40_, lean_object* v_00_u03b2_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_){
_start:
{
lean_object* v_res_52_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_instMonadSimpM___lam__1(v_00_u03b1_40_, v_00_u03b2_41_, v___y_42_, v___y_43_, v___y_44_, v___y_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_, v___y_50_);
v_res_52_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_52_, 0, _res.v0);
}
lean_dec(v___y_50_);
lean_dec_ref(v___y_49_);
lean_dec(v___y_48_);
lean_dec_ref(v___y_47_);
lean_dec_ref(v___y_46_);
lean_dec(v___y_45_);
lean_dec_ref(v___y_44_);
return v_res_52_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__0(void){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = l_instMonadEIO___redArg();
return v___x_53_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__1(void){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__0, &l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__0_once, _init_l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__0);
v___x_55_ = l_StateRefT_x27_instMonad___redArg(v___x_54_);
return v___x_55_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_instMonadSimpM(void){
_start:
{
lean_object* v___x_62_; lean_object* v_toApplicative_63_; lean_object* v_toFunctor_64_; lean_object* v_toSeq_65_; lean_object* v_toSeqLeft_66_; lean_object* v_toSeqRight_67_; lean_object* v___f_68_; lean_object* v___f_69_; lean_object* v___f_70_; lean_object* v___f_71_; lean_object* v___x_72_; lean_object* v___f_73_; lean_object* v___f_74_; lean_object* v___f_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v_toApplicative_79_; lean_object* v___x_81_; uint8_t v_isShared_82_; uint8_t v_isSharedCheck_137_; 
v___x_62_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__1, &l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__1_once, _init_l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__1);
v_toApplicative_63_ = lean_ctor_get(v___x_62_, 0);
v_toFunctor_64_ = lean_ctor_get(v_toApplicative_63_, 0);
v_toSeq_65_ = lean_ctor_get(v_toApplicative_63_, 2);
v_toSeqLeft_66_ = lean_ctor_get(v_toApplicative_63_, 3);
v_toSeqRight_67_ = lean_ctor_get(v_toApplicative_63_, 4);
v___f_68_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__2));
v___f_69_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__3));
lean_inc_ref_n(v_toFunctor_64_, 2);
v___f_70_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_70_, 0, v_toFunctor_64_);
v___f_71_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_71_, 0, v_toFunctor_64_);
v___x_72_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_72_, 0, v___f_70_);
lean_ctor_set(v___x_72_, 1, v___f_71_);
lean_inc(v_toSeqRight_67_);
v___f_73_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_73_, 0, v_toSeqRight_67_);
lean_inc(v_toSeqLeft_66_);
v___f_74_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_74_, 0, v_toSeqLeft_66_);
lean_inc(v_toSeq_65_);
v___f_75_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_75_, 0, v_toSeq_65_);
v___x_76_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_76_, 0, v___x_72_);
lean_ctor_set(v___x_76_, 1, v___f_68_);
lean_ctor_set(v___x_76_, 2, v___f_75_);
lean_ctor_set(v___x_76_, 3, v___f_74_);
lean_ctor_set(v___x_76_, 4, v___f_73_);
v___x_77_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
lean_ctor_set(v___x_77_, 1, v___f_69_);
v___x_78_ = l_StateRefT_x27_instMonad___redArg(v___x_77_);
v_toApplicative_79_ = lean_ctor_get(v___x_78_, 0);
v_isSharedCheck_137_ = !lean_is_exclusive(v___x_78_);
if (v_isSharedCheck_137_ == 0)
{
lean_object* v_unused_138_; 
v_unused_138_ = lean_ctor_get(v___x_78_, 1);
lean_dec(v_unused_138_);
v___x_81_ = v___x_78_;
v_isShared_82_ = v_isSharedCheck_137_;
goto v_resetjp_80_;
}
else
{
lean_inc(v_toApplicative_79_);
lean_dec(v___x_78_);
v___x_81_ = lean_box(0);
v_isShared_82_ = v_isSharedCheck_137_;
goto v_resetjp_80_;
}
v_resetjp_80_:
{
lean_object* v_toFunctor_83_; lean_object* v_toSeq_84_; lean_object* v_toSeqLeft_85_; lean_object* v_toSeqRight_86_; lean_object* v___x_88_; uint8_t v_isShared_89_; uint8_t v_isSharedCheck_135_; 
v_toFunctor_83_ = lean_ctor_get(v_toApplicative_79_, 0);
v_toSeq_84_ = lean_ctor_get(v_toApplicative_79_, 2);
v_toSeqLeft_85_ = lean_ctor_get(v_toApplicative_79_, 3);
v_toSeqRight_86_ = lean_ctor_get(v_toApplicative_79_, 4);
v_isSharedCheck_135_ = !lean_is_exclusive(v_toApplicative_79_);
if (v_isSharedCheck_135_ == 0)
{
lean_object* v_unused_136_; 
v_unused_136_ = lean_ctor_get(v_toApplicative_79_, 1);
lean_dec(v_unused_136_);
v___x_88_ = v_toApplicative_79_;
v_isShared_89_ = v_isSharedCheck_135_;
goto v_resetjp_87_;
}
else
{
lean_inc(v_toSeqRight_86_);
lean_inc(v_toSeqLeft_85_);
lean_inc(v_toSeq_84_);
lean_inc(v_toFunctor_83_);
lean_dec(v_toApplicative_79_);
v___x_88_ = lean_box(0);
v_isShared_89_ = v_isSharedCheck_135_;
goto v_resetjp_87_;
}
v_resetjp_87_:
{
lean_object* v___f_90_; lean_object* v___f_91_; lean_object* v___f_92_; lean_object* v___f_93_; lean_object* v___x_94_; lean_object* v___f_95_; lean_object* v___f_96_; lean_object* v___f_97_; lean_object* v___x_99_; 
v___f_90_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__4));
v___f_91_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__5));
lean_inc_ref(v_toFunctor_83_);
v___f_92_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_92_, 0, v_toFunctor_83_);
v___f_93_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_93_, 0, v_toFunctor_83_);
v___x_94_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_94_, 0, v___f_92_);
lean_ctor_set(v___x_94_, 1, v___f_93_);
v___f_95_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_95_, 0, v_toSeqRight_86_);
v___f_96_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_96_, 0, v_toSeqLeft_85_);
v___f_97_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_97_, 0, v_toSeq_84_);
if (v_isShared_89_ == 0)
{
lean_ctor_set(v___x_88_, 4, v___f_95_);
lean_ctor_set(v___x_88_, 3, v___f_96_);
lean_ctor_set(v___x_88_, 2, v___f_97_);
lean_ctor_set(v___x_88_, 1, v___f_90_);
lean_ctor_set(v___x_88_, 0, v___x_94_);
v___x_99_ = v___x_88_;
goto v_reusejp_98_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_94_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v___f_90_);
lean_ctor_set(v_reuseFailAlloc_134_, 2, v___f_97_);
lean_ctor_set(v_reuseFailAlloc_134_, 3, v___f_96_);
lean_ctor_set(v_reuseFailAlloc_134_, 4, v___f_95_);
v___x_99_ = v_reuseFailAlloc_134_;
goto v_reusejp_98_;
}
v_reusejp_98_:
{
lean_object* v___x_101_; 
if (v_isShared_82_ == 0)
{
lean_ctor_set(v___x_81_, 1, v___f_91_);
lean_ctor_set(v___x_81_, 0, v___x_99_);
v___x_101_ = v___x_81_;
goto v_reusejp_100_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v___x_99_);
lean_ctor_set(v_reuseFailAlloc_133_, 1, v___f_91_);
v___x_101_ = v_reuseFailAlloc_133_;
goto v_reusejp_100_;
}
v_reusejp_100_:
{
lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v_toApplicative_104_; lean_object* v___x_106_; uint8_t v_isShared_107_; uint8_t v_isSharedCheck_131_; 
v___x_102_ = l_ReaderT_instMonad___redArg(v___x_101_);
v___x_103_ = l_StateRefT_x27_instMonad___redArg(v___x_102_);
v_toApplicative_104_ = lean_ctor_get(v___x_103_, 0);
v_isSharedCheck_131_ = !lean_is_exclusive(v___x_103_);
if (v_isSharedCheck_131_ == 0)
{
lean_object* v_unused_132_; 
v_unused_132_ = lean_ctor_get(v___x_103_, 1);
lean_dec(v_unused_132_);
v___x_106_ = v___x_103_;
v_isShared_107_ = v_isSharedCheck_131_;
goto v_resetjp_105_;
}
else
{
lean_inc(v_toApplicative_104_);
lean_dec(v___x_103_);
v___x_106_ = lean_box(0);
v_isShared_107_ = v_isSharedCheck_131_;
goto v_resetjp_105_;
}
v_resetjp_105_:
{
lean_object* v_toFunctor_108_; lean_object* v_toSeq_109_; lean_object* v_toSeqLeft_110_; lean_object* v_toSeqRight_111_; lean_object* v___x_113_; uint8_t v_isShared_114_; uint8_t v_isSharedCheck_129_; 
v_toFunctor_108_ = lean_ctor_get(v_toApplicative_104_, 0);
v_toSeq_109_ = lean_ctor_get(v_toApplicative_104_, 2);
v_toSeqLeft_110_ = lean_ctor_get(v_toApplicative_104_, 3);
v_toSeqRight_111_ = lean_ctor_get(v_toApplicative_104_, 4);
v_isSharedCheck_129_ = !lean_is_exclusive(v_toApplicative_104_);
if (v_isSharedCheck_129_ == 0)
{
lean_object* v_unused_130_; 
v_unused_130_ = lean_ctor_get(v_toApplicative_104_, 1);
lean_dec(v_unused_130_);
v___x_113_ = v_toApplicative_104_;
v_isShared_114_ = v_isSharedCheck_129_;
goto v_resetjp_112_;
}
else
{
lean_inc(v_toSeqRight_111_);
lean_inc(v_toSeqLeft_110_);
lean_inc(v_toSeq_109_);
lean_inc(v_toFunctor_108_);
lean_dec(v_toApplicative_104_);
v___x_113_ = lean_box(0);
v_isShared_114_ = v_isSharedCheck_129_;
goto v_resetjp_112_;
}
v_resetjp_112_:
{
lean_object* v___f_115_; lean_object* v___f_116_; lean_object* v___f_117_; lean_object* v___f_118_; lean_object* v___x_119_; lean_object* v___f_120_; lean_object* v___f_121_; lean_object* v___f_122_; lean_object* v___x_124_; 
v___f_115_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__6));
v___f_116_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_instMonadSimpM___closed__7));
lean_inc_ref(v_toFunctor_108_);
v___f_117_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__0), 6, 1);
lean_closure_set(v___f_117_, 0, v_toFunctor_108_);
v___f_118_ = lean_alloc_closure((void*)(l_ReaderT_instFunctorOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_118_, 0, v_toFunctor_108_);
v___x_119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_119_, 0, v___f_117_);
lean_ctor_set(v___x_119_, 1, v___f_118_);
v___f_120_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_120_, 0, v_toSeqRight_111_);
v___f_121_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__3), 6, 1);
lean_closure_set(v___f_121_, 0, v_toSeqLeft_110_);
v___f_122_ = lean_alloc_closure((void*)(l_ReaderT_instApplicativeOfMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_122_, 0, v_toSeq_109_);
if (v_isShared_114_ == 0)
{
lean_ctor_set(v___x_113_, 4, v___f_120_);
lean_ctor_set(v___x_113_, 3, v___f_121_);
lean_ctor_set(v___x_113_, 2, v___f_122_);
lean_ctor_set(v___x_113_, 1, v___f_115_);
lean_ctor_set(v___x_113_, 0, v___x_119_);
v___x_124_ = v___x_113_;
goto v_reusejp_123_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v___x_119_);
lean_ctor_set(v_reuseFailAlloc_128_, 1, v___f_115_);
lean_ctor_set(v_reuseFailAlloc_128_, 2, v___f_122_);
lean_ctor_set(v_reuseFailAlloc_128_, 3, v___f_121_);
lean_ctor_set(v_reuseFailAlloc_128_, 4, v___f_120_);
v___x_124_ = v_reuseFailAlloc_128_;
goto v_reusejp_123_;
}
v_reusejp_123_:
{
lean_object* v___x_126_; 
if (v_isShared_107_ == 0)
{
lean_ctor_set(v___x_106_, 1, v___f_116_);
lean_ctor_set(v___x_106_, 0, v___x_124_);
v___x_126_ = v___x_106_;
goto v_reusejp_125_;
}
else
{
lean_object* v_reuseFailAlloc_127_; 
v_reuseFailAlloc_127_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_127_, 0, v___x_124_);
lean_ctor_set(v_reuseFailAlloc_127_, 1, v___f_116_);
v___x_126_ = v_reuseFailAlloc_127_;
goto v_reusejp_125_;
}
v_reusejp_125_:
{
return v___x_126_;
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstSimpMPureFalse___lam__0(lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_, lean_object* v___y_145_){
_start:
{
lean_object* v___x_147_; lean_object* v_subst_148_; uint8_t v_tag_149_; 
v___x_147_ = lean_st_ref_get(v___y_140_);
v_subst_148_ = lean_ctor_get(v___x_147_, 0);
lean_inc_ref(v_subst_148_);
lean_dec(v___x_147_);
v_tag_149_ = 0;
struct lean_results_1 _res = {v_subst_148_, v_tag_149_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstSimpMPureFalse___lam__0___boxed(lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
lean_object* v_res_158_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstSimpMPureFalse___lam__0(v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v_res_158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_158_, 0, _res.v0);
}
lean_dec(v___y_156_);
lean_dec_ref(v___y_155_);
lean_dec(v___y_154_);
lean_dec_ref(v___y_153_);
lean_dec_ref(v___y_152_);
lean_dec(v___y_151_);
lean_dec_ref(v___y_150_);
return v_res_158_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstStateSimpMPure___lam__0(lean_object* v_f_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_){
_start:
{
lean_object* v___x_170_; lean_object* v_subst_171_; lean_object* v_used_172_; lean_object* v_binderRenaming_173_; lean_object* v_funDeclInfoMap_174_; uint8_t v_simplified_175_; lean_object* v_visited_176_; lean_object* v_inline_177_; lean_object* v_inlineLocal_178_; lean_object* v___x_180_; uint8_t v_isShared_181_; uint8_t v_isSharedCheck_189_; 
v___x_170_ = lean_st_ref_take(v___y_163_);
v_subst_171_ = lean_ctor_get(v___x_170_, 0);
v_used_172_ = lean_ctor_get(v___x_170_, 1);
v_binderRenaming_173_ = lean_ctor_get(v___x_170_, 2);
v_funDeclInfoMap_174_ = lean_ctor_get(v___x_170_, 3);
v_simplified_175_ = lean_ctor_get_uint8(v___x_170_, sizeof(void*)*7);
v_visited_176_ = lean_ctor_get(v___x_170_, 4);
v_inline_177_ = lean_ctor_get(v___x_170_, 5);
v_inlineLocal_178_ = lean_ctor_get(v___x_170_, 6);
v_isSharedCheck_189_ = !lean_is_exclusive(v___x_170_);
if (v_isSharedCheck_189_ == 0)
{
v___x_180_ = v___x_170_;
v_isShared_181_ = v_isSharedCheck_189_;
goto v_resetjp_179_;
}
else
{
lean_inc(v_inlineLocal_178_);
lean_inc(v_inline_177_);
lean_inc(v_visited_176_);
lean_inc(v_funDeclInfoMap_174_);
lean_inc(v_binderRenaming_173_);
lean_inc(v_used_172_);
lean_inc(v_subst_171_);
lean_dec(v___x_170_);
v___x_180_ = lean_box(0);
v_isShared_181_ = v_isSharedCheck_189_;
goto v_resetjp_179_;
}
v_resetjp_179_:
{
lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_185_; 
v___x_182_ = lean_box(0);
v___x_183_ = lean_apply_1(v_f_161_, v_subst_171_);
if (v_isShared_181_ == 0)
{
lean_ctor_set(v___x_180_, 0, v___x_183_);
v___x_185_ = v___x_180_;
goto v_reusejp_184_;
}
else
{
lean_object* v_reuseFailAlloc_188_; 
v_reuseFailAlloc_188_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_188_, 0, v___x_183_);
lean_ctor_set(v_reuseFailAlloc_188_, 1, v_used_172_);
lean_ctor_set(v_reuseFailAlloc_188_, 2, v_binderRenaming_173_);
lean_ctor_set(v_reuseFailAlloc_188_, 3, v_funDeclInfoMap_174_);
lean_ctor_set(v_reuseFailAlloc_188_, 4, v_visited_176_);
lean_ctor_set(v_reuseFailAlloc_188_, 5, v_inline_177_);
lean_ctor_set(v_reuseFailAlloc_188_, 6, v_inlineLocal_178_);
lean_ctor_set_uint8(v_reuseFailAlloc_188_, sizeof(void*)*7, v_simplified_175_);
v___x_185_ = v_reuseFailAlloc_188_;
goto v_reusejp_184_;
}
v_reusejp_184_:
{
lean_object* v___x_186_; uint8_t v_tag_187_; 
v___x_186_ = lean_st_ref_put(v___y_163_, v___x_185_);
v_tag_187_ = 0;
struct lean_results_1 _res = {v___x_182_, v_tag_187_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstStateSimpMPure___lam__0___boxed(lean_object* v_f_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_){
_start:
{
lean_object* v_res_199_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_instMonadFVarSubstStateSimpMPure___lam__0(v_f_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_, v___y_196_, v___y_197_);
v_res_199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_199_, 0, _res.v0);
}
lean_dec(v___y_197_);
lean_dec_ref(v___y_196_);
lean_dec(v___y_195_);
lean_dec_ref(v___y_194_);
lean_dec_ref(v___y_193_);
lean_dec(v___y_192_);
lean_dec_ref(v___y_191_);
return v_res_199_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(lean_object* v_a_202_){
_start:
{
lean_object* v___x_204_; lean_object* v_subst_205_; lean_object* v_used_206_; lean_object* v_binderRenaming_207_; lean_object* v_funDeclInfoMap_208_; lean_object* v_visited_209_; lean_object* v_inline_210_; lean_object* v_inlineLocal_211_; lean_object* v___x_213_; uint8_t v_isShared_214_; uint8_t v_isSharedCheck_222_; 
v___x_204_ = lean_st_ref_take(v_a_202_);
v_subst_205_ = lean_ctor_get(v___x_204_, 0);
v_used_206_ = lean_ctor_get(v___x_204_, 1);
v_binderRenaming_207_ = lean_ctor_get(v___x_204_, 2);
v_funDeclInfoMap_208_ = lean_ctor_get(v___x_204_, 3);
v_visited_209_ = lean_ctor_get(v___x_204_, 4);
v_inline_210_ = lean_ctor_get(v___x_204_, 5);
v_inlineLocal_211_ = lean_ctor_get(v___x_204_, 6);
v_isSharedCheck_222_ = !lean_is_exclusive(v___x_204_);
if (v_isSharedCheck_222_ == 0)
{
v___x_213_ = v___x_204_;
v_isShared_214_ = v_isSharedCheck_222_;
goto v_resetjp_212_;
}
else
{
lean_inc(v_inlineLocal_211_);
lean_inc(v_inline_210_);
lean_inc(v_visited_209_);
lean_inc(v_funDeclInfoMap_208_);
lean_inc(v_binderRenaming_207_);
lean_inc(v_used_206_);
lean_inc(v_subst_205_);
lean_dec(v___x_204_);
v___x_213_ = lean_box(0);
v_isShared_214_ = v_isSharedCheck_222_;
goto v_resetjp_212_;
}
v_resetjp_212_:
{
lean_object* v___x_215_; uint8_t v___x_216_; lean_object* v___x_218_; 
v___x_215_ = lean_box(0);
v___x_216_ = 1;
if (v_isShared_214_ == 0)
{
v___x_218_ = v___x_213_;
goto v_reusejp_217_;
}
else
{
lean_object* v_reuseFailAlloc_221_; 
v_reuseFailAlloc_221_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_221_, 0, v_subst_205_);
lean_ctor_set(v_reuseFailAlloc_221_, 1, v_used_206_);
lean_ctor_set(v_reuseFailAlloc_221_, 2, v_binderRenaming_207_);
lean_ctor_set(v_reuseFailAlloc_221_, 3, v_funDeclInfoMap_208_);
lean_ctor_set(v_reuseFailAlloc_221_, 4, v_visited_209_);
lean_ctor_set(v_reuseFailAlloc_221_, 5, v_inline_210_);
lean_ctor_set(v_reuseFailAlloc_221_, 6, v_inlineLocal_211_);
v___x_218_ = v_reuseFailAlloc_221_;
goto v_reusejp_217_;
}
v_reusejp_217_:
{
lean_object* v___x_219_; uint8_t v_tag_220_; 
lean_ctor_set_uint8(v___x_218_, sizeof(void*)*7, v___x_216_);
v___x_219_ = lean_st_ref_put(v_a_202_, v___x_218_);
v_tag_220_ = 0;
struct lean_results_1 _res = {v___x_215_, v_tag_220_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markSimplified___redArg___boxed(lean_object* v_a_223_, lean_object* v_a_224_){
_start:
{
lean_object* v_res_225_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v_a_223_);
v_res_225_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_225_, 0, _res.v0);
}
lean_dec(v_a_223_);
return v_res_225_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_markSimplified(lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v_a_227_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_markSimplified___boxed(lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_){
_start:
{
lean_object* v_res_244_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_markSimplified(v_a_236_, v_a_237_, v_a_238_, v_a_239_, v_a_240_, v_a_241_, v_a_242_);
v_res_244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_244_, 0, _res.v0);
}
lean_dec(v_a_242_);
lean_dec_ref(v_a_241_);
lean_dec(v_a_240_);
lean_dec_ref(v_a_239_);
lean_dec_ref(v_a_238_);
lean_dec(v_a_237_);
lean_dec_ref(v_a_236_);
return v_res_244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_incVisited___redArg(lean_object* v_a_245_){
_start:
{
lean_object* v___x_247_; lean_object* v_subst_248_; lean_object* v_used_249_; lean_object* v_binderRenaming_250_; lean_object* v_funDeclInfoMap_251_; uint8_t v_simplified_252_; lean_object* v_visited_253_; lean_object* v_inline_254_; lean_object* v_inlineLocal_255_; lean_object* v___x_257_; uint8_t v_isShared_258_; uint8_t v_isSharedCheck_267_; 
v___x_247_ = lean_st_ref_take(v_a_245_);
v_subst_248_ = lean_ctor_get(v___x_247_, 0);
v_used_249_ = lean_ctor_get(v___x_247_, 1);
v_binderRenaming_250_ = lean_ctor_get(v___x_247_, 2);
v_funDeclInfoMap_251_ = lean_ctor_get(v___x_247_, 3);
v_simplified_252_ = lean_ctor_get_uint8(v___x_247_, sizeof(void*)*7);
v_visited_253_ = lean_ctor_get(v___x_247_, 4);
v_inline_254_ = lean_ctor_get(v___x_247_, 5);
v_inlineLocal_255_ = lean_ctor_get(v___x_247_, 6);
v_isSharedCheck_267_ = !lean_is_exclusive(v___x_247_);
if (v_isSharedCheck_267_ == 0)
{
v___x_257_ = v___x_247_;
v_isShared_258_ = v_isSharedCheck_267_;
goto v_resetjp_256_;
}
else
{
lean_inc(v_inlineLocal_255_);
lean_inc(v_inline_254_);
lean_inc(v_visited_253_);
lean_inc(v_funDeclInfoMap_251_);
lean_inc(v_binderRenaming_250_);
lean_inc(v_used_249_);
lean_inc(v_subst_248_);
lean_dec(v___x_247_);
v___x_257_ = lean_box(0);
v_isShared_258_ = v_isSharedCheck_267_;
goto v_resetjp_256_;
}
v_resetjp_256_:
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_263_; 
v___x_259_ = lean_box(0);
v___x_260_ = lean_unsigned_to_nat(1u);
v___x_261_ = lean_nat_add(v_visited_253_, v___x_260_);
lean_dec(v_visited_253_);
if (v_isShared_258_ == 0)
{
lean_ctor_set(v___x_257_, 4, v___x_261_);
v___x_263_ = v___x_257_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v_subst_248_);
lean_ctor_set(v_reuseFailAlloc_266_, 1, v_used_249_);
lean_ctor_set(v_reuseFailAlloc_266_, 2, v_binderRenaming_250_);
lean_ctor_set(v_reuseFailAlloc_266_, 3, v_funDeclInfoMap_251_);
lean_ctor_set(v_reuseFailAlloc_266_, 4, v___x_261_);
lean_ctor_set(v_reuseFailAlloc_266_, 5, v_inline_254_);
lean_ctor_set(v_reuseFailAlloc_266_, 6, v_inlineLocal_255_);
lean_ctor_set_uint8(v_reuseFailAlloc_266_, sizeof(void*)*7, v_simplified_252_);
v___x_263_ = v_reuseFailAlloc_266_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
lean_object* v___x_264_; uint8_t v_tag_265_; 
v___x_264_ = lean_st_ref_put(v_a_245_, v___x_263_);
v_tag_265_ = 0;
struct lean_results_1 _res = {v___x_259_, v_tag_265_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_incVisited___redArg___boxed(lean_object* v_a_268_, lean_object* v_a_269_){
_start:
{
lean_object* v_res_270_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_incVisited___redArg(v_a_268_);
v_res_270_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_270_, 0, _res.v0);
}
lean_dec(v_a_268_);
return v_res_270_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_incVisited(lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_incVisited___redArg(v_a_272_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_incVisited___boxed(lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_){
_start:
{
lean_object* v_res_289_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_incVisited(v_a_281_, v_a_282_, v_a_283_, v_a_284_, v_a_285_, v_a_286_, v_a_287_);
v_res_289_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_289_, 0, _res.v0);
}
lean_dec(v_a_287_);
lean_dec_ref(v_a_286_);
lean_dec(v_a_285_);
lean_dec_ref(v_a_284_);
lean_dec_ref(v_a_283_);
lean_dec(v_a_282_);
lean_dec_ref(v_a_281_);
return v_res_289_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_incInline___redArg(lean_object* v_a_290_){
_start:
{
lean_object* v___x_292_; lean_object* v_subst_293_; lean_object* v_used_294_; lean_object* v_binderRenaming_295_; lean_object* v_funDeclInfoMap_296_; uint8_t v_simplified_297_; lean_object* v_visited_298_; lean_object* v_inline_299_; lean_object* v_inlineLocal_300_; lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_312_; 
v___x_292_ = lean_st_ref_take(v_a_290_);
v_subst_293_ = lean_ctor_get(v___x_292_, 0);
v_used_294_ = lean_ctor_get(v___x_292_, 1);
v_binderRenaming_295_ = lean_ctor_get(v___x_292_, 2);
v_funDeclInfoMap_296_ = lean_ctor_get(v___x_292_, 3);
v_simplified_297_ = lean_ctor_get_uint8(v___x_292_, sizeof(void*)*7);
v_visited_298_ = lean_ctor_get(v___x_292_, 4);
v_inline_299_ = lean_ctor_get(v___x_292_, 5);
v_inlineLocal_300_ = lean_ctor_get(v___x_292_, 6);
v_isSharedCheck_312_ = !lean_is_exclusive(v___x_292_);
if (v_isSharedCheck_312_ == 0)
{
v___x_302_ = v___x_292_;
v_isShared_303_ = v_isSharedCheck_312_;
goto v_resetjp_301_;
}
else
{
lean_inc(v_inlineLocal_300_);
lean_inc(v_inline_299_);
lean_inc(v_visited_298_);
lean_inc(v_funDeclInfoMap_296_);
lean_inc(v_binderRenaming_295_);
lean_inc(v_used_294_);
lean_inc(v_subst_293_);
lean_dec(v___x_292_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_312_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_308_; 
v___x_304_ = lean_box(0);
v___x_305_ = lean_unsigned_to_nat(1u);
v___x_306_ = lean_nat_add(v_inline_299_, v___x_305_);
lean_dec(v_inline_299_);
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 5, v___x_306_);
v___x_308_ = v___x_302_;
goto v_reusejp_307_;
}
else
{
lean_object* v_reuseFailAlloc_311_; 
v_reuseFailAlloc_311_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_311_, 0, v_subst_293_);
lean_ctor_set(v_reuseFailAlloc_311_, 1, v_used_294_);
lean_ctor_set(v_reuseFailAlloc_311_, 2, v_binderRenaming_295_);
lean_ctor_set(v_reuseFailAlloc_311_, 3, v_funDeclInfoMap_296_);
lean_ctor_set(v_reuseFailAlloc_311_, 4, v_visited_298_);
lean_ctor_set(v_reuseFailAlloc_311_, 5, v___x_306_);
lean_ctor_set(v_reuseFailAlloc_311_, 6, v_inlineLocal_300_);
lean_ctor_set_uint8(v_reuseFailAlloc_311_, sizeof(void*)*7, v_simplified_297_);
v___x_308_ = v_reuseFailAlloc_311_;
goto v_reusejp_307_;
}
v_reusejp_307_:
{
lean_object* v___x_309_; uint8_t v_tag_310_; 
v___x_309_ = lean_st_ref_put(v_a_290_, v___x_308_);
v_tag_310_ = 0;
struct lean_results_1 _res = {v___x_304_, v_tag_310_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_incInline___redArg___boxed(lean_object* v_a_313_, lean_object* v_a_314_){
_start:
{
lean_object* v_res_315_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_incInline___redArg(v_a_313_);
v_res_315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_315_, 0, _res.v0);
}
lean_dec(v_a_313_);
return v_res_315_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_incInline(lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_, lean_object* v_a_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_incInline___redArg(v_a_317_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_incInline___boxed(lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_){
_start:
{
lean_object* v_res_334_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_incInline(v_a_326_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_, v_a_332_);
v_res_334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_334_, 0, _res.v0);
}
lean_dec(v_a_332_);
lean_dec_ref(v_a_331_);
lean_dec(v_a_330_);
lean_dec_ref(v_a_329_);
lean_dec_ref(v_a_328_);
lean_dec(v_a_327_);
lean_dec_ref(v_a_326_);
return v_res_334_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_incInlineLocal___redArg(lean_object* v_a_335_){
_start:
{
lean_object* v___x_337_; lean_object* v_subst_338_; lean_object* v_used_339_; lean_object* v_binderRenaming_340_; lean_object* v_funDeclInfoMap_341_; uint8_t v_simplified_342_; lean_object* v_visited_343_; lean_object* v_inline_344_; lean_object* v_inlineLocal_345_; lean_object* v___x_347_; uint8_t v_isShared_348_; uint8_t v_isSharedCheck_357_; 
v___x_337_ = lean_st_ref_take(v_a_335_);
v_subst_338_ = lean_ctor_get(v___x_337_, 0);
v_used_339_ = lean_ctor_get(v___x_337_, 1);
v_binderRenaming_340_ = lean_ctor_get(v___x_337_, 2);
v_funDeclInfoMap_341_ = lean_ctor_get(v___x_337_, 3);
v_simplified_342_ = lean_ctor_get_uint8(v___x_337_, sizeof(void*)*7);
v_visited_343_ = lean_ctor_get(v___x_337_, 4);
v_inline_344_ = lean_ctor_get(v___x_337_, 5);
v_inlineLocal_345_ = lean_ctor_get(v___x_337_, 6);
v_isSharedCheck_357_ = !lean_is_exclusive(v___x_337_);
if (v_isSharedCheck_357_ == 0)
{
v___x_347_ = v___x_337_;
v_isShared_348_ = v_isSharedCheck_357_;
goto v_resetjp_346_;
}
else
{
lean_inc(v_inlineLocal_345_);
lean_inc(v_inline_344_);
lean_inc(v_visited_343_);
lean_inc(v_funDeclInfoMap_341_);
lean_inc(v_binderRenaming_340_);
lean_inc(v_used_339_);
lean_inc(v_subst_338_);
lean_dec(v___x_337_);
v___x_347_ = lean_box(0);
v_isShared_348_ = v_isSharedCheck_357_;
goto v_resetjp_346_;
}
v_resetjp_346_:
{
lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_353_; 
v___x_349_ = lean_box(0);
v___x_350_ = lean_unsigned_to_nat(1u);
v___x_351_ = lean_nat_add(v_inlineLocal_345_, v___x_350_);
lean_dec(v_inlineLocal_345_);
if (v_isShared_348_ == 0)
{
lean_ctor_set(v___x_347_, 6, v___x_351_);
v___x_353_ = v___x_347_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_356_; 
v_reuseFailAlloc_356_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_356_, 0, v_subst_338_);
lean_ctor_set(v_reuseFailAlloc_356_, 1, v_used_339_);
lean_ctor_set(v_reuseFailAlloc_356_, 2, v_binderRenaming_340_);
lean_ctor_set(v_reuseFailAlloc_356_, 3, v_funDeclInfoMap_341_);
lean_ctor_set(v_reuseFailAlloc_356_, 4, v_visited_343_);
lean_ctor_set(v_reuseFailAlloc_356_, 5, v_inline_344_);
lean_ctor_set(v_reuseFailAlloc_356_, 6, v___x_351_);
lean_ctor_set_uint8(v_reuseFailAlloc_356_, sizeof(void*)*7, v_simplified_342_);
v___x_353_ = v_reuseFailAlloc_356_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
lean_object* v___x_354_; uint8_t v_tag_355_; 
v___x_354_ = lean_st_ref_put(v_a_335_, v___x_353_);
v_tag_355_ = 0;
struct lean_results_1 _res = {v___x_349_, v_tag_355_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_incInlineLocal___redArg___boxed(lean_object* v_a_358_, lean_object* v_a_359_){
_start:
{
lean_object* v_res_360_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_incInlineLocal___redArg(v_a_358_);
v_res_360_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_360_, 0, _res.v0);
}
lean_dec(v_a_358_);
return v_res_360_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_incInlineLocal(lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_incInlineLocal___redArg(v_a_362_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_incInlineLocal___boxed(lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_, lean_object* v_a_377_, lean_object* v_a_378_){
_start:
{
lean_object* v_res_379_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_incInlineLocal(v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_, v_a_376_, v_a_377_);
v_res_379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_379_, 0, _res.v0);
}
lean_dec(v_a_377_);
lean_dec_ref(v_a_376_);
lean_dec(v_a_375_);
lean_dec_ref(v_a_374_);
lean_dec_ref(v_a_373_);
lean_dec(v_a_372_);
lean_dec_ref(v_a_371_);
return v_res_379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addMustInline___redArg(lean_object* v_fvarId_380_, lean_object* v_a_381_){
_start:
{
lean_object* v___x_383_; lean_object* v_subst_384_; lean_object* v_used_385_; lean_object* v_binderRenaming_386_; lean_object* v_funDeclInfoMap_387_; uint8_t v_simplified_388_; lean_object* v_visited_389_; lean_object* v_inline_390_; lean_object* v_inlineLocal_391_; lean_object* v___x_393_; uint8_t v_isShared_394_; uint8_t v_isSharedCheck_402_; 
v___x_383_ = lean_st_ref_take(v_a_381_);
v_subst_384_ = lean_ctor_get(v___x_383_, 0);
v_used_385_ = lean_ctor_get(v___x_383_, 1);
v_binderRenaming_386_ = lean_ctor_get(v___x_383_, 2);
v_funDeclInfoMap_387_ = lean_ctor_get(v___x_383_, 3);
v_simplified_388_ = lean_ctor_get_uint8(v___x_383_, sizeof(void*)*7);
v_visited_389_ = lean_ctor_get(v___x_383_, 4);
v_inline_390_ = lean_ctor_get(v___x_383_, 5);
v_inlineLocal_391_ = lean_ctor_get(v___x_383_, 6);
v_isSharedCheck_402_ = !lean_is_exclusive(v___x_383_);
if (v_isSharedCheck_402_ == 0)
{
v___x_393_ = v___x_383_;
v_isShared_394_ = v_isSharedCheck_402_;
goto v_resetjp_392_;
}
else
{
lean_inc(v_inlineLocal_391_);
lean_inc(v_inline_390_);
lean_inc(v_visited_389_);
lean_inc(v_funDeclInfoMap_387_);
lean_inc(v_binderRenaming_386_);
lean_inc(v_used_385_);
lean_inc(v_subst_384_);
lean_dec(v___x_383_);
v___x_393_ = lean_box(0);
v_isShared_394_ = v_isSharedCheck_402_;
goto v_resetjp_392_;
}
v_resetjp_392_:
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_398_; 
v___x_395_ = lean_box(0);
v___x_396_ = l_Lean_Compiler_LCNF_Simp_FunDeclInfoMap_addMustInline(v_funDeclInfoMap_387_, v_fvarId_380_);
if (v_isShared_394_ == 0)
{
lean_ctor_set(v___x_393_, 3, v___x_396_);
v___x_398_ = v___x_393_;
goto v_reusejp_397_;
}
else
{
lean_object* v_reuseFailAlloc_401_; 
v_reuseFailAlloc_401_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_401_, 0, v_subst_384_);
lean_ctor_set(v_reuseFailAlloc_401_, 1, v_used_385_);
lean_ctor_set(v_reuseFailAlloc_401_, 2, v_binderRenaming_386_);
lean_ctor_set(v_reuseFailAlloc_401_, 3, v___x_396_);
lean_ctor_set(v_reuseFailAlloc_401_, 4, v_visited_389_);
lean_ctor_set(v_reuseFailAlloc_401_, 5, v_inline_390_);
lean_ctor_set(v_reuseFailAlloc_401_, 6, v_inlineLocal_391_);
lean_ctor_set_uint8(v_reuseFailAlloc_401_, sizeof(void*)*7, v_simplified_388_);
v___x_398_ = v_reuseFailAlloc_401_;
goto v_reusejp_397_;
}
v_reusejp_397_:
{
lean_object* v___x_399_; uint8_t v_tag_400_; 
v___x_399_ = lean_st_ref_put(v_a_381_, v___x_398_);
v_tag_400_ = 0;
struct lean_results_1 _res = {v___x_395_, v_tag_400_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addMustInline___redArg___boxed(lean_object* v_fvarId_403_, lean_object* v_a_404_, lean_object* v_a_405_){
_start:
{
lean_object* v_res_406_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addMustInline___redArg(v_fvarId_403_, v_a_404_);
v_res_406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_406_, 0, _res.v0);
}
lean_dec(v_a_404_);
return v_res_406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addMustInline(lean_object* v_fvarId_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_addMustInline___redArg(v_fvarId_407_, v_a_409_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addMustInline___boxed(lean_object* v_fvarId_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_){
_start:
{
lean_object* v_res_427_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addMustInline(v_fvarId_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_, v_a_424_, v_a_425_);
v_res_427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_427_, 0, _res.v0);
}
lean_dec(v_a_425_);
lean_dec_ref(v_a_424_);
lean_dec(v_a_423_);
lean_dec_ref(v_a_422_);
lean_dec_ref(v_a_421_);
lean_dec(v_a_420_);
lean_dec_ref(v_a_419_);
return v_res_427_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addFunOcc___redArg(lean_object* v_fvarId_428_, lean_object* v_a_429_){
_start:
{
lean_object* v___x_431_; lean_object* v_subst_432_; lean_object* v_used_433_; lean_object* v_binderRenaming_434_; lean_object* v_funDeclInfoMap_435_; uint8_t v_simplified_436_; lean_object* v_visited_437_; lean_object* v_inline_438_; lean_object* v_inlineLocal_439_; lean_object* v___x_441_; uint8_t v_isShared_442_; uint8_t v_isSharedCheck_450_; 
v___x_431_ = lean_st_ref_take(v_a_429_);
v_subst_432_ = lean_ctor_get(v___x_431_, 0);
v_used_433_ = lean_ctor_get(v___x_431_, 1);
v_binderRenaming_434_ = lean_ctor_get(v___x_431_, 2);
v_funDeclInfoMap_435_ = lean_ctor_get(v___x_431_, 3);
v_simplified_436_ = lean_ctor_get_uint8(v___x_431_, sizeof(void*)*7);
v_visited_437_ = lean_ctor_get(v___x_431_, 4);
v_inline_438_ = lean_ctor_get(v___x_431_, 5);
v_inlineLocal_439_ = lean_ctor_get(v___x_431_, 6);
v_isSharedCheck_450_ = !lean_is_exclusive(v___x_431_);
if (v_isSharedCheck_450_ == 0)
{
v___x_441_ = v___x_431_;
v_isShared_442_ = v_isSharedCheck_450_;
goto v_resetjp_440_;
}
else
{
lean_inc(v_inlineLocal_439_);
lean_inc(v_inline_438_);
lean_inc(v_visited_437_);
lean_inc(v_funDeclInfoMap_435_);
lean_inc(v_binderRenaming_434_);
lean_inc(v_used_433_);
lean_inc(v_subst_432_);
lean_dec(v___x_431_);
v___x_441_ = lean_box(0);
v_isShared_442_ = v_isSharedCheck_450_;
goto v_resetjp_440_;
}
v_resetjp_440_:
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_446_; 
v___x_443_ = lean_box(0);
v___x_444_ = l_Lean_Compiler_LCNF_Simp_FunDeclInfoMap_add(v_funDeclInfoMap_435_, v_fvarId_428_);
if (v_isShared_442_ == 0)
{
lean_ctor_set(v___x_441_, 3, v___x_444_);
v___x_446_ = v___x_441_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_449_; 
v_reuseFailAlloc_449_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_449_, 0, v_subst_432_);
lean_ctor_set(v_reuseFailAlloc_449_, 1, v_used_433_);
lean_ctor_set(v_reuseFailAlloc_449_, 2, v_binderRenaming_434_);
lean_ctor_set(v_reuseFailAlloc_449_, 3, v___x_444_);
lean_ctor_set(v_reuseFailAlloc_449_, 4, v_visited_437_);
lean_ctor_set(v_reuseFailAlloc_449_, 5, v_inline_438_);
lean_ctor_set(v_reuseFailAlloc_449_, 6, v_inlineLocal_439_);
lean_ctor_set_uint8(v_reuseFailAlloc_449_, sizeof(void*)*7, v_simplified_436_);
v___x_446_ = v_reuseFailAlloc_449_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
lean_object* v___x_447_; uint8_t v_tag_448_; 
v___x_447_ = lean_st_ref_put(v_a_429_, v___x_446_);
v_tag_448_ = 0;
struct lean_results_1 _res = {v___x_443_, v_tag_448_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addFunOcc___redArg___boxed(lean_object* v_fvarId_451_, lean_object* v_a_452_, lean_object* v_a_453_){
_start:
{
lean_object* v_res_454_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addFunOcc___redArg(v_fvarId_451_, v_a_452_);
v_res_454_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_454_, 0, _res.v0);
}
lean_dec(v_a_452_);
return v_res_454_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addFunOcc(lean_object* v_fvarId_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_addFunOcc___redArg(v_fvarId_455_, v_a_457_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addFunOcc___boxed(lean_object* v_fvarId_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_){
_start:
{
lean_object* v_res_475_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addFunOcc(v_fvarId_466_, v_a_467_, v_a_468_, v_a_469_, v_a_470_, v_a_471_, v_a_472_, v_a_473_);
v_res_475_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_475_, 0, _res.v0);
}
lean_dec(v_a_473_);
lean_dec_ref(v_a_472_);
lean_dec(v_a_471_);
lean_dec_ref(v_a_470_);
lean_dec_ref(v_a_469_);
lean_dec(v_a_468_);
lean_dec_ref(v_a_467_);
return v_res_475_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addFunHoOcc___redArg(lean_object* v_fvarId_476_, lean_object* v_a_477_){
_start:
{
lean_object* v___x_479_; lean_object* v_subst_480_; lean_object* v_used_481_; lean_object* v_binderRenaming_482_; lean_object* v_funDeclInfoMap_483_; uint8_t v_simplified_484_; lean_object* v_visited_485_; lean_object* v_inline_486_; lean_object* v_inlineLocal_487_; lean_object* v___x_489_; uint8_t v_isShared_490_; uint8_t v_isSharedCheck_498_; 
v___x_479_ = lean_st_ref_take(v_a_477_);
v_subst_480_ = lean_ctor_get(v___x_479_, 0);
v_used_481_ = lean_ctor_get(v___x_479_, 1);
v_binderRenaming_482_ = lean_ctor_get(v___x_479_, 2);
v_funDeclInfoMap_483_ = lean_ctor_get(v___x_479_, 3);
v_simplified_484_ = lean_ctor_get_uint8(v___x_479_, sizeof(void*)*7);
v_visited_485_ = lean_ctor_get(v___x_479_, 4);
v_inline_486_ = lean_ctor_get(v___x_479_, 5);
v_inlineLocal_487_ = lean_ctor_get(v___x_479_, 6);
v_isSharedCheck_498_ = !lean_is_exclusive(v___x_479_);
if (v_isSharedCheck_498_ == 0)
{
v___x_489_ = v___x_479_;
v_isShared_490_ = v_isSharedCheck_498_;
goto v_resetjp_488_;
}
else
{
lean_inc(v_inlineLocal_487_);
lean_inc(v_inline_486_);
lean_inc(v_visited_485_);
lean_inc(v_funDeclInfoMap_483_);
lean_inc(v_binderRenaming_482_);
lean_inc(v_used_481_);
lean_inc(v_subst_480_);
lean_dec(v___x_479_);
v___x_489_ = lean_box(0);
v_isShared_490_ = v_isSharedCheck_498_;
goto v_resetjp_488_;
}
v_resetjp_488_:
{
lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_494_; 
v___x_491_ = lean_box(0);
v___x_492_ = l_Lean_Compiler_LCNF_Simp_FunDeclInfoMap_addHo(v_funDeclInfoMap_483_, v_fvarId_476_);
if (v_isShared_490_ == 0)
{
lean_ctor_set(v___x_489_, 3, v___x_492_);
v___x_494_ = v___x_489_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v_subst_480_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v_used_481_);
lean_ctor_set(v_reuseFailAlloc_497_, 2, v_binderRenaming_482_);
lean_ctor_set(v_reuseFailAlloc_497_, 3, v___x_492_);
lean_ctor_set(v_reuseFailAlloc_497_, 4, v_visited_485_);
lean_ctor_set(v_reuseFailAlloc_497_, 5, v_inline_486_);
lean_ctor_set(v_reuseFailAlloc_497_, 6, v_inlineLocal_487_);
lean_ctor_set_uint8(v_reuseFailAlloc_497_, sizeof(void*)*7, v_simplified_484_);
v___x_494_ = v_reuseFailAlloc_497_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
lean_object* v___x_495_; uint8_t v_tag_496_; 
v___x_495_ = lean_st_ref_put(v_a_477_, v___x_494_);
v_tag_496_ = 0;
struct lean_results_1 _res = {v___x_491_, v_tag_496_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addFunHoOcc___redArg___boxed(lean_object* v_fvarId_499_, lean_object* v_a_500_, lean_object* v_a_501_){
_start:
{
lean_object* v_res_502_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addFunHoOcc___redArg(v_fvarId_499_, v_a_500_);
v_res_502_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_502_, 0, _res.v0);
}
lean_dec(v_a_500_);
return v_res_502_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addFunHoOcc(lean_object* v_fvarId_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_addFunHoOcc___redArg(v_fvarId_503_, v_a_505_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addFunHoOcc___boxed(lean_object* v_fvarId_514_, lean_object* v_a_515_, lean_object* v_a_516_, lean_object* v_a_517_, lean_object* v_a_518_, lean_object* v_a_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_){
_start:
{
lean_object* v_res_523_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addFunHoOcc(v_fvarId_514_, v_a_515_, v_a_516_, v_a_517_, v_a_518_, v_a_519_, v_a_520_, v_a_521_);
v_res_523_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_523_, 0, _res.v0);
}
lean_dec(v_a_521_);
lean_dec_ref(v_a_520_);
lean_dec(v_a_519_);
lean_dec_ref(v_a_518_);
lean_dec_ref(v_a_517_);
lean_dec(v_a_516_);
lean_dec_ref(v_a_515_);
return v_res_523_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___closed__0(void){
_start:
{
lean_object* v___x_524_; lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_524_ = lean_box(0);
v___x_525_ = lean_unsigned_to_nat(16u);
v___x_526_ = lean_mk_array(v___x_525_, v___x_524_);
return v___x_526_;
}
}
static lean_object* _init_l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___closed__1(void){
_start:
{
lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; 
v___x_527_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___closed__0, &l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___closed__0_once, _init_l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___closed__0);
v___x_528_ = lean_unsigned_to_nat(0u);
v___x_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_529_, 0, v___x_528_);
lean_ctor_set(v___x_529_, 1, v___x_527_);
return v___x_529_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg(lean_object* v_code_530_, uint8_t v_mustInline_531_, lean_object* v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_){
_start:
{
lean_object* v___x_538_; lean_object* v_subst_539_; lean_object* v_used_540_; lean_object* v_binderRenaming_541_; lean_object* v_funDeclInfoMap_542_; uint8_t v_simplified_543_; lean_object* v_visited_544_; lean_object* v_inline_545_; lean_object* v_inlineLocal_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_577_; 
v___x_538_ = lean_st_ref_take(v_a_532_);
v_subst_539_ = lean_ctor_get(v___x_538_, 0);
v_used_540_ = lean_ctor_get(v___x_538_, 1);
v_binderRenaming_541_ = lean_ctor_get(v___x_538_, 2);
v_funDeclInfoMap_542_ = lean_ctor_get(v___x_538_, 3);
v_simplified_543_ = lean_ctor_get_uint8(v___x_538_, sizeof(void*)*7);
v_visited_544_ = lean_ctor_get(v___x_538_, 4);
v_inline_545_ = lean_ctor_get(v___x_538_, 5);
v_inlineLocal_546_ = lean_ctor_get(v___x_538_, 6);
v_isSharedCheck_577_ = !lean_is_exclusive(v___x_538_);
if (v_isSharedCheck_577_ == 0)
{
v___x_548_ = v___x_538_;
v_isShared_549_ = v_isSharedCheck_577_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_inlineLocal_546_);
lean_inc(v_inline_545_);
lean_inc(v_visited_544_);
lean_inc(v_funDeclInfoMap_542_);
lean_inc(v_binderRenaming_541_);
lean_inc(v_used_540_);
lean_inc(v_subst_539_);
lean_dec(v___x_538_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_577_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v___x_550_; lean_object* v___x_552_; 
v___x_550_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___closed__1, &l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___closed__1);
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 3, v___x_550_);
v___x_552_ = v___x_548_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v_subst_539_);
lean_ctor_set(v_reuseFailAlloc_576_, 1, v_used_540_);
lean_ctor_set(v_reuseFailAlloc_576_, 2, v_binderRenaming_541_);
lean_ctor_set(v_reuseFailAlloc_576_, 3, v___x_550_);
lean_ctor_set(v_reuseFailAlloc_576_, 4, v_visited_544_);
lean_ctor_set(v_reuseFailAlloc_576_, 5, v_inline_545_);
lean_ctor_set(v_reuseFailAlloc_576_, 6, v_inlineLocal_546_);
lean_ctor_set_uint8(v_reuseFailAlloc_576_, sizeof(void*)*7, v_simplified_543_);
v___x_552_ = v_reuseFailAlloc_576_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
lean_object* v___x_553_; lean_object* v___y_554_; uint8_t v___y_555_; 
v___x_553_ = lean_st_ref_put(v_a_532_, v___x_552_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_FunDeclInfoMap_update(v_funDeclInfoMap_542_, v_code_530_, v_mustInline_531_, v_a_533_, v_a_534_, v_a_535_, v_a_536_);
v___y_554_ = _res.v0;
v___y_555_ = _res.v1;
}
if (v___y_555_ == 0)
{
lean_object* v___x_556_; lean_object* v_subst_557_; lean_object* v_used_558_; lean_object* v_binderRenaming_559_; uint8_t v_simplified_560_; lean_object* v_visited_561_; lean_object* v_inline_562_; lean_object* v_inlineLocal_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_573_; 
v___x_556_ = lean_st_ref_take(v_a_532_);
v_subst_557_ = lean_ctor_get(v___x_556_, 0);
v_used_558_ = lean_ctor_get(v___x_556_, 1);
v_binderRenaming_559_ = lean_ctor_get(v___x_556_, 2);
v_simplified_560_ = lean_ctor_get_uint8(v___x_556_, sizeof(void*)*7);
v_visited_561_ = lean_ctor_get(v___x_556_, 4);
v_inline_562_ = lean_ctor_get(v___x_556_, 5);
v_inlineLocal_563_ = lean_ctor_get(v___x_556_, 6);
v_isSharedCheck_573_ = !lean_is_exclusive(v___x_556_);
if (v_isSharedCheck_573_ == 0)
{
lean_object* v_unused_574_; 
v_unused_574_ = lean_ctor_get(v___x_556_, 3);
lean_dec(v_unused_574_);
v___x_565_ = v___x_556_;
v_isShared_566_ = v_isSharedCheck_573_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_inlineLocal_563_);
lean_inc(v_inline_562_);
lean_inc(v_visited_561_);
lean_inc(v_binderRenaming_559_);
lean_inc(v_used_558_);
lean_inc(v_subst_557_);
lean_dec(v___x_556_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_573_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
lean_object* v___x_567_; lean_object* v___x_569_; 
v___x_567_ = lean_box(0);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 3, v___y_554_);
v___x_569_ = v___x_565_;
goto v_reusejp_568_;
}
else
{
lean_object* v_reuseFailAlloc_572_; 
v_reuseFailAlloc_572_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_572_, 0, v_subst_557_);
lean_ctor_set(v_reuseFailAlloc_572_, 1, v_used_558_);
lean_ctor_set(v_reuseFailAlloc_572_, 2, v_binderRenaming_559_);
lean_ctor_set(v_reuseFailAlloc_572_, 3, v___y_554_);
lean_ctor_set(v_reuseFailAlloc_572_, 4, v_visited_561_);
lean_ctor_set(v_reuseFailAlloc_572_, 5, v_inline_562_);
lean_ctor_set(v_reuseFailAlloc_572_, 6, v_inlineLocal_563_);
lean_ctor_set_uint8(v_reuseFailAlloc_572_, sizeof(void*)*7, v_simplified_560_);
v___x_569_ = v_reuseFailAlloc_572_;
goto v_reusejp_568_;
}
v_reusejp_568_:
{
lean_object* v___x_570_; uint8_t v_tag_571_; 
v___x_570_ = lean_st_ref_put(v_a_532_, v___x_569_);
v_tag_571_ = 0;
struct lean_results_1 _res = {v___x_567_, v_tag_571_};
return _res;
}
}
}
else
{
uint8_t v_tag_575_; 
v_tag_575_ = 1;
struct lean_results_1 _res = {v___y_554_, v_tag_575_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___boxed(lean_object* v_code_578_, lean_object* v_mustInline_579_, lean_object* v_a_580_, lean_object* v_a_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_){
_start:
{
uint8_t v_mustInline_boxed_586_; lean_object* v_res_587_; 
v_mustInline_boxed_586_ = lean_unbox(v_mustInline_579_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg(v_code_578_, v_mustInline_boxed_586_, v_a_580_, v_a_581_, v_a_582_, v_a_583_, v_a_584_);
v_res_587_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_587_, 0, _res.v0);
}
lean_dec(v_a_584_);
lean_dec_ref(v_a_583_);
lean_dec(v_a_582_);
lean_dec_ref(v_a_581_);
lean_dec(v_a_580_);
return v_res_587_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo(lean_object* v_code_588_, uint8_t v_mustInline_589_, lean_object* v_a_590_, lean_object* v_a_591_, lean_object* v_a_592_, lean_object* v_a_593_, lean_object* v_a_594_, lean_object* v_a_595_, lean_object* v_a_596_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg(v_code_588_, v_mustInline_589_, v_a_591_, v_a_593_, v_a_594_, v_a_595_, v_a_596_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___boxed(lean_object* v_code_600_, lean_object* v_mustInline_601_, lean_object* v_a_602_, lean_object* v_a_603_, lean_object* v_a_604_, lean_object* v_a_605_, lean_object* v_a_606_, lean_object* v_a_607_, lean_object* v_a_608_, lean_object* v_a_609_){
_start:
{
uint8_t v_mustInline_boxed_610_; lean_object* v_res_611_; 
v_mustInline_boxed_610_ = lean_unbox(v_mustInline_601_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo(v_code_600_, v_mustInline_boxed_610_, v_a_602_, v_a_603_, v_a_604_, v_a_605_, v_a_606_, v_a_607_, v_a_608_);
v_res_611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_611_, 0, _res.v0);
}
lean_dec(v_a_608_);
lean_dec_ref(v_a_607_);
lean_dec(v_a_606_);
lean_dec_ref(v_a_605_);
lean_dec_ref(v_a_604_);
lean_dec(v_a_603_);
lean_dec_ref(v_a_602_);
return v_res_611_;
}
}
static lean_object* _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_612_; 
v___x_612_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_612_;
}
}
static lean_object* _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_613_; lean_object* v___x_614_; 
v___x_613_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__0, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__0_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__0);
v___x_614_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_614_, 0, v___x_613_);
return v___x_614_;
}
}
static lean_object* _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; 
v___x_615_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__1, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__1_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__1);
v___x_616_ = lean_unsigned_to_nat(0u);
v___x_617_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_617_, 0, v___x_616_);
lean_ctor_set(v___x_617_, 1, v___x_616_);
lean_ctor_set(v___x_617_, 2, v___x_616_);
lean_ctor_set(v___x_617_, 3, v___x_616_);
lean_ctor_set(v___x_617_, 4, v___x_615_);
lean_ctor_set(v___x_617_, 5, v___x_615_);
lean_ctor_set(v___x_617_, 6, v___x_615_);
lean_ctor_set(v___x_617_, 7, v___x_615_);
lean_ctor_set(v___x_617_, 8, v___x_615_);
lean_ctor_set(v___x_617_, 9, v___x_615_);
lean_ctor_set(v___x_617_, 10, v___x_615_);
return v___x_617_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg(lean_object* v_msg_618_, lean_object* v___y_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_){
_start:
{
lean_object* v_ref_624_; lean_object* v___x_625_; lean_object* v_env_626_; lean_object* v___x_627_; lean_object* v___y_628_; uint8_t v___y_629_; 
v_ref_624_ = lean_ctor_get(v___y_621_, 2);
v___x_625_ = lean_st_ref_get(v___y_622_);
v_env_626_ = lean_ctor_get(v___x_625_, 0);
lean_inc_ref(v_env_626_);
lean_dec(v___x_625_);
v___x_627_ = lean_st_ref_get(v___y_620_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_619_);
v___y_628_ = _res.v0;
v___y_629_ = _res.v1;
}
if (v___y_629_ == 0)
{
lean_object* v_lctx_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_644_; 
v_lctx_630_ = lean_ctor_get(v___x_627_, 0);
v_isSharedCheck_644_ = !lean_is_exclusive(v___x_627_);
if (v_isSharedCheck_644_ == 0)
{
lean_object* v_unused_645_; 
v_unused_645_ = lean_ctor_get(v___x_627_, 1);
lean_dec(v_unused_645_);
v___x_632_ = v___x_627_;
v_isShared_633_ = v_isSharedCheck_644_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_lctx_630_);
lean_dec(v___x_627_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_644_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
uint8_t v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_640_; 
v___x_634_ = lean_unbox(v___y_628_);
lean_dec(v___y_628_);
v___x_635_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_630_, v___x_634_);
lean_dec_ref(v_lctx_630_);
v___x_636_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_621_);
v___x_637_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__2, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__2_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__2);
v___x_638_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_638_, 0, v_env_626_);
lean_ctor_set(v___x_638_, 1, v___x_637_);
lean_ctor_set(v___x_638_, 2, v___x_635_);
lean_ctor_set(v___x_638_, 3, v___x_636_);
if (v_isShared_633_ == 0)
{
lean_ctor_set_tag(v___x_632_, 4);
lean_ctor_set(v___x_632_, 1, v_msg_618_);
lean_ctor_set(v___x_632_, 0, v___x_638_);
v___x_640_ = v___x_632_;
goto v_reusejp_639_;
}
else
{
lean_object* v_reuseFailAlloc_643_; 
v_reuseFailAlloc_643_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_643_, 0, v___x_638_);
lean_ctor_set(v_reuseFailAlloc_643_, 1, v_msg_618_);
v___x_640_ = v_reuseFailAlloc_643_;
goto v_reusejp_639_;
}
v_reusejp_639_:
{
lean_object* v___x_641_; uint8_t v_tag_642_; 
lean_inc(v_ref_624_);
v___x_641_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_641_, 0, v_ref_624_);
lean_ctor_set(v___x_641_, 1, v___x_640_);
v_tag_642_ = 1;
struct lean_results_1 _res = {v___x_641_, v_tag_642_};
return _res;
}
}
}
else
{
uint8_t v_tag_646_; 
lean_dec(v___x_627_);
lean_dec_ref(v_env_626_);
lean_dec_ref(v_msg_618_);
v_tag_646_ = 1;
struct lean_results_1 _res = {v___y_628_, v_tag_646_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___boxed(lean_object* v_msg_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_, lean_object* v___y_651_, lean_object* v___y_652_){
_start:
{
lean_object* v_res_653_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg(v_msg_647_, v___y_648_, v___y_649_, v___y_650_, v___y_651_);
v_res_653_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_653_, 0, _res.v0);
}
lean_dec(v___y_651_);
lean_dec_ref(v___y_650_);
lean_dec(v___y_649_);
lean_dec_ref(v___y_648_);
return v_res_653_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0(lean_object* v_00_u03b1_654_, lean_object* v_msg_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg(v_msg_655_, v___y_659_, v___y_660_, v___y_661_, v___y_662_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___boxed(lean_object* v_00_u03b1_666_, lean_object* v_msg_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_, lean_object* v___y_675_){
_start:
{
lean_object* v_res_676_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0(v_00_u03b1_666_, v_msg_667_, v___y_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_);
v_res_676_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_676_, 0, _res.v0);
}
lean_dec(v___y_674_);
lean_dec_ref(v___y_673_);
lean_dec(v___y_672_);
lean_dec_ref(v___y_671_);
lean_dec_ref(v___y_670_);
lean_dec(v___y_669_);
lean_dec_ref(v___y_668_);
return v_res_676_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___redArg(lean_object* v_cls_680_, lean_object* v_msg_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_){
_start:
{
lean_object* v_ref_687_; lean_object* v___x_688_; lean_object* v_env_689_; lean_object* v___x_690_; lean_object* v___y_691_; uint8_t v___y_692_; 
v_ref_687_ = lean_ctor_get(v___y_684_, 2);
v___x_688_ = lean_st_ref_get(v___y_685_);
v_env_689_ = lean_ctor_get(v___x_688_, 0);
lean_inc_ref(v_env_689_);
lean_dec(v___x_688_);
v___x_690_ = lean_st_ref_get(v___y_683_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPurity___redArg(v___y_682_);
v___y_691_ = _res.v0;
v___y_692_ = _res.v1;
}
if (v___y_692_ == 0)
{
lean_object* v_lctx_693_; lean_object* v___x_695_; uint8_t v_isShared_696_; uint8_t v_isSharedCheck_744_; 
v_lctx_693_ = lean_ctor_get(v___x_690_, 0);
v_isSharedCheck_744_ = !lean_is_exclusive(v___x_690_);
if (v_isSharedCheck_744_ == 0)
{
lean_object* v_unused_745_; 
v_unused_745_ = lean_ctor_get(v___x_690_, 1);
lean_dec(v_unused_745_);
v___x_695_ = v___x_690_;
v_isShared_696_ = v_isSharedCheck_744_;
goto v_resetjp_694_;
}
else
{
lean_inc(v_lctx_693_);
lean_dec(v___x_690_);
v___x_695_ = lean_box(0);
v_isShared_696_ = v_isSharedCheck_744_;
goto v_resetjp_694_;
}
v_resetjp_694_:
{
uint8_t v___x_697_; lean_object* v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_703_; 
v___x_697_ = lean_unbox(v___y_691_);
lean_dec(v___y_691_);
v___x_698_ = l_Lean_Compiler_LCNF_LCtx_toLocalContext(v_lctx_693_, v___x_697_);
lean_dec_ref(v_lctx_693_);
v___x_699_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_684_);
v___x_700_ = lean_obj_once(&l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__2, &l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__2_once, _init_l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg___closed__2);
v___x_701_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_701_, 0, v_env_689_);
lean_ctor_set(v___x_701_, 1, v___x_700_);
lean_ctor_set(v___x_701_, 2, v___x_698_);
lean_ctor_set(v___x_701_, 3, v___x_699_);
if (v_isShared_696_ == 0)
{
lean_ctor_set_tag(v___x_695_, 4);
lean_ctor_set(v___x_695_, 1, v_msg_681_);
lean_ctor_set(v___x_695_, 0, v___x_701_);
v___x_703_ = v___x_695_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_743_; 
v_reuseFailAlloc_743_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_743_, 0, v___x_701_);
lean_ctor_set(v_reuseFailAlloc_743_, 1, v_msg_681_);
v___x_703_ = v_reuseFailAlloc_743_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
lean_object* v___x_704_; lean_object* v_traceState_705_; lean_object* v_env_706_; lean_object* v_nextMacroScope_707_; lean_object* v_ngen_708_; lean_object* v_auxDeclNGen_709_; lean_object* v_cache_710_; lean_object* v_recordedDeps_711_; lean_object* v_messages_712_; lean_object* v_infoState_713_; lean_object* v_snapshotTasks_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_742_; 
v___x_704_ = lean_st_ref_take(v___y_685_);
v_traceState_705_ = lean_ctor_get(v___x_704_, 4);
v_env_706_ = lean_ctor_get(v___x_704_, 0);
v_nextMacroScope_707_ = lean_ctor_get(v___x_704_, 1);
v_ngen_708_ = lean_ctor_get(v___x_704_, 2);
v_auxDeclNGen_709_ = lean_ctor_get(v___x_704_, 3);
v_cache_710_ = lean_ctor_get(v___x_704_, 5);
v_recordedDeps_711_ = lean_ctor_get(v___x_704_, 6);
v_messages_712_ = lean_ctor_get(v___x_704_, 7);
v_infoState_713_ = lean_ctor_get(v___x_704_, 8);
v_snapshotTasks_714_ = lean_ctor_get(v___x_704_, 9);
v_isSharedCheck_742_ = !lean_is_exclusive(v___x_704_);
if (v_isSharedCheck_742_ == 0)
{
v___x_716_ = v___x_704_;
v_isShared_717_ = v_isSharedCheck_742_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_snapshotTasks_714_);
lean_inc(v_infoState_713_);
lean_inc(v_messages_712_);
lean_inc(v_recordedDeps_711_);
lean_inc(v_cache_710_);
lean_inc(v_traceState_705_);
lean_inc(v_auxDeclNGen_709_);
lean_inc(v_ngen_708_);
lean_inc(v_nextMacroScope_707_);
lean_inc(v_env_706_);
lean_dec(v___x_704_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_742_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
uint64_t v_tid_718_; lean_object* v_traces_719_; lean_object* v___x_721_; uint8_t v_isShared_722_; uint8_t v_isSharedCheck_741_; 
v_tid_718_ = lean_ctor_get_uint64(v_traceState_705_, sizeof(void*)*1);
v_traces_719_ = lean_ctor_get(v_traceState_705_, 0);
v_isSharedCheck_741_ = !lean_is_exclusive(v_traceState_705_);
if (v_isSharedCheck_741_ == 0)
{
v___x_721_ = v_traceState_705_;
v_isShared_722_ = v_isSharedCheck_741_;
goto v_resetjp_720_;
}
else
{
lean_inc(v_traces_719_);
lean_dec(v_traceState_705_);
v___x_721_ = lean_box(0);
v_isShared_722_ = v_isSharedCheck_741_;
goto v_resetjp_720_;
}
v_resetjp_720_:
{
lean_object* v___x_723_; lean_object* v___x_724_; double v___x_725_; uint8_t v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_734_; 
v___x_723_ = lean_box(0);
v___x_724_ = lean_box(0);
v___x_725_ = lean_float_of_bits(0ULL);
v___x_726_ = 0;
v___x_727_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___redArg___closed__0));
v___x_728_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_728_, 0, v_cls_680_);
lean_ctor_set(v___x_728_, 1, v___x_724_);
lean_ctor_set(v___x_728_, 2, v___x_727_);
lean_ctor_set_float(v___x_728_, sizeof(void*)*3, v___x_725_);
lean_ctor_set_float(v___x_728_, sizeof(void*)*3 + 8, v___x_725_);
lean_ctor_set_uint8(v___x_728_, sizeof(void*)*3 + 16, v___x_726_);
v___x_729_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___redArg___closed__1));
v___x_730_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_730_, 0, v___x_728_);
lean_ctor_set(v___x_730_, 1, v___x_703_);
lean_ctor_set(v___x_730_, 2, v___x_729_);
lean_inc(v_ref_687_);
v___x_731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_731_, 0, v_ref_687_);
lean_ctor_set(v___x_731_, 1, v___x_730_);
v___x_732_ = l_Lean_PersistentArray_push___redArg(v_traces_719_, v___x_731_);
if (v_isShared_722_ == 0)
{
lean_ctor_set(v___x_721_, 0, v___x_732_);
v___x_734_ = v___x_721_;
goto v_reusejp_733_;
}
else
{
lean_object* v_reuseFailAlloc_740_; 
v_reuseFailAlloc_740_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_740_, 0, v___x_732_);
lean_ctor_set_uint64(v_reuseFailAlloc_740_, sizeof(void*)*1, v_tid_718_);
v___x_734_ = v_reuseFailAlloc_740_;
goto v_reusejp_733_;
}
v_reusejp_733_:
{
lean_object* v___x_736_; 
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 4, v___x_734_);
v___x_736_ = v___x_716_;
goto v_reusejp_735_;
}
else
{
lean_object* v_reuseFailAlloc_739_; 
v_reuseFailAlloc_739_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_739_, 0, v_env_706_);
lean_ctor_set(v_reuseFailAlloc_739_, 1, v_nextMacroScope_707_);
lean_ctor_set(v_reuseFailAlloc_739_, 2, v_ngen_708_);
lean_ctor_set(v_reuseFailAlloc_739_, 3, v_auxDeclNGen_709_);
lean_ctor_set(v_reuseFailAlloc_739_, 4, v___x_734_);
lean_ctor_set(v_reuseFailAlloc_739_, 5, v_cache_710_);
lean_ctor_set(v_reuseFailAlloc_739_, 6, v_recordedDeps_711_);
lean_ctor_set(v_reuseFailAlloc_739_, 7, v_messages_712_);
lean_ctor_set(v_reuseFailAlloc_739_, 8, v_infoState_713_);
lean_ctor_set(v_reuseFailAlloc_739_, 9, v_snapshotTasks_714_);
v___x_736_ = v_reuseFailAlloc_739_;
goto v_reusejp_735_;
}
v_reusejp_735_:
{
lean_object* v___x_737_; uint8_t v_tag_738_; 
v___x_737_ = lean_st_ref_put(v___y_685_, v___x_736_);
v_tag_738_ = 0;
struct lean_results_1 _res = {v___x_723_, v_tag_738_};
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
uint8_t v_tag_746_; 
lean_dec(v___x_690_);
lean_dec_ref(v_env_689_);
lean_dec_ref(v_msg_681_);
lean_dec(v_cls_680_);
v_tag_746_ = 1;
struct lean_results_1 _res = {v___y_691_, v_tag_746_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___redArg___boxed(lean_object* v_cls_747_, lean_object* v_msg_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_){
_start:
{
lean_object* v_res_754_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___redArg(v_cls_747_, v_msg_748_, v___y_749_, v___y_750_, v___y_751_, v___y_752_);
v_res_754_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_754_, 0, _res.v0);
}
lean_dec(v___y_752_);
lean_dec_ref(v___y_751_);
lean_dec(v___y_750_);
lean_dec_ref(v___y_749_);
return v_res_754_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2(lean_object* v_cls_755_, lean_object* v_msg_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_, lean_object* v___y_761_, lean_object* v___y_762_, lean_object* v___y_763_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___redArg(v_cls_755_, v_msg_756_, v___y_760_, v___y_761_, v___y_762_, v___y_763_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___boxed(lean_object* v_cls_767_, lean_object* v_msg_768_, lean_object* v___y_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v___y_772_, lean_object* v___y_773_, lean_object* v___y_774_, lean_object* v___y_775_, lean_object* v___y_776_){
_start:
{
lean_object* v_res_777_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2(v_cls_767_, v_msg_768_, v___y_769_, v___y_770_, v___y_771_, v___y_772_, v___y_773_, v___y_774_, v___y_775_);
v_res_777_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_777_, 0, _res.v0);
}
lean_dec(v___y_775_);
lean_dec_ref(v___y_774_);
lean_dec(v___y_773_);
lean_dec_ref(v___y_772_);
lean_dec_ref(v___y_771_);
lean_dec(v___y_770_);
lean_dec_ref(v___y_769_);
return v_res_777_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1_spec__3___redArg(lean_object* v_keys_778_, lean_object* v_vals_779_, lean_object* v_k_780_, lean_object* v_miss_781_, size_t v_i_782_){
_start:
{
size_t v___x_783_; uint8_t v___x_784_; 
v___x_783_ = lean_array_size(v_keys_778_);
v___x_784_ = lean_usize_dec_lt(v_i_782_, v___x_783_);
if (v___x_784_ == 0)
{
lean_inc(v_miss_781_);
return v_miss_781_;
}
else
{
lean_object* v_key_785_; uint8_t v___x_786_; 
v_key_785_ = lean_array_uget_borrowed(v_keys_778_, v_i_782_);
v___x_786_ = lean_name_eq(v_k_780_, v_key_785_);
if (v___x_786_ == 0)
{
size_t v___x_787_; size_t v___x_788_; 
v___x_787_ = ((size_t)1ULL);
v___x_788_ = lean_usize_add(v_i_782_, v___x_787_);
v_i_782_ = v___x_788_;
goto _start;
}
else
{
lean_object* v___x_790_; lean_object* v___x_791_; 
v___x_790_ = lean_array_uget_borrowed(v_vals_779_, v_i_782_);
lean_inc(v___x_790_);
v___x_791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_791_, 0, v___x_790_);
return v___x_791_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_keys_792_, lean_object* v_vals_793_, lean_object* v_k_794_, lean_object* v_miss_795_, lean_object* v_i_796_){
_start:
{
size_t v_i_boxed_797_; lean_object* v_res_798_; 
v_i_boxed_797_ = lean_unbox_usize(v_i_796_);
lean_dec(v_i_796_);
v_res_798_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1_spec__3___redArg(v_keys_792_, v_vals_793_, v_k_794_, v_miss_795_, v_i_boxed_797_);
lean_dec(v_miss_795_);
lean_dec(v_k_794_);
lean_dec_ref(v_vals_793_);
lean_dec_ref(v_keys_792_);
return v_res_798_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1___redArg(lean_object* v_x_799_, size_t v_x_800_, lean_object* v_x_801_){
_start:
{
if (lean_ptr_tag(v_x_799_) == 0)
{
lean_object* v_es_802_; lean_object* v___x_803_; size_t v___x_804_; size_t v___x_805_; lean_object* v_j_806_; lean_object* v___x_807_; 
v_es_802_ = lean_ctor_get(v_x_799_, 0);
v___x_803_ = lean_box(2);
v___x_804_ = ((size_t)31ULL);
v___x_805_ = lean_usize_land(v_x_800_, v___x_804_);
v_j_806_ = lean_usize_to_nat(v___x_805_);
v___x_807_ = lean_array_get_borrowed(v___x_803_, v_es_802_, v_j_806_);
lean_dec(v_j_806_);
switch(lean_obj_tag(v___x_807_))
{
case 0:
{
lean_object* v_key_808_; lean_object* v_val_809_; uint8_t v___x_810_; 
v_key_808_ = lean_ctor_get(v___x_807_, 0);
v_val_809_ = lean_ctor_get(v___x_807_, 1);
v___x_810_ = lean_name_eq(v_x_801_, v_key_808_);
if (v___x_810_ == 0)
{
lean_object* v___x_811_; 
v___x_811_ = lean_box(0);
return v___x_811_;
}
else
{
lean_object* v___x_812_; 
lean_inc(v_val_809_);
v___x_812_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_812_, 0, v_val_809_);
return v___x_812_;
}
}
case 1:
{
lean_object* v_node_813_; size_t v___x_814_; size_t v___x_815_; 
v_node_813_ = lean_ctor_get(v___x_807_, 0);
v___x_814_ = ((size_t)5ULL);
v___x_815_ = lean_usize_shift_right(v_x_800_, v___x_814_);
v_x_799_ = v_node_813_;
v_x_800_ = v___x_815_;
goto _start;
}
case 2:
{
lean_object* v___x_817_; 
v___x_817_ = lean_box(0);
return v___x_817_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_818_; lean_object* v_vs_819_; lean_object* v___x_820_; size_t v_i_821_; lean_object* v___x_822_; 
v_ks_818_ = lean_ctor_get(v_x_799_, 0);
v_vs_819_ = lean_ctor_get(v_x_799_, 1);
v___x_820_ = lean_box(0);
v_i_821_ = ((size_t)0ULL);
v___x_822_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1_spec__3___redArg(v_ks_818_, v_vs_819_, v_x_801_, v___x_820_, v_i_821_);
return v___x_822_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1___redArg___boxed(lean_object* v_x_823_, lean_object* v_x_824_, lean_object* v_x_825_){
_start:
{
size_t v_x_5983__boxed_826_; lean_object* v_res_827_; 
v_x_5983__boxed_826_ = lean_unbox_usize(v_x_824_);
lean_dec(v_x_824_);
v_res_827_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1___redArg(v_x_823_, v_x_5983__boxed_826_, v_x_825_);
lean_dec(v_x_825_);
lean_dec_ref(v_x_823_);
return v_res_827_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1___redArg(lean_object* v_x_828_, lean_object* v_x_829_){
_start:
{
uint64_t v___y_831_; 
if (lean_obj_tag(v_x_829_) == 0)
{
uint64_t v___x_834_; 
v___x_834_ = 1723ULL;
v___y_831_ = v___x_834_;
goto v___jp_830_;
}
else
{
uint64_t v_hash_835_; 
v_hash_835_ = lean_ctor_get_uint64(v_x_829_, sizeof(void*)*2);
v___y_831_ = v_hash_835_;
goto v___jp_830_;
}
v___jp_830_:
{
size_t v___x_832_; lean_object* v___x_833_; 
v___x_832_ = lean_uint64_to_usize(v___y_831_);
v___x_833_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1___redArg(v_x_828_, v___x_832_, v_x_829_);
return v___x_833_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1___redArg___boxed(lean_object* v_x_836_, lean_object* v_x_837_){
_start:
{
lean_object* v_res_838_; 
v_res_838_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1___redArg(v_x_836_, v_x_837_);
lean_dec(v_x_837_);
lean_dec_ref(v_x_836_);
return v_res_838_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__1(void){
_start:
{
lean_object* v___x_840_; lean_object* v___x_841_; 
v___x_840_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__0));
v___x_841_ = l_Lean_stringToMessageData(v___x_840_);
return v___x_841_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__3(void){
_start:
{
lean_object* v___x_843_; lean_object* v___x_844_; 
v___x_843_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__2));
v___x_844_ = l_Lean_stringToMessageData(v___x_843_);
return v___x_844_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__5(void){
_start:
{
lean_object* v___x_846_; lean_object* v___x_847_; 
v___x_846_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__4));
v___x_847_ = l_Lean_stringToMessageData(v___x_846_);
return v___x_847_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__12(void){
_start:
{
lean_object* v_cls_858_; lean_object* v___x_859_; lean_object* v___x_860_; 
v_cls_858_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__9));
v___x_859_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__11));
v___x_860_ = l_Lean_Name_append(v___x_859_, v_cls_858_);
return v___x_860_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check(uint8_t v_recursive_861_, lean_object* v_declName_862_, lean_object* v_a_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_){
_start:
{
lean_object* v___y_872_; uint8_t v_inlineIfReduce_873_; lean_object* v___y_874_; lean_object* v___y_875_; lean_object* v___y_876_; lean_object* v___y_877_; lean_object* v___y_878_; lean_object* v___y_879_; lean_object* v___y_880_; lean_object* v___y_909_; lean_object* v___y_910_; lean_object* v___y_911_; lean_object* v___y_912_; lean_object* v___y_913_; lean_object* v___y_914_; lean_object* v___y_915_; lean_object* v___y_916_; lean_object* v___y_930_; lean_object* v___y_931_; lean_object* v___y_932_; lean_object* v___y_933_; lean_object* v___y_934_; lean_object* v___y_935_; lean_object* v___y_936_; lean_object* v_toCold_941_; lean_object* v_options_942_; uint8_t v_hasTrace_943_; 
v_toCold_941_ = lean_ctor_get(v_a_868_, 0);
v_options_942_ = lean_ctor_get(v_toCold_941_, 2);
v_hasTrace_943_ = lean_ctor_get_uint8(v_options_942_, sizeof(void*)*1);
if (v_hasTrace_943_ == 0)
{
v___y_930_ = v_a_863_;
v___y_931_ = v_a_864_;
v___y_932_ = v_a_865_;
v___y_933_ = v_a_866_;
v___y_934_ = v_a_867_;
v___y_935_ = v_a_868_;
v___y_936_ = v_a_869_;
goto v___jp_929_;
}
else
{
lean_object* v_inheritedTraceOptions_944_; lean_object* v_cls_945_; lean_object* v___x_946_; uint8_t v___x_947_; 
v_inheritedTraceOptions_944_ = lean_ctor_get(v_toCold_941_, 11);
v_cls_945_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__9));
v___x_946_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__12, &l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__12_once, _init_l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__12);
v___x_947_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_944_, v_options_942_, v___x_946_);
if (v___x_947_ == 0)
{
v___y_930_ = v_a_863_;
v___y_931_ = v_a_864_;
v___y_932_ = v_a_865_;
v___y_933_ = v_a_866_;
v___y_934_ = v_a_867_;
v___y_935_ = v_a_868_;
v___y_936_ = v_a_869_;
goto v___jp_929_;
}
else
{
uint8_t v___x_948_; lean_object* v___x_949_; lean_object* v___y_950_; uint8_t v___y_951_; 
v___x_948_ = 0;
lean_inc(v_declName_862_);
v___x_949_ = l_Lean_MessageData_ofConstName(v_declName_862_, v___x_948_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__2___redArg(v_cls_945_, v___x_949_, v_a_866_, v_a_867_, v_a_868_, v_a_869_);
v___y_950_ = _res.v0;
v___y_951_ = _res.v1;
}
if (v___y_951_ == 0)
{
lean_dec(v___y_950_);
v___y_930_ = v_a_863_;
v___y_931_ = v_a_864_;
v___y_932_ = v_a_865_;
v___y_933_ = v_a_866_;
v___y_934_ = v_a_867_;
v___y_935_ = v_a_868_;
v___y_936_ = v_a_869_;
goto v___jp_929_;
}
else
{
uint8_t v_tag_952_; 
lean_dec(v_declName_862_);
v_tag_952_ = 1;
struct lean_results_1 _res = {v___y_950_, v_tag_952_};
return _res;
}
}
}
v___jp_871_:
{
lean_object* v___y_881_; uint8_t v___y_882_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getConfig___redArg(v___y_877_);
v___y_881_ = _res.v0;
v___y_882_ = _res.v1;
}
if (v___y_882_ == 0)
{
if (v_recursive_861_ == 0)
{
uint8_t v_tag_883_; 
lean_dec(v___y_881_);
lean_dec(v_declName_862_);
v_tag_883_ = 0;
struct lean_results_1 _res = {v___y_872_, v_tag_883_};
return _res;
}
else
{
if (v_inlineIfReduce_873_ == 0)
{
uint8_t v_tag_884_; 
lean_dec(v___y_881_);
lean_dec(v_declName_862_);
v_tag_884_ = 0;
struct lean_results_1 _res = {v___y_872_, v_tag_884_};
return _res;
}
else
{
lean_object* v_maxRecInlineIfReduce_885_; uint8_t v___x_886_; 
v_maxRecInlineIfReduce_885_ = lean_ctor_get(v___y_881_, 2);
lean_inc(v_maxRecInlineIfReduce_885_);
lean_dec(v___y_881_);
v___x_886_ = lean_nat_dec_lt(v_maxRecInlineIfReduce_885_, v___y_872_);
lean_dec(v_maxRecInlineIfReduce_885_);
if (v___x_886_ == 0)
{
uint8_t v_tag_887_; 
lean_dec(v_declName_862_);
v_tag_887_ = 0;
struct lean_results_1 _res = {v___y_872_, v_tag_887_};
return _res;
}
else
{
lean_object* v___y_888_; uint8_t v___y_889_; 
lean_dec(v___y_872_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getConfig___redArg(v___y_877_);
v___y_888_ = _res.v0;
v___y_889_ = _res.v1;
}
if (v___y_889_ == 0)
{
lean_object* v_maxRecInlineIfReduce_890_; lean_object* v___x_891_; uint8_t v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___y_903_; uint8_t v___y_904_; uint8_t v_tag_905_; 
v_maxRecInlineIfReduce_890_ = lean_ctor_get(v___y_888_, 2);
lean_inc(v_maxRecInlineIfReduce_890_);
lean_dec(v___y_888_);
v___x_891_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__1, &l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__1_once, _init_l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__1);
v___x_892_ = 0;
v___x_893_ = l_Lean_MessageData_ofConstName(v_declName_862_, v___x_892_);
v___x_894_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_894_, 0, v___x_891_);
lean_ctor_set(v___x_894_, 1, v___x_893_);
v___x_895_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__3, &l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__3_once, _init_l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__3);
v___x_896_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_896_, 0, v___x_894_);
lean_ctor_set(v___x_896_, 1, v___x_895_);
v___x_897_ = l_Nat_reprFast(v_maxRecInlineIfReduce_890_);
lean_dec(v_maxRecInlineIfReduce_890_);
v___x_898_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_898_, 0, v___x_897_);
v___x_899_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_899_, 0, v___x_898_);
v___x_900_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_900_, 0, v___x_896_);
lean_ctor_set(v___x_900_, 1, v___x_899_);
v___x_901_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__5, &l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__5_once, _init_l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___closed__5);
v___x_902_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_902_, 0, v___x_900_);
lean_ctor_set(v___x_902_, 1, v___x_901_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg(v___x_902_, v___y_877_, v___y_878_, v___y_879_, v___y_880_);
v___y_903_ = _res.v0;
v___y_904_ = _res.v1;
}
v_tag_905_ = 1;
struct lean_results_1 _res = {v___y_903_, v_tag_905_};
return _res;
}
else
{
uint8_t v_tag_906_; 
lean_dec(v_declName_862_);
v_tag_906_ = 1;
struct lean_results_1 _res = {v___y_888_, v_tag_906_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_907_; 
lean_dec(v___y_872_);
lean_dec(v_declName_862_);
v_tag_907_ = 1;
struct lean_results_1 _res = {v___y_881_, v_tag_907_};
return _res;
}
}
v___jp_908_:
{
lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___y_919_; uint8_t v___y_920_; 
v___x_917_ = lean_unsigned_to_nat(1u);
v___x_918_ = lean_nat_add(v___y_916_, v___x_917_);
lean_dec(v___y_916_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v___y_911_);
v___y_919_ = _res.v0;
v___y_920_ = _res.v1;
}
if (v___y_920_ == 0)
{
uint8_t v___x_921_; lean_object* v___y_922_; uint8_t v___y_923_; 
v___x_921_ = lean_unbox(v___y_919_);
lean_dec(v___y_919_);
lean_inc(v_declName_862_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getDeclAt_x3f(v_declName_862_, v___x_921_, v___y_910_, v___y_913_);
v___y_922_ = _res.v0;
v___y_923_ = _res.v1;
}
if (v___y_923_ == 0)
{
if (lean_obj_tag(v___y_922_) == 1)
{
lean_object* v_val_924_; uint8_t v___x_925_; 
v_val_924_ = lean_ctor_get(v___y_922_, 0);
lean_inc(v_val_924_);
lean_dec_ref_known(v___y_922_, 1);
v___x_925_ = l_Lean_Compiler_LCNF_Decl_inlineIfReduceAttr___redArg(v_val_924_);
lean_dec(v_val_924_);
v___y_872_ = v___x_918_;
v_inlineIfReduce_873_ = v___x_925_;
v___y_874_ = v___y_909_;
v___y_875_ = v___y_914_;
v___y_876_ = v___y_912_;
v___y_877_ = v___y_911_;
v___y_878_ = v___y_915_;
v___y_879_ = v___y_910_;
v___y_880_ = v___y_913_;
goto v___jp_871_;
}
else
{
uint8_t v___x_926_; 
lean_dec(v___y_922_);
v___x_926_ = 0;
v___y_872_ = v___x_918_;
v_inlineIfReduce_873_ = v___x_926_;
v___y_874_ = v___y_909_;
v___y_875_ = v___y_914_;
v___y_876_ = v___y_912_;
v___y_877_ = v___y_911_;
v___y_878_ = v___y_915_;
v___y_879_ = v___y_910_;
v___y_880_ = v___y_913_;
goto v___jp_871_;
}
}
else
{
uint8_t v_tag_927_; 
lean_dec(v___x_918_);
lean_dec(v_declName_862_);
v_tag_927_ = 1;
struct lean_results_1 _res = {v___y_922_, v_tag_927_};
return _res;
}
}
else
{
uint8_t v_tag_928_; 
lean_dec(v___x_918_);
lean_dec(v_declName_862_);
v_tag_928_ = 1;
struct lean_results_1 _res = {v___y_919_, v_tag_928_};
return _res;
}
}
v___jp_929_:
{
lean_object* v_inlineStackOccs_937_; lean_object* v___x_938_; 
v_inlineStackOccs_937_ = lean_ctor_get(v___y_930_, 3);
v___x_938_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1___redArg(v_inlineStackOccs_937_, v_declName_862_);
if (!lean_is_scalar(v___x_938_))
{
lean_object* v_val_940_; 
v_val_940_ = lean_ctor_get(v___x_938_, 0);
lean_inc(v_val_940_);
lean_dec_ref_known(v___x_938_, 1);
v___y_909_ = v___y_930_;
v___y_910_ = v___y_935_;
v___y_911_ = v___y_933_;
v___y_912_ = v___y_932_;
v___y_913_ = v___y_936_;
v___y_914_ = v___y_931_;
v___y_915_ = v___y_934_;
v___y_916_ = v_val_940_;
goto v___jp_908_;
}
else
{
lean_object* v___x_939_; 
v___x_939_ = lean_unsigned_to_nat(0u);
v___y_909_ = v___y_930_;
v___y_910_ = v___y_935_;
v___y_911_ = v___y_933_;
v___y_912_ = v___y_932_;
v___y_913_ = v___y_936_;
v___y_914_ = v___y_931_;
v___y_915_ = v___y_934_;
v___y_916_ = v___x_939_;
goto v___jp_908_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check___boxed(lean_object* v_recursive_953_, lean_object* v_declName_954_, lean_object* v_a_955_, lean_object* v_a_956_, lean_object* v_a_957_, lean_object* v_a_958_, lean_object* v_a_959_, lean_object* v_a_960_, lean_object* v_a_961_, lean_object* v_a_962_){
_start:
{
uint8_t v_recursive_boxed_963_; lean_object* v_res_964_; 
v_recursive_boxed_963_ = lean_unbox(v_recursive_953_);
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check(v_recursive_boxed_963_, v_declName_954_, v_a_955_, v_a_956_, v_a_957_, v_a_958_, v_a_959_, v_a_960_, v_a_961_);
v_res_964_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_964_, 0, _res.v0);
}
lean_dec(v_a_961_);
lean_dec_ref(v_a_960_);
lean_dec(v_a_959_);
lean_dec_ref(v_a_958_);
lean_dec_ref(v_a_957_);
lean_dec(v_a_956_);
lean_dec_ref(v_a_955_);
return v_res_964_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1(lean_object* v_00_u03b2_965_, lean_object* v_x_966_, lean_object* v_x_967_){
_start:
{
lean_object* v___x_968_; 
v___x_968_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1___redArg(v_x_966_, v_x_967_);
return v___x_968_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1___boxed(lean_object* v_00_u03b2_969_, lean_object* v_x_970_, lean_object* v_x_971_){
_start:
{
lean_object* v_res_972_; 
v_res_972_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1(v_00_u03b2_969_, v_x_970_, v_x_971_);
lean_dec(v_x_971_);
lean_dec_ref(v_x_970_);
return v_res_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1(lean_object* v_00_u03b2_973_, lean_object* v_x_974_, size_t v_x_975_, lean_object* v_x_976_){
_start:
{
lean_object* v___x_977_; 
v___x_977_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1___redArg(v_x_974_, v_x_975_, v_x_976_);
return v___x_977_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1___boxed(lean_object* v_00_u03b2_978_, lean_object* v_x_979_, lean_object* v_x_980_, lean_object* v_x_981_){
_start:
{
size_t v_x_6292__boxed_982_; lean_object* v_res_983_; 
v_x_6292__boxed_982_ = lean_unbox_usize(v_x_980_);
lean_dec(v_x_980_);
v_res_983_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1(v_00_u03b2_978_, v_x_979_, v_x_6292__boxed_982_, v_x_981_);
lean_dec(v_x_981_);
lean_dec_ref(v_x_979_);
return v_res_983_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_984_, lean_object* v_keys_985_, lean_object* v_vals_986_, lean_object* v_heq_987_, lean_object* v_k_988_, lean_object* v_miss_989_, size_t v_i_990_){
_start:
{
lean_object* v___x_991_; 
v___x_991_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1_spec__3___redArg(v_keys_985_, v_vals_986_, v_k_988_, v_miss_989_, v_i_990_);
return v___x_991_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_992_, lean_object* v_keys_993_, lean_object* v_vals_994_, lean_object* v_heq_995_, lean_object* v_k_996_, lean_object* v_miss_997_, lean_object* v_i_998_){
_start:
{
size_t v_i_boxed_999_; lean_object* v_res_1000_; 
v_i_boxed_999_ = lean_unbox_usize(v_i_998_);
lean_dec(v_i_998_);
v_res_1000_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__1_spec__1_spec__3(v_00_u03b2_992_, v_keys_993_, v_vals_994_, v_heq_995_, v_k_996_, v_miss_997_, v_i_boxed_999_);
lean_dec(v_miss_997_);
lean_dec(v_k_996_);
lean_dec_ref(v_vals_994_);
lean_dec_ref(v_keys_993_);
return v_res_1000_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_withInlining___redArg(lean_object* v_value_1003_, uint8_t v_recursive_1004_, lean_object* v_x_1005_, lean_object* v_a_1006_, lean_object* v_a_1007_, lean_object* v_a_1008_, lean_object* v_a_1009_, lean_object* v_a_1010_, lean_object* v_a_1011_, lean_object* v_a_1012_){
_start:
{
if (lean_obj_tag(v_value_1003_) == 3)
{
lean_object* v_declName_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___y_1017_; uint8_t v___y_1018_; 
v_declName_1014_ = lean_ctor_get(v_value_1003_, 0);
lean_inc_n(v_declName_1014_, 2);
lean_dec_ref_known(v_value_1003_, 3);
v___x_1015_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_withInlining___redArg___closed__0));
v___x_1016_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_withInlining___redArg___closed__1));
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check(v_recursive_1004_, v_declName_1014_, v_a_1006_, v_a_1007_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_);
v___y_1017_ = _res.v0;
v___y_1018_ = _res.v1;
}
if (v___y_1018_ == 0)
{
lean_object* v_declName_1019_; lean_object* v_config_1020_; lean_object* v_inlineStack_1021_; lean_object* v_inlineStackOccs_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; 
v_declName_1019_ = lean_ctor_get(v_a_1006_, 0);
v_config_1020_ = lean_ctor_get(v_a_1006_, 1);
v_inlineStack_1021_ = lean_ctor_get(v_a_1006_, 2);
v_inlineStackOccs_1022_ = lean_ctor_get(v_a_1006_, 3);
lean_inc(v_inlineStack_1021_);
lean_inc(v_declName_1014_);
v___x_1023_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1023_, 0, v_declName_1014_);
lean_ctor_set(v___x_1023_, 1, v_inlineStack_1021_);
lean_inc_ref(v_inlineStackOccs_1022_);
v___x_1024_ = l_Lean_PersistentHashMap_insert___redArg(v___x_1015_, v___x_1016_, v_inlineStackOccs_1022_, v_declName_1014_, v___y_1017_);
lean_inc_ref(v_config_1020_);
lean_inc(v_declName_1019_);
v___x_1025_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1025_, 0, v_declName_1019_);
lean_ctor_set(v___x_1025_, 1, v_config_1020_);
lean_ctor_set(v___x_1025_, 2, v___x_1023_);
lean_ctor_set(v___x_1025_, 3, v___x_1024_);
lean_inc(v_a_1012_);
lean_inc_ref(v_a_1011_);
lean_inc(v_a_1010_);
lean_inc_ref(v_a_1009_);
lean_inc_ref(v_a_1008_);
lean_inc(v_a_1007_);
v___x_1026_ = lean_apply_8(v_x_1005_, v___x_1025_, v_a_1007_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1026_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1026_);
lean_dec_ref(v___x_1026_);
return _res;
}
else
{
uint8_t v_tag_1027_; 
lean_dec(v_declName_1014_);
lean_dec_ref(v_x_1005_);
v_tag_1027_ = 1;
struct lean_results_1 _res = {v___y_1017_, v_tag_1027_};
return _res;
}
}
else
{
lean_object* v___x_1028_; 
lean_dec(v_value_1003_);
lean_inc(v_a_1012_);
lean_inc_ref(v_a_1011_);
lean_inc(v_a_1010_);
lean_inc_ref(v_a_1009_);
lean_inc_ref(v_a_1008_);
lean_inc(v_a_1007_);
lean_inc_ref(v_a_1006_);
v___x_1028_ = lean_apply_8(v_x_1005_, v_a_1006_, v_a_1007_, v_a_1008_, v_a_1009_, v_a_1010_, v_a_1011_, v_a_1012_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1028_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1028_);
lean_dec_ref(v___x_1028_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_withInlining___redArg___boxed(lean_object* v_value_1029_, lean_object* v_recursive_1030_, lean_object* v_x_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_, lean_object* v_a_1039_){
_start:
{
uint8_t v_recursive_boxed_1040_; lean_object* v_res_1041_; 
v_recursive_boxed_1040_ = lean_unbox(v_recursive_1030_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_withInlining___redArg(v_value_1029_, v_recursive_boxed_1040_, v_x_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
v_res_1041_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1041_, 0, _res.v0);
}
lean_dec(v_a_1038_);
lean_dec_ref(v_a_1037_);
lean_dec(v_a_1036_);
lean_dec_ref(v_a_1035_);
lean_dec_ref(v_a_1034_);
lean_dec(v_a_1033_);
lean_dec_ref(v_a_1032_);
return v_res_1041_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_withInlining(lean_object* v_00_u03b1_1042_, lean_object* v_value_1043_, uint8_t v_recursive_1044_, lean_object* v_x_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_){
_start:
{
if (lean_obj_tag(v_value_1043_) == 3)
{
lean_object* v_declName_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___y_1057_; uint8_t v___y_1058_; 
v_declName_1054_ = lean_ctor_get(v_value_1043_, 0);
lean_inc_n(v_declName_1054_, 2);
lean_dec_ref_known(v_value_1043_, 3);
v___x_1055_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_withInlining___redArg___closed__0));
v___x_1056_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_withInlining___redArg___closed__1));
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check(v_recursive_1044_, v_declName_1054_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_);
v___y_1057_ = _res.v0;
v___y_1058_ = _res.v1;
}
if (v___y_1058_ == 0)
{
lean_object* v_declName_1059_; lean_object* v_config_1060_; lean_object* v_inlineStack_1061_; lean_object* v_inlineStackOccs_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; 
v_declName_1059_ = lean_ctor_get(v_a_1046_, 0);
v_config_1060_ = lean_ctor_get(v_a_1046_, 1);
v_inlineStack_1061_ = lean_ctor_get(v_a_1046_, 2);
v_inlineStackOccs_1062_ = lean_ctor_get(v_a_1046_, 3);
lean_inc(v_inlineStack_1061_);
lean_inc(v_declName_1054_);
v___x_1063_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1063_, 0, v_declName_1054_);
lean_ctor_set(v___x_1063_, 1, v_inlineStack_1061_);
lean_inc_ref(v_inlineStackOccs_1062_);
v___x_1064_ = l_Lean_PersistentHashMap_insert___redArg(v___x_1055_, v___x_1056_, v_inlineStackOccs_1062_, v_declName_1054_, v___y_1057_);
lean_inc_ref(v_config_1060_);
lean_inc(v_declName_1059_);
v___x_1065_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1065_, 0, v_declName_1059_);
lean_ctor_set(v___x_1065_, 1, v_config_1060_);
lean_ctor_set(v___x_1065_, 2, v___x_1063_);
lean_ctor_set(v___x_1065_, 3, v___x_1064_);
lean_inc(v_a_1052_);
lean_inc_ref(v_a_1051_);
lean_inc(v_a_1050_);
lean_inc_ref(v_a_1049_);
lean_inc_ref(v_a_1048_);
lean_inc(v_a_1047_);
v___x_1066_ = lean_apply_8(v_x_1045_, v___x_1065_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1066_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1066_);
lean_dec_ref(v___x_1066_);
return _res;
}
else
{
uint8_t v_tag_1067_; 
lean_dec(v_declName_1054_);
lean_dec_ref(v_x_1045_);
v_tag_1067_ = 1;
struct lean_results_1 _res = {v___y_1057_, v_tag_1067_};
return _res;
}
}
else
{
lean_object* v___x_1068_; 
lean_dec(v_value_1043_);
lean_inc(v_a_1052_);
lean_inc_ref(v_a_1051_);
lean_inc(v_a_1050_);
lean_inc_ref(v_a_1049_);
lean_inc_ref(v_a_1048_);
lean_inc(v_a_1047_);
lean_inc_ref(v_a_1046_);
v___x_1068_ = lean_apply_8(v_x_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1068_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1068_);
lean_dec_ref(v___x_1068_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_withInlining___boxed(lean_object* v_00_u03b1_1069_, lean_object* v_value_1070_, lean_object* v_recursive_1071_, lean_object* v_x_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_){
_start:
{
uint8_t v_recursive_boxed_1081_; lean_object* v_res_1082_; 
v_recursive_boxed_1081_ = lean_unbox(v_recursive_1071_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_withInlining(v_00_u03b1_1069_, v_value_1070_, v_recursive_boxed_1081_, v_x_1072_, v_a_1073_, v_a_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_);
v_res_1082_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1082_, 0, _res.v0);
}
lean_dec(v_a_1079_);
lean_dec_ref(v_a_1078_);
lean_dec(v_a_1077_);
lean_dec_ref(v_a_1076_);
lean_dec_ref(v_a_1075_);
lean_dec(v_a_1074_);
lean_dec_ref(v_a_1073_);
return v_res_1082_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1084_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__0));
v___x_1085_ = l_Lean_stringToMessageData(v___x_1084_);
return v___x_1085_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg(lean_object* v_as_x27_1091_, lean_object* v_b_1092_){
_start:
{
if (!lean_is_scalar(v_as_x27_1091_))
{
lean_object* v_snd_1095_; lean_object* v_head_1096_; lean_object* v_tail_1097_; lean_object* v_fst_1098_; lean_object* v___x_1100_; uint8_t v_isShared_1101_; uint8_t v_isSharedCheck_1142_; 
v_snd_1095_ = lean_ctor_get(v_b_1092_, 1);
lean_inc(v_snd_1095_);
v_head_1096_ = lean_ctor_get(v_as_x27_1091_, 0);
v_tail_1097_ = lean_ctor_get(v_as_x27_1091_, 1);
v_fst_1098_ = lean_ctor_get(v_b_1092_, 0);
v_isSharedCheck_1142_ = !lean_is_exclusive(v_b_1092_);
if (v_isSharedCheck_1142_ == 0)
{
lean_object* v_unused_1143_; 
v_unused_1143_ = lean_ctor_get(v_b_1092_, 1);
lean_dec(v_unused_1143_);
v___x_1100_ = v_b_1092_;
v_isShared_1101_ = v_isSharedCheck_1142_;
goto v_resetjp_1099_;
}
else
{
lean_inc(v_fst_1098_);
lean_dec(v_b_1092_);
v___x_1100_ = lean_box(0);
v_isShared_1101_ = v_isSharedCheck_1142_;
goto v_resetjp_1099_;
}
v_resetjp_1099_:
{
lean_object* v_fst_1102_; lean_object* v_snd_1103_; lean_object* v___x_1105_; uint8_t v_isShared_1106_; uint8_t v_isSharedCheck_1141_; 
v_fst_1102_ = lean_ctor_get(v_snd_1095_, 0);
v_snd_1103_ = lean_ctor_get(v_snd_1095_, 1);
v_isSharedCheck_1141_ = !lean_is_exclusive(v_snd_1095_);
if (v_isSharedCheck_1141_ == 0)
{
v___x_1105_ = v_snd_1095_;
v_isShared_1106_ = v_isSharedCheck_1141_;
goto v_resetjp_1104_;
}
else
{
lean_inc(v_snd_1103_);
lean_inc(v_fst_1102_);
lean_dec(v_snd_1095_);
v___x_1105_ = lean_box(0);
v_isShared_1106_ = v_isSharedCheck_1141_;
goto v_resetjp_1104_;
}
v_resetjp_1104_:
{
uint8_t v___x_1107_; 
v___x_1107_ = lean_name_eq(v_fst_1102_, v_head_1096_);
if (v___x_1107_ == 0)
{
lean_object* v___x_1108_; lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1114_; 
lean_dec(v_snd_1103_);
lean_dec(v_fst_1102_);
v___x_1108_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__1, &l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__1);
lean_inc_n(v_head_1096_, 2);
v___x_1109_ = l_Lean_MessageData_ofConstName(v_head_1096_, v___x_1107_);
v___x_1110_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1110_, 0, v___x_1109_);
lean_ctor_set(v___x_1110_, 1, v___x_1108_);
v___x_1111_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1111_, 0, v_fst_1098_);
lean_ctor_set(v___x_1111_, 1, v___x_1110_);
v___x_1112_ = lean_box(v___x_1107_);
if (v_isShared_1106_ == 0)
{
lean_ctor_set(v___x_1105_, 1, v___x_1112_);
lean_ctor_set(v___x_1105_, 0, v_head_1096_);
v___x_1114_ = v___x_1105_;
goto v_reusejp_1113_;
}
else
{
lean_object* v_reuseFailAlloc_1120_; 
v_reuseFailAlloc_1120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1120_, 0, v_head_1096_);
lean_ctor_set(v_reuseFailAlloc_1120_, 1, v___x_1112_);
v___x_1114_ = v_reuseFailAlloc_1120_;
goto v_reusejp_1113_;
}
v_reusejp_1113_:
{
lean_object* v___x_1116_; 
if (v_isShared_1101_ == 0)
{
lean_ctor_set(v___x_1100_, 1, v___x_1114_);
lean_ctor_set(v___x_1100_, 0, v___x_1111_);
v___x_1116_ = v___x_1100_;
goto v_reusejp_1115_;
}
else
{
lean_object* v_reuseFailAlloc_1119_; 
v_reuseFailAlloc_1119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1119_, 0, v___x_1111_);
lean_ctor_set(v_reuseFailAlloc_1119_, 1, v___x_1114_);
v___x_1116_ = v_reuseFailAlloc_1119_;
goto v_reusejp_1115_;
}
v_reusejp_1115_:
{
v_as_x27_1091_ = v_tail_1097_;
v_b_1092_ = v___x_1116_;
goto _start;
}
}
}
else
{
uint8_t v___x_1121_; 
v___x_1121_ = lean_unbox(v_snd_1103_);
if (v___x_1121_ == 0)
{
lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1126_; 
lean_dec(v_snd_1103_);
v___x_1122_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__4));
v___x_1123_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1123_, 0, v_fst_1098_);
lean_ctor_set(v___x_1123_, 1, v___x_1122_);
v___x_1124_ = lean_box(v___x_1107_);
if (v_isShared_1106_ == 0)
{
lean_ctor_set(v___x_1105_, 1, v___x_1124_);
v___x_1126_ = v___x_1105_;
goto v_reusejp_1125_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v_fst_1102_);
lean_ctor_set(v_reuseFailAlloc_1132_, 1, v___x_1124_);
v___x_1126_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1125_;
}
v_reusejp_1125_:
{
lean_object* v___x_1128_; 
if (v_isShared_1101_ == 0)
{
lean_ctor_set(v___x_1100_, 1, v___x_1126_);
lean_ctor_set(v___x_1100_, 0, v___x_1123_);
v___x_1128_ = v___x_1100_;
goto v_reusejp_1127_;
}
else
{
lean_object* v_reuseFailAlloc_1131_; 
v_reuseFailAlloc_1131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1131_, 0, v___x_1123_);
lean_ctor_set(v_reuseFailAlloc_1131_, 1, v___x_1126_);
v___x_1128_ = v_reuseFailAlloc_1131_;
goto v_reusejp_1127_;
}
v_reusejp_1127_:
{
v_as_x27_1091_ = v_tail_1097_;
v_b_1092_ = v___x_1128_;
goto _start;
}
}
}
else
{
lean_object* v___x_1134_; 
if (v_isShared_1106_ == 0)
{
v___x_1134_ = v___x_1105_;
goto v_reusejp_1133_;
}
else
{
lean_object* v_reuseFailAlloc_1140_; 
v_reuseFailAlloc_1140_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1140_, 0, v_fst_1102_);
lean_ctor_set(v_reuseFailAlloc_1140_, 1, v_snd_1103_);
v___x_1134_ = v_reuseFailAlloc_1140_;
goto v_reusejp_1133_;
}
v_reusejp_1133_:
{
lean_object* v___x_1136_; 
if (v_isShared_1101_ == 0)
{
lean_ctor_set(v___x_1100_, 1, v___x_1134_);
v___x_1136_ = v___x_1100_;
goto v_reusejp_1135_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v_fst_1098_);
lean_ctor_set(v_reuseFailAlloc_1139_, 1, v___x_1134_);
v___x_1136_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1135_;
}
v_reusejp_1135_:
{
v_as_x27_1091_ = v_tail_1097_;
v_b_1092_ = v___x_1136_;
goto _start;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_1094_; 
v_tag_1094_ = 0;
struct lean_results_1 _res = {v_b_1092_, v_tag_1094_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___boxed(lean_object* v_as_x27_1144_, lean_object* v_b_1145_, lean_object* v___y_1146_){
_start:
{
lean_object* v_res_1147_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg(v_as_x27_1144_, v_b_1145_);
v_res_1147_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1147_, 0, _res.v0);
}
lean_dec(v_as_x27_1144_);
return v_res_1147_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__0(void){
_start:
{
lean_object* v___x_1148_; lean_object* v___x_1149_; 
v___x_1148_ = l_Lean_maxRecDepthErrorMessage;
v___x_1149_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1149_, 0, v___x_1148_);
return v___x_1149_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__1(void){
_start:
{
lean_object* v___x_1150_; lean_object* v___x_1151_; 
v___x_1150_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__0, &l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__0_once, _init_l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__0);
v___x_1151_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1151_, 0, v___x_1150_);
return v___x_1151_;
}
}
static lean_object* _init_l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__3(void){
_start:
{
lean_object* v___x_1153_; lean_object* v___x_1154_; 
v___x_1153_ = ((lean_object*)(l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__2));
v___x_1154_ = l_Lean_stringToMessageData(v___x_1153_);
return v___x_1154_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg(lean_object* v_a_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_, lean_object* v_a_1160_, lean_object* v_a_1161_){
_start:
{
lean_object* v_inlineStack_1163_; 
v_inlineStack_1163_ = lean_ctor_get(v_a_1155_, 2);
if (!lean_is_scalar(v_inlineStack_1163_))
{
lean_object* v_head_1167_; lean_object* v_tail_1168_; uint8_t v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___y_1176_; uint8_t v___y_1177_; lean_object* v_fst_1178_; lean_object* v___x_1180_; uint8_t v_isShared_1181_; uint8_t v_isSharedCheck_1188_; 
v_head_1167_ = lean_ctor_get(v_inlineStack_1163_, 0);
v_tail_1168_ = lean_ctor_get(v_inlineStack_1163_, 1);
v___x_1169_ = 0;
lean_inc_n(v_head_1167_, 2);
v___x_1170_ = l_Lean_MessageData_ofConstName(v_head_1167_, v___x_1169_);
v___x_1171_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__1, &l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg___closed__1);
v___x_1172_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1170_);
lean_ctor_set(v___x_1172_, 1, v___x_1171_);
v___x_1173_ = lean_box(v___x_1169_);
v___x_1174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1174_, 0, v_head_1167_);
lean_ctor_set(v___x_1174_, 1, v___x_1173_);
v___x_1175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1175_, 0, v___x_1172_);
lean_ctor_set(v___x_1175_, 1, v___x_1174_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg(v_tail_1168_, v___x_1175_);
v___y_1176_ = _res.v0;
v___y_1177_ = _res.v1;
}
v_fst_1178_ = lean_ctor_get(v___y_1176_, 0);
v_isSharedCheck_1188_ = !lean_is_exclusive(v___y_1176_);
if (v_isSharedCheck_1188_ == 0)
{
lean_object* v_unused_1189_; 
v_unused_1189_ = lean_ctor_get(v___y_1176_, 1);
lean_dec(v_unused_1189_);
v___x_1180_ = v___y_1176_;
v_isShared_1181_ = v_isSharedCheck_1188_;
goto v_resetjp_1179_;
}
else
{
lean_inc(v_fst_1178_);
lean_dec(v___y_1176_);
v___x_1180_ = lean_box(0);
v_isShared_1181_ = v_isSharedCheck_1188_;
goto v_resetjp_1179_;
}
v_resetjp_1179_:
{
lean_object* v___x_1182_; lean_object* v___x_1184_; 
v___x_1182_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__3, &l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__3_once, _init_l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__3);
if (v_isShared_1181_ == 0)
{
lean_ctor_set_tag(v___x_1180_, 8);
lean_ctor_set(v___x_1180_, 1, v_fst_1178_);
lean_ctor_set(v___x_1180_, 0, v___x_1182_);
v___x_1184_ = v___x_1180_;
goto v_reusejp_1183_;
}
else
{
lean_object* v_reuseFailAlloc_1187_; 
v_reuseFailAlloc_1187_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1187_, 0, v___x_1182_);
lean_ctor_set(v_reuseFailAlloc_1187_, 1, v_fst_1178_);
v___x_1184_ = v_reuseFailAlloc_1187_;
goto v_reusejp_1183_;
}
v_reusejp_1183_:
{
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg(v___x_1184_, v_a_1158_, v_a_1159_, v_a_1160_, v_a_1161_);
}
}
}
else
{
lean_object* v___x_1164_; 
v___x_1164_ = lean_obj_once(&l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__1, &l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__1_once, _init_l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___closed__1);
return l_Lean_throwError___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withInlining_check_spec__0___redArg(v___x_1164_, v_a_1158_, v_a_1159_, v_a_1160_, v_a_1161_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg___boxed(lean_object* v_a_1190_, lean_object* v_a_1191_, lean_object* v_a_1192_, lean_object* v_a_1193_, lean_object* v_a_1194_, lean_object* v_a_1195_, lean_object* v_a_1196_, lean_object* v_a_1197_){
_start:
{
lean_object* v_res_1198_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg(v_a_1190_, v_a_1191_, v_a_1192_, v_a_1193_, v_a_1194_, v_a_1195_, v_a_1196_);
v_res_1198_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1198_, 0, _res.v0);
}
lean_dec(v_a_1196_);
lean_dec_ref(v_a_1195_);
lean_dec(v_a_1194_);
lean_dec_ref(v_a_1193_);
lean_dec_ref(v_a_1192_);
lean_dec(v_a_1191_);
lean_dec_ref(v_a_1190_);
return v_res_1198_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth(lean_object* v_00_u03b1_1199_, lean_object* v_a_1200_, lean_object* v_a_1201_, lean_object* v_a_1202_, lean_object* v_a_1203_, lean_object* v_a_1204_, lean_object* v_a_1205_, lean_object* v_a_1206_){
_start:
{
return l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg(v_a_1200_, v_a_1201_, v_a_1202_, v_a_1203_, v_a_1204_, v_a_1205_, v_a_1206_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___boxed(lean_object* v_00_u03b1_1210_, lean_object* v_a_1211_, lean_object* v_a_1212_, lean_object* v_a_1213_, lean_object* v_a_1214_, lean_object* v_a_1215_, lean_object* v_a_1216_, lean_object* v_a_1217_, lean_object* v_a_1218_){
_start:
{
lean_object* v_res_1219_; 
{
struct lean_results_1 _res = l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth(v_00_u03b1_1210_, v_a_1211_, v_a_1212_, v_a_1213_, v_a_1214_, v_a_1215_, v_a_1216_, v_a_1217_);
v_res_1219_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1219_, 0, _res.v0);
}
lean_dec(v_a_1217_);
lean_dec_ref(v_a_1216_);
lean_dec(v_a_1215_);
lean_dec_ref(v_a_1214_);
lean_dec_ref(v_a_1213_);
lean_dec(v_a_1212_);
lean_dec_ref(v_a_1211_);
return v_res_1219_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0(lean_object* v_as_1220_, lean_object* v_as_x27_1221_, lean_object* v_b_1222_, lean_object* v_a_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___redArg(v_as_x27_1221_, v_b_1222_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0___boxed(lean_object* v_as_1234_, lean_object* v_as_x27_1235_, lean_object* v_b_1236_, lean_object* v_a_1237_, lean_object* v___y_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_){
_start:
{
lean_object* v_res_1246_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth_spec__0(v_as_1234_, v_as_x27_1235_, v_b_1236_, v_a_1237_, v___y_1238_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_);
v_res_1246_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1246_, 0, _res.v0);
}
lean_dec(v___y_1244_);
lean_dec_ref(v___y_1243_);
lean_dec(v___y_1242_);
lean_dec_ref(v___y_1241_);
lean_dec_ref(v___y_1240_);
lean_dec(v___y_1239_);
lean_dec_ref(v___y_1238_);
lean_dec(v_as_x27_1235_);
lean_dec(v_as_1234_);
return v_res_1246_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_withIncRecDepth___redArg(lean_object* v_x_1247_, lean_object* v_a_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_){
_start:
{
lean_object* v_toCold_1256_; lean_object* v_currRecDepth_1257_; lean_object* v_ref_1258_; uint16_t v_optionFlags_1259_; uint8_t v_suppressElabErrors_1260_; uint8_t v_checkDeprecated_1261_; uint8_t v_isRecordingDeps_1262_; lean_object* v_maxRecDepth_1268_; lean_object* v___x_1269_; uint8_t v___x_1270_; 
v_toCold_1256_ = lean_ctor_get(v_a_1253_, 0);
v_currRecDepth_1257_ = lean_ctor_get(v_a_1253_, 1);
v_ref_1258_ = lean_ctor_get(v_a_1253_, 2);
v_optionFlags_1259_ = lean_ctor_get_uint16(v_a_1253_, sizeof(void*)*3);
v_suppressElabErrors_1260_ = lean_ctor_get_uint8(v_a_1253_, sizeof(void*)*3 + 2);
v_checkDeprecated_1261_ = lean_ctor_get_uint8(v_a_1253_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1262_ = lean_ctor_get_uint8(v_a_1253_, sizeof(void*)*3 + 4);
v_maxRecDepth_1268_ = lean_ctor_get(v_toCold_1256_, 3);
v___x_1269_ = lean_unsigned_to_nat(0u);
v___x_1270_ = lean_nat_dec_eq(v_maxRecDepth_1268_, v___x_1269_);
if (v___x_1270_ == 0)
{
uint8_t v___x_1271_; 
v___x_1271_ = lean_nat_dec_eq(v_currRecDepth_1257_, v_maxRecDepth_1268_);
if (v___x_1271_ == 0)
{
goto v___jp_1263_;
}
else
{
lean_dec_ref(v_x_1247_);
return l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg(v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v_a_1253_, v_a_1254_);
}
}
else
{
goto v___jp_1263_;
}
v___jp_1263_:
{
lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; 
v___x_1264_ = lean_unsigned_to_nat(1u);
v___x_1265_ = lean_nat_add(v_currRecDepth_1257_, v___x_1264_);
lean_inc(v_ref_1258_);
lean_inc_ref(v_toCold_1256_);
v___x_1266_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1266_, 0, v_toCold_1256_);
lean_ctor_set(v___x_1266_, 1, v___x_1265_);
lean_ctor_set(v___x_1266_, 2, v_ref_1258_);
lean_ctor_set_uint16(v___x_1266_, sizeof(void*)*3, v_optionFlags_1259_);
lean_ctor_set_uint8(v___x_1266_, sizeof(void*)*3 + 2, v_suppressElabErrors_1260_);
lean_ctor_set_uint8(v___x_1266_, sizeof(void*)*3 + 3, v_checkDeprecated_1261_);
lean_ctor_set_uint8(v___x_1266_, sizeof(void*)*3 + 4, v_isRecordingDeps_1262_);
lean_inc(v_a_1254_);
lean_inc(v_a_1252_);
lean_inc_ref(v_a_1251_);
lean_inc_ref(v_a_1250_);
lean_inc(v_a_1249_);
lean_inc_ref(v_a_1248_);
v___x_1267_ = lean_apply_8(v_x_1247_, v_a_1248_, v_a_1249_, v_a_1250_, v_a_1251_, v_a_1252_, v___x_1266_, v_a_1254_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1267_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1267_);
lean_dec_ref(v___x_1267_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_withIncRecDepth___redArg___boxed(lean_object* v_x_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_, lean_object* v_a_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_){
_start:
{
lean_object* v_res_1283_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_withIncRecDepth___redArg(v_x_1274_, v_a_1275_, v_a_1276_, v_a_1277_, v_a_1278_, v_a_1279_, v_a_1280_, v_a_1281_);
v_res_1283_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1283_, 0, _res.v0);
}
lean_dec(v_a_1281_);
lean_dec_ref(v_a_1280_);
lean_dec(v_a_1279_);
lean_dec_ref(v_a_1278_);
lean_dec_ref(v_a_1277_);
lean_dec(v_a_1276_);
lean_dec_ref(v_a_1275_);
return v_res_1283_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_withIncRecDepth(lean_object* v_00_u03b1_1284_, lean_object* v_x_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_, lean_object* v_a_1288_, lean_object* v_a_1289_, lean_object* v_a_1290_, lean_object* v_a_1291_, lean_object* v_a_1292_){
_start:
{
lean_object* v_toCold_1294_; lean_object* v_currRecDepth_1295_; lean_object* v_ref_1296_; uint16_t v_optionFlags_1297_; uint8_t v_suppressElabErrors_1298_; uint8_t v_checkDeprecated_1299_; uint8_t v_isRecordingDeps_1300_; lean_object* v_maxRecDepth_1306_; lean_object* v___x_1307_; uint8_t v___x_1308_; 
v_toCold_1294_ = lean_ctor_get(v_a_1291_, 0);
v_currRecDepth_1295_ = lean_ctor_get(v_a_1291_, 1);
v_ref_1296_ = lean_ctor_get(v_a_1291_, 2);
v_optionFlags_1297_ = lean_ctor_get_uint16(v_a_1291_, sizeof(void*)*3);
v_suppressElabErrors_1298_ = lean_ctor_get_uint8(v_a_1291_, sizeof(void*)*3 + 2);
v_checkDeprecated_1299_ = lean_ctor_get_uint8(v_a_1291_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1300_ = lean_ctor_get_uint8(v_a_1291_, sizeof(void*)*3 + 4);
v_maxRecDepth_1306_ = lean_ctor_get(v_toCold_1294_, 3);
v___x_1307_ = lean_unsigned_to_nat(0u);
v___x_1308_ = lean_nat_dec_eq(v_maxRecDepth_1306_, v___x_1307_);
if (v___x_1308_ == 0)
{
uint8_t v___x_1309_; 
v___x_1309_ = lean_nat_dec_eq(v_currRecDepth_1295_, v_maxRecDepth_1306_);
if (v___x_1309_ == 0)
{
goto v___jp_1301_;
}
else
{
lean_dec_ref(v_x_1285_);
return l___private_Lean_Compiler_LCNF_Simp_SimpM_0__Lean_Compiler_LCNF_Simp_withIncRecDepth_throwMaxRecDepth___redArg(v_a_1286_, v_a_1287_, v_a_1288_, v_a_1289_, v_a_1290_, v_a_1291_, v_a_1292_);
}
}
else
{
goto v___jp_1301_;
}
v___jp_1301_:
{
lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; 
v___x_1302_ = lean_unsigned_to_nat(1u);
v___x_1303_ = lean_nat_add(v_currRecDepth_1295_, v___x_1302_);
lean_inc(v_ref_1296_);
lean_inc_ref(v_toCold_1294_);
v___x_1304_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1304_, 0, v_toCold_1294_);
lean_ctor_set(v___x_1304_, 1, v___x_1303_);
lean_ctor_set(v___x_1304_, 2, v_ref_1296_);
lean_ctor_set_uint16(v___x_1304_, sizeof(void*)*3, v_optionFlags_1297_);
lean_ctor_set_uint8(v___x_1304_, sizeof(void*)*3 + 2, v_suppressElabErrors_1298_);
lean_ctor_set_uint8(v___x_1304_, sizeof(void*)*3 + 3, v_checkDeprecated_1299_);
lean_ctor_set_uint8(v___x_1304_, sizeof(void*)*3 + 4, v_isRecordingDeps_1300_);
lean_inc(v_a_1292_);
lean_inc(v_a_1290_);
lean_inc_ref(v_a_1289_);
lean_inc_ref(v_a_1288_);
lean_inc(v_a_1287_);
lean_inc_ref(v_a_1286_);
v___x_1305_ = lean_apply_8(v_x_1285_, v_a_1286_, v_a_1287_, v_a_1288_, v_a_1289_, v_a_1290_, v___x_1304_, v_a_1292_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1305_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1305_);
lean_dec_ref(v___x_1305_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_withIncRecDepth___boxed(lean_object* v_00_u03b1_1312_, lean_object* v_x_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_, lean_object* v_a_1318_, lean_object* v_a_1319_, lean_object* v_a_1320_, lean_object* v_a_1321_){
_start:
{
lean_object* v_res_1322_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_withIncRecDepth(v_00_u03b1_1312_, v_x_1313_, v_a_1314_, v_a_1315_, v_a_1316_, v_a_1317_, v_a_1318_, v_a_1319_, v_a_1320_);
v_res_1322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1322_, 0, _res.v0);
}
lean_dec(v_a_1320_);
lean_dec_ref(v_a_1319_);
lean_dec(v_a_1318_);
lean_dec_ref(v_a_1317_);
lean_dec_ref(v_a_1316_);
lean_dec(v_a_1315_);
lean_dec_ref(v_a_1314_);
return v_res_1322_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_withAddMustInline___redArg___lam__0(lean_object* v_a_1323_, lean_object* v_fvarId_1324_, lean_object* v___x_1325_, lean_object* v_a_x3f_1326_){
_start:
{
lean_object* v___x_1328_; lean_object* v_subst_1329_; lean_object* v_used_1330_; lean_object* v_binderRenaming_1331_; lean_object* v_funDeclInfoMap_1332_; uint8_t v_simplified_1333_; lean_object* v_visited_1334_; lean_object* v_inline_1335_; lean_object* v_inlineLocal_1336_; lean_object* v___x_1338_; uint8_t v_isShared_1339_; uint8_t v_isSharedCheck_1347_; 
v___x_1328_ = lean_st_ref_take(v_a_1323_);
v_subst_1329_ = lean_ctor_get(v___x_1328_, 0);
v_used_1330_ = lean_ctor_get(v___x_1328_, 1);
v_binderRenaming_1331_ = lean_ctor_get(v___x_1328_, 2);
v_funDeclInfoMap_1332_ = lean_ctor_get(v___x_1328_, 3);
v_simplified_1333_ = lean_ctor_get_uint8(v___x_1328_, sizeof(void*)*7);
v_visited_1334_ = lean_ctor_get(v___x_1328_, 4);
v_inline_1335_ = lean_ctor_get(v___x_1328_, 5);
v_inlineLocal_1336_ = lean_ctor_get(v___x_1328_, 6);
v_isSharedCheck_1347_ = !lean_is_exclusive(v___x_1328_);
if (v_isSharedCheck_1347_ == 0)
{
v___x_1338_ = v___x_1328_;
v_isShared_1339_ = v_isSharedCheck_1347_;
goto v_resetjp_1337_;
}
else
{
lean_inc(v_inlineLocal_1336_);
lean_inc(v_inline_1335_);
lean_inc(v_visited_1334_);
lean_inc(v_funDeclInfoMap_1332_);
lean_inc(v_binderRenaming_1331_);
lean_inc(v_used_1330_);
lean_inc(v_subst_1329_);
lean_dec(v___x_1328_);
v___x_1338_ = lean_box(0);
v_isShared_1339_ = v_isSharedCheck_1347_;
goto v_resetjp_1337_;
}
v_resetjp_1337_:
{
lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1343_; 
v___x_1340_ = lean_box(0);
v___x_1341_ = l_Lean_Compiler_LCNF_Simp_FunDeclInfoMap_restore(v_funDeclInfoMap_1332_, v_fvarId_1324_, v___x_1325_);
if (v_isShared_1339_ == 0)
{
lean_ctor_set(v___x_1338_, 3, v___x_1341_);
v___x_1343_ = v___x_1338_;
goto v_reusejp_1342_;
}
else
{
lean_object* v_reuseFailAlloc_1346_; 
v_reuseFailAlloc_1346_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_1346_, 0, v_subst_1329_);
lean_ctor_set(v_reuseFailAlloc_1346_, 1, v_used_1330_);
lean_ctor_set(v_reuseFailAlloc_1346_, 2, v_binderRenaming_1331_);
lean_ctor_set(v_reuseFailAlloc_1346_, 3, v___x_1341_);
lean_ctor_set(v_reuseFailAlloc_1346_, 4, v_visited_1334_);
lean_ctor_set(v_reuseFailAlloc_1346_, 5, v_inline_1335_);
lean_ctor_set(v_reuseFailAlloc_1346_, 6, v_inlineLocal_1336_);
lean_ctor_set_uint8(v_reuseFailAlloc_1346_, sizeof(void*)*7, v_simplified_1333_);
v___x_1343_ = v_reuseFailAlloc_1346_;
goto v_reusejp_1342_;
}
v_reusejp_1342_:
{
lean_object* v___x_1344_; uint8_t v_tag_1345_; 
v___x_1344_ = lean_st_ref_put(v_a_1323_, v___x_1343_);
v_tag_1345_ = 0;
struct lean_results_1 _res = {v___x_1340_, v_tag_1345_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_withAddMustInline___redArg___lam__0___boxed(lean_object* v_a_1348_, lean_object* v_fvarId_1349_, lean_object* v___x_1350_, lean_object* v_a_x3f_1351_, lean_object* v___y_1352_){
_start:
{
lean_object* v_res_1353_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_withAddMustInline___redArg___lam__0(v_a_1348_, v_fvarId_1349_, v___x_1350_, v_a_x3f_1351_);
v_res_1353_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1353_, 0, _res.v0);
}
lean_dec(v_a_x3f_1351_);
lean_dec(v_a_1348_);
return v_res_1353_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0_spec__0___redArg(lean_object* v_a_1354_, lean_object* v_x_1355_){
_start:
{
if (!lean_is_scalar(v_x_1355_))
{
lean_object* v_key_1357_; lean_object* v_value_1358_; lean_object* v_tail_1359_; uint8_t v___x_1360_; 
v_key_1357_ = lean_ctor_get(v_x_1355_, 0);
v_value_1358_ = lean_ctor_get(v_x_1355_, 1);
v_tail_1359_ = lean_ctor_get(v_x_1355_, 2);
v___x_1360_ = l_Lean_instBEqFVarId_beq(v_key_1357_, v_a_1354_);
if (v___x_1360_ == 0)
{
v_x_1355_ = v_tail_1359_;
goto _start;
}
else
{
lean_object* v___x_1362_; 
lean_inc(v_value_1358_);
v___x_1362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1362_, 0, v_value_1358_);
return v___x_1362_;
}
}
else
{
lean_object* v___x_1356_; 
v___x_1356_ = lean_box(0);
return v___x_1356_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0_spec__0___redArg___boxed(lean_object* v_a_1363_, lean_object* v_x_1364_){
_start:
{
lean_object* v_res_1365_; 
v_res_1365_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0_spec__0___redArg(v_a_1363_, v_x_1364_);
lean_dec(v_x_1364_);
lean_dec(v_a_1363_);
return v_res_1365_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0___redArg(lean_object* v_m_1366_, lean_object* v_a_1367_){
_start:
{
lean_object* v_buckets_1368_; lean_object* v___x_1369_; uint64_t v___x_1370_; uint64_t v___x_1371_; uint64_t v___x_1372_; uint64_t v_fold_1373_; uint64_t v___x_1374_; uint64_t v___x_1375_; uint64_t v___x_1376_; size_t v___x_1377_; size_t v___x_1378_; size_t v___x_1379_; size_t v___x_1380_; size_t v___x_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; 
v_buckets_1368_ = lean_ctor_get(v_m_1366_, 1);
v___x_1369_ = lean_array_get_size(v_buckets_1368_);
v___x_1370_ = l_Lean_instHashableFVarId_hash(v_a_1367_);
v___x_1371_ = 32ULL;
v___x_1372_ = lean_uint64_shift_right(v___x_1370_, v___x_1371_);
v_fold_1373_ = lean_uint64_xor(v___x_1370_, v___x_1372_);
v___x_1374_ = 16ULL;
v___x_1375_ = lean_uint64_shift_right(v_fold_1373_, v___x_1374_);
v___x_1376_ = lean_uint64_xor(v_fold_1373_, v___x_1375_);
v___x_1377_ = lean_uint64_to_usize(v___x_1376_);
v___x_1378_ = lean_usize_of_nat(v___x_1369_);
v___x_1379_ = ((size_t)1ULL);
v___x_1380_ = lean_usize_sub(v___x_1378_, v___x_1379_);
v___x_1381_ = lean_usize_land(v___x_1377_, v___x_1380_);
v___x_1382_ = lean_array_uget_borrowed(v_buckets_1368_, v___x_1381_);
v___x_1383_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0_spec__0___redArg(v_a_1367_, v___x_1382_);
return v___x_1383_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0___redArg___boxed(lean_object* v_m_1384_, lean_object* v_a_1385_){
_start:
{
lean_object* v_res_1386_; 
v_res_1386_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0___redArg(v_m_1384_, v_a_1385_);
lean_dec(v_a_1385_);
lean_dec_ref(v_m_1384_);
return v_res_1386_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_withAddMustInline___redArg(lean_object* v_fvarId_1387_, lean_object* v_x_1388_, lean_object* v_a_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_){
_start:
{
lean_object* v___x_1397_; lean_object* v_funDeclInfoMap_1398_; lean_object* v___x_1399_; lean_object* v_a_1401_; lean_object* v___y_1406_; uint8_t v___y_1407_; lean_object* v___x_1408_; 
v___x_1397_ = lean_st_ref_get(v_a_1390_);
v_funDeclInfoMap_1398_ = lean_ctor_get(v___x_1397_, 3);
lean_inc_ref(v_funDeclInfoMap_1398_);
lean_dec(v___x_1397_);
v___x_1399_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0___redArg(v_funDeclInfoMap_1398_, v_fvarId_1387_);
lean_dec_ref(v_funDeclInfoMap_1398_);
lean_inc(v_fvarId_1387_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addMustInline___redArg(v_fvarId_1387_, v_a_1390_);
v___y_1406_ = _res.v0;
v___y_1407_ = _res.v1;
}
lean_dec(v___y_1406_);
lean_inc(v_a_1395_);
lean_inc_ref(v_a_1394_);
lean_inc(v_a_1393_);
lean_inc_ref(v_a_1392_);
lean_inc_ref(v_a_1391_);
lean_inc(v_a_1390_);
lean_inc_ref(v_a_1389_);
v___x_1408_ = lean_apply_8(v_x_1388_, v_a_1389_, v_a_1390_, v_a_1391_, v_a_1392_, v_a_1393_, v_a_1394_, v_a_1395_, lean_box(0));
if (lean_ptr_tag(v___x_1408_) == 0)
{
lean_object* v_a_1409_; lean_object* v___x_1411_; uint8_t v_isShared_1412_; uint8_t v_isSharedCheck_1419_; 
v_a_1409_ = lean_ctor_get(v___x_1408_, 0);
v_isSharedCheck_1419_ = !lean_is_exclusive(v___x_1408_);
if (v_isSharedCheck_1419_ == 0)
{
v___x_1411_ = v___x_1408_;
v_isShared_1412_ = v_isSharedCheck_1419_;
goto v_resetjp_1410_;
}
else
{
lean_inc(v_a_1409_);
lean_dec(v___x_1408_);
v___x_1411_ = lean_box(0);
v_isShared_1412_ = v_isSharedCheck_1419_;
goto v_resetjp_1410_;
}
v_resetjp_1410_:
{
lean_object* v___x_1414_; 
lean_inc(v_a_1409_);
if (v_isShared_1412_ == 0)
{
lean_ctor_set_tag(v___x_1411_, 1);
v___x_1414_ = v___x_1411_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1418_; 
v_reuseFailAlloc_1418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1418_, 0, v_a_1409_);
v___x_1414_ = v_reuseFailAlloc_1418_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
lean_object* v___y_1415_; uint8_t v___y_1416_; uint8_t v_tag_1417_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_withAddMustInline___redArg___lam__0(v_a_1390_, v_fvarId_1387_, v___x_1399_, v___x_1414_);
v___y_1415_ = _res.v0;
v___y_1416_ = _res.v1;
}
lean_dec_ref(v___x_1414_);
lean_dec(v___y_1415_);
v_tag_1417_ = 0;
struct lean_results_1 _res = {v_a_1409_, v_tag_1417_};
return _res;
}
}
}
else
{
lean_object* v_a_1420_; 
v_a_1420_ = lean_ctor_get(v___x_1408_, 0);
lean_inc(v_a_1420_);
lean_dec_ref_known(v___x_1408_, 1);
v_a_1401_ = v_a_1420_;
goto v___jp_1400_;
}
v___jp_1400_:
{
lean_object* v___x_1402_; lean_object* v___y_1403_; uint8_t v___y_1404_; uint8_t v_tag_1405_; 
v___x_1402_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_withAddMustInline___redArg___lam__0(v_a_1390_, v_fvarId_1387_, v___x_1399_, v___x_1402_);
v___y_1403_ = _res.v0;
v___y_1404_ = _res.v1;
}
lean_dec(v___y_1403_);
v_tag_1405_ = 1;
struct lean_results_1 _res = {v_a_1401_, v_tag_1405_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_withAddMustInline___redArg___boxed(lean_object* v_fvarId_1421_, lean_object* v_x_1422_, lean_object* v_a_1423_, lean_object* v_a_1424_, lean_object* v_a_1425_, lean_object* v_a_1426_, lean_object* v_a_1427_, lean_object* v_a_1428_, lean_object* v_a_1429_, lean_object* v_a_1430_){
_start:
{
lean_object* v_res_1431_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_withAddMustInline___redArg(v_fvarId_1421_, v_x_1422_, v_a_1423_, v_a_1424_, v_a_1425_, v_a_1426_, v_a_1427_, v_a_1428_, v_a_1429_);
v_res_1431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1431_, 0, _res.v0);
}
lean_dec(v_a_1429_);
lean_dec_ref(v_a_1428_);
lean_dec(v_a_1427_);
lean_dec_ref(v_a_1426_);
lean_dec_ref(v_a_1425_);
lean_dec(v_a_1424_);
lean_dec_ref(v_a_1423_);
return v_res_1431_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_withAddMustInline(lean_object* v_00_u03b1_1432_, lean_object* v_fvarId_1433_, lean_object* v_x_1434_, lean_object* v_a_1435_, lean_object* v_a_1436_, lean_object* v_a_1437_, lean_object* v_a_1438_, lean_object* v_a_1439_, lean_object* v_a_1440_, lean_object* v_a_1441_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_withAddMustInline___redArg(v_fvarId_1433_, v_x_1434_, v_a_1435_, v_a_1436_, v_a_1437_, v_a_1438_, v_a_1439_, v_a_1440_, v_a_1441_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_withAddMustInline___boxed(lean_object* v_00_u03b1_1445_, lean_object* v_fvarId_1446_, lean_object* v_x_1447_, lean_object* v_a_1448_, lean_object* v_a_1449_, lean_object* v_a_1450_, lean_object* v_a_1451_, lean_object* v_a_1452_, lean_object* v_a_1453_, lean_object* v_a_1454_, lean_object* v_a_1455_){
_start:
{
lean_object* v_res_1456_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_withAddMustInline(v_00_u03b1_1445_, v_fvarId_1446_, v_x_1447_, v_a_1448_, v_a_1449_, v_a_1450_, v_a_1451_, v_a_1452_, v_a_1453_, v_a_1454_);
v_res_1456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1456_, 0, _res.v0);
}
lean_dec(v_a_1454_);
lean_dec_ref(v_a_1453_);
lean_dec(v_a_1452_);
lean_dec_ref(v_a_1451_);
lean_dec_ref(v_a_1450_);
lean_dec(v_a_1449_);
lean_dec_ref(v_a_1448_);
return v_res_1456_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0(lean_object* v_00_u03b2_1457_, lean_object* v_m_1458_, lean_object* v_a_1459_){
_start:
{
lean_object* v___x_1460_; 
v___x_1460_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0___redArg(v_m_1458_, v_a_1459_);
return v___x_1460_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0___boxed(lean_object* v_00_u03b2_1461_, lean_object* v_m_1462_, lean_object* v_a_1463_){
_start:
{
lean_object* v_res_1464_; 
v_res_1464_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0(v_00_u03b2_1461_, v_m_1462_, v_a_1463_);
lean_dec(v_a_1463_);
lean_dec_ref(v_m_1462_);
return v_res_1464_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0_spec__0(lean_object* v_00_u03b2_1465_, lean_object* v_a_1466_, lean_object* v_x_1467_){
_start:
{
lean_object* v___x_1468_; 
v___x_1468_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0_spec__0___redArg(v_a_1466_, v_x_1467_);
return v___x_1468_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1469_, lean_object* v_a_1470_, lean_object* v_x_1471_){
_start:
{
lean_object* v_res_1472_; 
v_res_1472_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0_spec__0(v_00_u03b2_1469_, v_a_1470_, v_x_1471_);
lean_dec(v_x_1471_);
lean_dec(v_a_1470_);
return v_res_1472_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline___redArg(lean_object* v_fvarId_1473_, lean_object* v_a_1474_){
_start:
{
lean_object* v___x_1484_; lean_object* v_funDeclInfoMap_1485_; lean_object* v___x_1486_; 
v___x_1484_ = lean_st_ref_get(v_a_1474_);
v_funDeclInfoMap_1485_ = lean_ctor_get(v___x_1484_, 3);
lean_inc_ref(v_funDeclInfoMap_1485_);
lean_dec(v___x_1484_);
v___x_1486_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Compiler_LCNF_Simp_withAddMustInline_spec__0___redArg(v_funDeclInfoMap_1485_, v_fvarId_1473_);
lean_dec_ref(v_funDeclInfoMap_1485_);
if (lean_obj_tag(v___x_1486_) == 1)
{
lean_object* v_val_1487_; uint8_t v___x_1488_; 
v_val_1487_ = lean_ctor_get(v___x_1486_, 0);
lean_inc(v_val_1487_);
lean_dec_ref_known(v___x_1486_, 1);
v___x_1488_ = lean_unbox(v_val_1487_);
lean_dec(v_val_1487_);
switch(v___x_1488_)
{
case 0:
{
goto v___jp_1480_;
}
case 2:
{
goto v___jp_1480_;
}
default: 
{
goto v___jp_1476_;
}
}
}
else
{
lean_dec(v___x_1486_);
goto v___jp_1476_;
}
v___jp_1476_:
{
uint8_t v___x_1477_; uint8_t v_tag_1478_; lean_object* v___x_1479_; 
v___x_1477_ = 0;
v_tag_1478_ = 0;
v___x_1479_ = lean_box(v___x_1477_);
struct lean_results_1 _res = {v___x_1479_, v_tag_1478_};
return _res;
}
v___jp_1480_:
{
uint8_t v___x_1481_; uint8_t v_tag_1482_; lean_object* v___x_1483_; 
v___x_1481_ = 1;
v_tag_1482_ = 0;
v___x_1483_ = lean_box(v___x_1481_);
struct lean_results_1 _res = {v___x_1483_, v_tag_1482_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline___redArg___boxed(lean_object* v_fvarId_1489_, lean_object* v_a_1490_, lean_object* v_a_1491_){
_start:
{
lean_object* v_res_1492_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline___redArg(v_fvarId_1489_, v_a_1490_);
v_res_1492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1492_, 0, _res.v0);
}
lean_dec(v_a_1490_);
lean_dec(v_fvarId_1489_);
return v_res_1492_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline(lean_object* v_fvarId_1493_, lean_object* v_a_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_, lean_object* v_a_1500_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline___redArg(v_fvarId_1493_, v_a_1495_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline___boxed(lean_object* v_fvarId_1504_, lean_object* v_a_1505_, lean_object* v_a_1506_, lean_object* v_a_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_){
_start:
{
lean_object* v_res_1513_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline(v_fvarId_1504_, v_a_1505_, v_a_1506_, v_a_1507_, v_a_1508_, v_a_1509_, v_a_1510_, v_a_1511_);
v_res_1513_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1513_, 0, _res.v0);
}
lean_dec(v_a_1511_);
lean_dec_ref(v_a_1510_);
lean_dec(v_a_1509_);
lean_dec_ref(v_a_1508_);
lean_dec_ref(v_a_1507_);
lean_dec(v_a_1506_);
lean_dec_ref(v_a_1505_);
lean_dec(v_fvarId_1504_);
return v_res_1513_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isSmall___redArg(lean_object* v_code_1514_, lean_object* v_a_1515_){
_start:
{
lean_object* v___y_1517_; uint8_t v___y_1518_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getConfig___redArg(v_a_1515_);
v___y_1517_ = _res.v0;
v___y_1518_ = _res.v1;
}
if (v___y_1518_ == 0)
{
lean_object* v_smallThreshold_1519_; uint8_t v___x_1520_; uint8_t v___x_1521_; uint8_t v_tag_1522_; lean_object* v___x_1523_; 
v_smallThreshold_1519_ = lean_ctor_get(v___y_1517_, 0);
lean_inc(v_smallThreshold_1519_);
lean_dec(v___y_1517_);
v___x_1520_ = 0;
v___x_1521_ = l_Lean_Compiler_LCNF_Code_sizeLe(v___x_1520_, v_code_1514_, v_smallThreshold_1519_);
lean_dec(v_smallThreshold_1519_);
v_tag_1522_ = 0;
v___x_1523_ = lean_box(v___x_1521_);
struct lean_results_1 _res = {v___x_1523_, v_tag_1522_};
return _res;
}
else
{
uint8_t v_tag_1524_; 
v_tag_1524_ = 1;
struct lean_results_1 _res = {v___y_1517_, v_tag_1524_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isSmall___redArg___boxed(lean_object* v_code_1525_, lean_object* v_a_1526_, lean_object* v_a_1527_){
_start:
{
lean_object* v_res_1528_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isSmall___redArg(v_code_1525_, v_a_1526_);
v_res_1528_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1528_, 0, _res.v0);
}
lean_dec_ref(v_a_1526_);
lean_dec_ref(v_code_1525_);
return v_res_1528_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_isSmall(lean_object* v_code_1529_, lean_object* v_a_1530_, lean_object* v_a_1531_, lean_object* v_a_1532_, lean_object* v_a_1533_, lean_object* v_a_1534_, lean_object* v_a_1535_, lean_object* v_a_1536_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_isSmall___redArg(v_code_1529_, v_a_1533_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_isSmall___boxed(lean_object* v_code_1540_, lean_object* v_a_1541_, lean_object* v_a_1542_, lean_object* v_a_1543_, lean_object* v_a_1544_, lean_object* v_a_1545_, lean_object* v_a_1546_, lean_object* v_a_1547_, lean_object* v_a_1548_){
_start:
{
lean_object* v_res_1549_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isSmall(v_code_1540_, v_a_1541_, v_a_1542_, v_a_1543_, v_a_1544_, v_a_1545_, v_a_1546_, v_a_1547_);
v_res_1549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1549_, 0, _res.v0);
}
lean_dec(v_a_1547_);
lean_dec_ref(v_a_1546_);
lean_dec(v_a_1545_);
lean_dec_ref(v_a_1544_);
lean_dec_ref(v_a_1543_);
lean_dec(v_a_1542_);
lean_dec_ref(v_a_1541_);
lean_dec_ref(v_code_1540_);
return v_res_1549_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_shouldInlineLocal___redArg(lean_object* v_decl_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_){
_start:
{
lean_object* v_fvarId_1554_; lean_object* v_value_1555_; lean_object* v___y_1556_; uint8_t v___y_1557_; uint8_t v___x_1558_; 
v_fvarId_1554_ = lean_ctor_get(v_decl_1550_, 0);
v_value_1555_ = lean_ctor_get(v_decl_1550_, 4);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_isOnceOrMustInline___redArg(v_fvarId_1554_, v_a_1551_);
v___y_1556_ = _res.v0;
v___y_1557_ = _res.v1;
}
v___x_1558_ = lean_unbox(v___y_1556_);
if (v___x_1558_ == 0)
{
lean_dec(v___y_1556_);
return l_Lean_Compiler_LCNF_Simp_isSmall___redArg(v_value_1555_, v_a_1552_);
}
else
{
struct lean_results_1 _res = {v___y_1556_, v___y_1557_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_shouldInlineLocal___redArg___boxed(lean_object* v_decl_1561_, lean_object* v_a_1562_, lean_object* v_a_1563_, lean_object* v_a_1564_){
_start:
{
lean_object* v_res_1565_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_shouldInlineLocal___redArg(v_decl_1561_, v_a_1562_, v_a_1563_);
v_res_1565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1565_, 0, _res.v0);
}
lean_dec_ref(v_a_1563_);
lean_dec(v_a_1562_);
lean_dec_ref(v_decl_1561_);
return v_res_1565_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_shouldInlineLocal(lean_object* v_decl_1566_, lean_object* v_a_1567_, lean_object* v_a_1568_, lean_object* v_a_1569_, lean_object* v_a_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_shouldInlineLocal___redArg(v_decl_1566_, v_a_1568_, v_a_1570_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_shouldInlineLocal___boxed(lean_object* v_decl_1577_, lean_object* v_a_1578_, lean_object* v_a_1579_, lean_object* v_a_1580_, lean_object* v_a_1581_, lean_object* v_a_1582_, lean_object* v_a_1583_, lean_object* v_a_1584_, lean_object* v_a_1585_){
_start:
{
lean_object* v_res_1586_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_shouldInlineLocal(v_decl_1577_, v_a_1578_, v_a_1579_, v_a_1580_, v_a_1581_, v_a_1582_, v_a_1583_, v_a_1584_);
v_res_1586_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1586_, 0, _res.v0);
}
lean_dec(v_a_1584_);
lean_dec_ref(v_a_1583_);
lean_dec(v_a_1582_);
lean_dec_ref(v_a_1581_);
lean_dec_ref(v_a_1580_);
lean_dec(v_a_1579_);
lean_dec_ref(v_a_1578_);
lean_dec_ref(v_decl_1577_);
return v_res_1586_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__2___redArg(lean_object* v_a_1587_, lean_object* v_b_1588_, lean_object* v_x_1589_){
_start:
{
if (!lean_is_scalar(v_x_1589_))
{
lean_object* v_key_1590_; lean_object* v_value_1591_; lean_object* v_tail_1592_; lean_object* v___x_1594_; uint8_t v_isShared_1595_; uint8_t v_isSharedCheck_1604_; 
v_key_1590_ = lean_ctor_get(v_x_1589_, 0);
v_value_1591_ = lean_ctor_get(v_x_1589_, 1);
v_tail_1592_ = lean_ctor_get(v_x_1589_, 2);
v_isSharedCheck_1604_ = !lean_is_exclusive(v_x_1589_);
if (v_isSharedCheck_1604_ == 0)
{
v___x_1594_ = v_x_1589_;
v_isShared_1595_ = v_isSharedCheck_1604_;
goto v_resetjp_1593_;
}
else
{
lean_inc(v_tail_1592_);
lean_inc(v_value_1591_);
lean_inc(v_key_1590_);
lean_dec(v_x_1589_);
v___x_1594_ = lean_box(0);
v_isShared_1595_ = v_isSharedCheck_1604_;
goto v_resetjp_1593_;
}
v_resetjp_1593_:
{
uint8_t v___x_1596_; 
v___x_1596_ = l_Lean_instBEqFVarId_beq(v_key_1590_, v_a_1587_);
if (v___x_1596_ == 0)
{
lean_object* v___x_1597_; lean_object* v___x_1599_; 
v___x_1597_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__2___redArg(v_a_1587_, v_b_1588_, v_tail_1592_);
if (v_isShared_1595_ == 0)
{
lean_ctor_set(v___x_1594_, 2, v___x_1597_);
v___x_1599_ = v___x_1594_;
goto v_reusejp_1598_;
}
else
{
lean_object* v_reuseFailAlloc_1600_; 
v_reuseFailAlloc_1600_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1600_, 0, v_key_1590_);
lean_ctor_set(v_reuseFailAlloc_1600_, 1, v_value_1591_);
lean_ctor_set(v_reuseFailAlloc_1600_, 2, v___x_1597_);
v___x_1599_ = v_reuseFailAlloc_1600_;
goto v_reusejp_1598_;
}
v_reusejp_1598_:
{
return v___x_1599_;
}
}
else
{
lean_object* v___x_1602_; 
lean_dec(v_value_1591_);
lean_dec(v_key_1590_);
if (v_isShared_1595_ == 0)
{
lean_ctor_set(v___x_1594_, 1, v_b_1588_);
lean_ctor_set(v___x_1594_, 0, v_a_1587_);
v___x_1602_ = v___x_1594_;
goto v_reusejp_1601_;
}
else
{
lean_object* v_reuseFailAlloc_1603_; 
v_reuseFailAlloc_1603_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1603_, 0, v_a_1587_);
lean_ctor_set(v_reuseFailAlloc_1603_, 1, v_b_1588_);
lean_ctor_set(v_reuseFailAlloc_1603_, 2, v_tail_1592_);
v___x_1602_ = v_reuseFailAlloc_1603_;
goto v_reusejp_1601_;
}
v_reusejp_1601_:
{
return v___x_1602_;
}
}
}
}
else
{
lean_dec(v_b_1588_);
lean_dec(v_a_1587_);
return v_x_1589_;
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__0___redArg(lean_object* v_a_1605_, lean_object* v_x_1606_){
_start:
{
if (!lean_is_scalar(v_x_1606_))
{
lean_object* v_key_1608_; lean_object* v_tail_1609_; uint8_t v___x_1610_; 
v_key_1608_ = lean_ctor_get(v_x_1606_, 0);
v_tail_1609_ = lean_ctor_get(v_x_1606_, 2);
v___x_1610_ = l_Lean_instBEqFVarId_beq(v_key_1608_, v_a_1605_);
if (v___x_1610_ == 0)
{
v_x_1606_ = v_tail_1609_;
goto _start;
}
else
{
return v___x_1610_;
}
}
else
{
uint8_t v___x_1607_; 
v___x_1607_ = 0;
return v___x_1607_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__0___redArg___boxed(lean_object* v_a_1612_, lean_object* v_x_1613_){
_start:
{
uint8_t v_res_1614_; lean_object* v_r_1615_; 
v_res_1614_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__0___redArg(v_a_1612_, v_x_1613_);
lean_dec(v_x_1613_);
lean_dec(v_a_1612_);
v_r_1615_ = lean_box(v_res_1614_);
return v_r_1615_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_x_1616_, lean_object* v_x_1617_){
_start:
{
if (!lean_is_scalar(v_x_1617_))
{
lean_object* v_key_1618_; lean_object* v_value_1619_; lean_object* v_tail_1620_; lean_object* v___x_1622_; uint8_t v_isShared_1623_; uint8_t v_isSharedCheck_1643_; 
v_key_1618_ = lean_ctor_get(v_x_1617_, 0);
v_value_1619_ = lean_ctor_get(v_x_1617_, 1);
v_tail_1620_ = lean_ctor_get(v_x_1617_, 2);
v_isSharedCheck_1643_ = !lean_is_exclusive(v_x_1617_);
if (v_isSharedCheck_1643_ == 0)
{
v___x_1622_ = v_x_1617_;
v_isShared_1623_ = v_isSharedCheck_1643_;
goto v_resetjp_1621_;
}
else
{
lean_inc(v_tail_1620_);
lean_inc(v_value_1619_);
lean_inc(v_key_1618_);
lean_dec(v_x_1617_);
v___x_1622_ = lean_box(0);
v_isShared_1623_ = v_isSharedCheck_1643_;
goto v_resetjp_1621_;
}
v_resetjp_1621_:
{
lean_object* v___x_1624_; uint64_t v___x_1625_; uint64_t v___x_1626_; uint64_t v___x_1627_; uint64_t v_fold_1628_; uint64_t v___x_1629_; uint64_t v___x_1630_; uint64_t v___x_1631_; size_t v___x_1632_; size_t v___x_1633_; size_t v___x_1634_; size_t v___x_1635_; size_t v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1639_; 
v___x_1624_ = lean_array_get_size(v_x_1616_);
v___x_1625_ = l_Lean_instHashableFVarId_hash(v_key_1618_);
v___x_1626_ = 32ULL;
v___x_1627_ = lean_uint64_shift_right(v___x_1625_, v___x_1626_);
v_fold_1628_ = lean_uint64_xor(v___x_1625_, v___x_1627_);
v___x_1629_ = 16ULL;
v___x_1630_ = lean_uint64_shift_right(v_fold_1628_, v___x_1629_);
v___x_1631_ = lean_uint64_xor(v_fold_1628_, v___x_1630_);
v___x_1632_ = lean_uint64_to_usize(v___x_1631_);
v___x_1633_ = lean_usize_of_nat(v___x_1624_);
v___x_1634_ = ((size_t)1ULL);
v___x_1635_ = lean_usize_sub(v___x_1633_, v___x_1634_);
v___x_1636_ = lean_usize_land(v___x_1632_, v___x_1635_);
v___x_1637_ = lean_array_uget_borrowed(v_x_1616_, v___x_1636_);
lean_inc(v___x_1637_);
if (v_isShared_1623_ == 0)
{
lean_ctor_set(v___x_1622_, 2, v___x_1637_);
v___x_1639_ = v___x_1622_;
goto v_reusejp_1638_;
}
else
{
lean_object* v_reuseFailAlloc_1642_; 
v_reuseFailAlloc_1642_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1642_, 0, v_key_1618_);
lean_ctor_set(v_reuseFailAlloc_1642_, 1, v_value_1619_);
lean_ctor_set(v_reuseFailAlloc_1642_, 2, v___x_1637_);
v___x_1639_ = v_reuseFailAlloc_1642_;
goto v_reusejp_1638_;
}
v_reusejp_1638_:
{
lean_object* v___x_1640_; 
v___x_1640_ = lean_array_uset(v_x_1616_, v___x_1636_, v___x_1639_);
v_x_1616_ = v___x_1640_;
v_x_1617_ = v_tail_1620_;
goto _start;
}
}
}
else
{
return v_x_1616_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1_spec__2___redArg(lean_object* v_i_1644_, lean_object* v_source_1645_, lean_object* v_target_1646_){
_start:
{
lean_object* v___x_1647_; uint8_t v___x_1648_; 
v___x_1647_ = lean_array_get_size(v_source_1645_);
v___x_1648_ = lean_nat_dec_lt(v_i_1644_, v___x_1647_);
if (v___x_1648_ == 0)
{
lean_dec_ref(v_source_1645_);
lean_dec(v_i_1644_);
return v_target_1646_;
}
else
{
lean_object* v_xs_1649_; lean_object* v_es_1650_; lean_object* v___x_1651_; lean_object* v_source_1652_; lean_object* v_target_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; 
v_xs_1649_ = lean_ensure_exclusive_array(v_source_1645_);
v_es_1650_ = lean_array_fget_borrowed(v_xs_1649_, v_i_1644_);
v___x_1651_ = lean_box(0);
v_source_1652_ = lean_array_fset_exclusive_no_dec(v_xs_1649_, v_i_1644_, v___x_1651_);
v_target_1653_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1_spec__2_spec__4___redArg(v_target_1646_, v_es_1650_);
v___x_1654_ = lean_unsigned_to_nat(1u);
v___x_1655_ = lean_nat_add(v_i_1644_, v___x_1654_);
lean_dec(v_i_1644_);
v_i_1644_ = v___x_1655_;
v_source_1645_ = v_source_1652_;
v_target_1646_ = v_target_1653_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1___redArg(lean_object* v_data_1657_){
_start:
{
lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v_nbuckets_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; 
v___x_1658_ = lean_array_get_size(v_data_1657_);
v___x_1659_ = lean_unsigned_to_nat(2u);
v_nbuckets_1660_ = lean_nat_mul(v___x_1658_, v___x_1659_);
v___x_1661_ = lean_unsigned_to_nat(0u);
v___x_1662_ = lean_box(0);
v___x_1663_ = lean_mk_array(v_nbuckets_1660_, v___x_1662_);
v___x_1664_ = lean_array_propagate_mark(v_data_1657_, v___x_1663_);
v___x_1665_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1_spec__2___redArg(v___x_1661_, v_data_1657_, v___x_1664_);
return v___x_1665_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0___redArg(lean_object* v_m_1666_, lean_object* v_a_1667_, lean_object* v_b_1668_){
_start:
{
lean_object* v_size_1669_; lean_object* v_buckets_1670_; lean_object* v___x_1672_; uint8_t v_isShared_1673_; uint8_t v_isSharedCheck_1713_; 
v_size_1669_ = lean_ctor_get(v_m_1666_, 0);
v_buckets_1670_ = lean_ctor_get(v_m_1666_, 1);
v_isSharedCheck_1713_ = !lean_is_exclusive(v_m_1666_);
if (v_isSharedCheck_1713_ == 0)
{
v___x_1672_ = v_m_1666_;
v_isShared_1673_ = v_isSharedCheck_1713_;
goto v_resetjp_1671_;
}
else
{
lean_inc(v_buckets_1670_);
lean_inc(v_size_1669_);
lean_dec(v_m_1666_);
v___x_1672_ = lean_box(0);
v_isShared_1673_ = v_isSharedCheck_1713_;
goto v_resetjp_1671_;
}
v_resetjp_1671_:
{
lean_object* v___x_1674_; uint64_t v___x_1675_; uint64_t v___x_1676_; uint64_t v___x_1677_; uint64_t v_fold_1678_; uint64_t v___x_1679_; uint64_t v___x_1680_; uint64_t v___x_1681_; size_t v___x_1682_; size_t v___x_1683_; size_t v___x_1684_; size_t v___x_1685_; size_t v___x_1686_; lean_object* v_bkt_1687_; uint8_t v___x_1688_; 
v___x_1674_ = lean_array_get_size(v_buckets_1670_);
v___x_1675_ = l_Lean_instHashableFVarId_hash(v_a_1667_);
v___x_1676_ = 32ULL;
v___x_1677_ = lean_uint64_shift_right(v___x_1675_, v___x_1676_);
v_fold_1678_ = lean_uint64_xor(v___x_1675_, v___x_1677_);
v___x_1679_ = 16ULL;
v___x_1680_ = lean_uint64_shift_right(v_fold_1678_, v___x_1679_);
v___x_1681_ = lean_uint64_xor(v_fold_1678_, v___x_1680_);
v___x_1682_ = lean_uint64_to_usize(v___x_1681_);
v___x_1683_ = lean_usize_of_nat(v___x_1674_);
v___x_1684_ = ((size_t)1ULL);
v___x_1685_ = lean_usize_sub(v___x_1683_, v___x_1684_);
v___x_1686_ = lean_usize_land(v___x_1682_, v___x_1685_);
v_bkt_1687_ = lean_array_uget_borrowed(v_buckets_1670_, v___x_1686_);
v___x_1688_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__0___redArg(v_a_1667_, v_bkt_1687_);
if (v___x_1688_ == 0)
{
lean_object* v___x_1689_; lean_object* v_size_x27_1690_; lean_object* v___x_1691_; lean_object* v_buckets_x27_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; uint8_t v___x_1698_; 
v___x_1689_ = lean_unsigned_to_nat(1u);
v_size_x27_1690_ = lean_nat_add(v_size_1669_, v___x_1689_);
lean_dec(v_size_1669_);
lean_inc(v_bkt_1687_);
v___x_1691_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1691_, 0, v_a_1667_);
lean_ctor_set(v___x_1691_, 1, v_b_1668_);
lean_ctor_set(v___x_1691_, 2, v_bkt_1687_);
v_buckets_x27_1692_ = lean_array_uset(v_buckets_1670_, v___x_1686_, v___x_1691_);
v___x_1693_ = lean_unsigned_to_nat(4u);
v___x_1694_ = lean_nat_mul(v_size_x27_1690_, v___x_1693_);
v___x_1695_ = lean_unsigned_to_nat(3u);
v___x_1696_ = lean_nat_div(v___x_1694_, v___x_1695_);
lean_dec(v___x_1694_);
v___x_1697_ = lean_array_get_size(v_buckets_x27_1692_);
v___x_1698_ = lean_nat_dec_le(v___x_1696_, v___x_1697_);
lean_dec(v___x_1696_);
if (v___x_1698_ == 0)
{
lean_object* v_val_1699_; lean_object* v___x_1701_; 
v_val_1699_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1___redArg(v_buckets_x27_1692_);
if (v_isShared_1673_ == 0)
{
lean_ctor_set(v___x_1672_, 1, v_val_1699_);
lean_ctor_set(v___x_1672_, 0, v_size_x27_1690_);
v___x_1701_ = v___x_1672_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v_size_x27_1690_);
lean_ctor_set(v_reuseFailAlloc_1702_, 1, v_val_1699_);
v___x_1701_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
return v___x_1701_;
}
}
else
{
lean_object* v___x_1704_; 
if (v_isShared_1673_ == 0)
{
lean_ctor_set(v___x_1672_, 1, v_buckets_x27_1692_);
lean_ctor_set(v___x_1672_, 0, v_size_x27_1690_);
v___x_1704_ = v___x_1672_;
goto v_reusejp_1703_;
}
else
{
lean_object* v_reuseFailAlloc_1705_; 
v_reuseFailAlloc_1705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1705_, 0, v_size_x27_1690_);
lean_ctor_set(v_reuseFailAlloc_1705_, 1, v_buckets_x27_1692_);
v___x_1704_ = v_reuseFailAlloc_1705_;
goto v_reusejp_1703_;
}
v_reusejp_1703_:
{
return v___x_1704_;
}
}
}
else
{
lean_object* v___x_1706_; lean_object* v_buckets_x27_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1711_; 
lean_inc(v_bkt_1687_);
v___x_1706_ = lean_box(0);
v_buckets_x27_1707_ = lean_array_uset(v_buckets_1670_, v___x_1686_, v___x_1706_);
v___x_1708_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__2___redArg(v_a_1667_, v_b_1668_, v_bkt_1687_);
v___x_1709_ = lean_array_uset(v_buckets_x27_1707_, v___x_1686_, v___x_1708_);
if (v_isShared_1673_ == 0)
{
lean_ctor_set(v___x_1672_, 1, v___x_1709_);
v___x_1711_ = v___x_1672_;
goto v_reusejp_1710_;
}
else
{
lean_object* v_reuseFailAlloc_1712_; 
v_reuseFailAlloc_1712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1712_, 0, v_size_1669_);
lean_ctor_set(v_reuseFailAlloc_1712_, 1, v___x_1709_);
v___x_1711_ = v_reuseFailAlloc_1712_;
goto v_reusejp_1710_;
}
v_reusejp_1710_:
{
return v___x_1711_;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__1___redArg(lean_object* v_as_1714_, size_t v_sz_1715_, size_t v_i_1716_, lean_object* v_b_1717_){
_start:
{
uint8_t v___x_1719_; 
v___x_1719_ = lean_usize_dec_lt(v_i_1716_, v_sz_1715_);
if (v___x_1719_ == 0)
{
uint8_t v_tag_1720_; 
v_tag_1720_ = 0;
struct lean_results_1 _res = {v_b_1717_, v_tag_1720_};
return _res;
}
else
{
lean_object* v_snd_1721_; lean_object* v_fst_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1757_; 
v_snd_1721_ = lean_ctor_get(v_b_1717_, 1);
v_fst_1722_ = lean_ctor_get(v_b_1717_, 0);
v_isSharedCheck_1757_ = !lean_is_exclusive(v_b_1717_);
if (v_isSharedCheck_1757_ == 0)
{
v___x_1724_ = v_b_1717_;
v_isShared_1725_ = v_isSharedCheck_1757_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_snd_1721_);
lean_inc(v_fst_1722_);
lean_dec(v_b_1717_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1757_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v_array_1726_; lean_object* v_start_1727_; lean_object* v_stop_1728_; uint8_t v___x_1729_; 
v_array_1726_ = lean_ctor_get(v_snd_1721_, 0);
v_start_1727_ = lean_ctor_get(v_snd_1721_, 1);
v_stop_1728_ = lean_ctor_get(v_snd_1721_, 2);
v___x_1729_ = lean_nat_dec_lt(v_start_1727_, v_stop_1728_);
if (v___x_1729_ == 0)
{
lean_object* v___x_1731_; 
if (v_isShared_1725_ == 0)
{
v___x_1731_ = v___x_1724_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1733_; 
v_reuseFailAlloc_1733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1733_, 0, v_fst_1722_);
lean_ctor_set(v_reuseFailAlloc_1733_, 1, v_snd_1721_);
v___x_1731_ = v_reuseFailAlloc_1733_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
uint8_t v_tag_1732_; 
v_tag_1732_ = 0;
struct lean_results_1 _res = {v___x_1731_, v_tag_1732_};
return _res;
}
}
else
{
lean_object* v___x_1735_; uint8_t v_isShared_1736_; uint8_t v_isSharedCheck_1753_; 
lean_inc(v_stop_1728_);
lean_inc(v_start_1727_);
lean_inc_ref(v_array_1726_);
v_isSharedCheck_1753_ = !lean_is_exclusive(v_snd_1721_);
if (v_isSharedCheck_1753_ == 0)
{
lean_object* v_unused_1754_; lean_object* v_unused_1755_; lean_object* v_unused_1756_; 
v_unused_1754_ = lean_ctor_get(v_snd_1721_, 2);
lean_dec(v_unused_1754_);
v_unused_1755_ = lean_ctor_get(v_snd_1721_, 1);
lean_dec(v_unused_1755_);
v_unused_1756_ = lean_ctor_get(v_snd_1721_, 0);
lean_dec(v_unused_1756_);
v___x_1735_ = v_snd_1721_;
v_isShared_1736_ = v_isSharedCheck_1753_;
goto v_resetjp_1734_;
}
else
{
lean_dec(v_snd_1721_);
v___x_1735_ = lean_box(0);
v_isShared_1736_ = v_isSharedCheck_1753_;
goto v_resetjp_1734_;
}
v_resetjp_1734_:
{
lean_object* v_a_1737_; lean_object* v_fvarId_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1743_; 
v_a_1737_ = lean_array_uget_borrowed(v_as_1714_, v_i_1716_);
v_fvarId_1738_ = lean_ctor_get(v_a_1737_, 0);
v___x_1739_ = lean_array_fget(v_array_1726_, v_start_1727_);
v___x_1740_ = lean_unsigned_to_nat(1u);
v___x_1741_ = lean_nat_add(v_start_1727_, v___x_1740_);
lean_dec(v_start_1727_);
if (v_isShared_1736_ == 0)
{
lean_ctor_set(v___x_1735_, 1, v___x_1741_);
v___x_1743_ = v___x_1735_;
goto v_reusejp_1742_;
}
else
{
lean_object* v_reuseFailAlloc_1752_; 
v_reuseFailAlloc_1752_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1752_, 0, v_array_1726_);
lean_ctor_set(v_reuseFailAlloc_1752_, 1, v___x_1741_);
lean_ctor_set(v_reuseFailAlloc_1752_, 2, v_stop_1728_);
v___x_1743_ = v_reuseFailAlloc_1752_;
goto v_reusejp_1742_;
}
v_reusejp_1742_:
{
lean_object* v___x_1744_; lean_object* v___x_1746_; 
lean_inc(v_fvarId_1738_);
v___x_1744_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0___redArg(v_fst_1722_, v_fvarId_1738_, v___x_1739_);
if (v_isShared_1725_ == 0)
{
lean_ctor_set(v___x_1724_, 1, v___x_1743_);
lean_ctor_set(v___x_1724_, 0, v___x_1744_);
v___x_1746_ = v___x_1724_;
goto v_reusejp_1745_;
}
else
{
lean_object* v_reuseFailAlloc_1751_; 
v_reuseFailAlloc_1751_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1751_, 0, v___x_1744_);
lean_ctor_set(v_reuseFailAlloc_1751_, 1, v___x_1743_);
v___x_1746_ = v_reuseFailAlloc_1751_;
goto v_reusejp_1745_;
}
v_reusejp_1745_:
{
size_t v___x_1747_; size_t v___x_1748_; 
v___x_1747_ = ((size_t)1ULL);
v___x_1748_ = lean_usize_add(v_i_1716_, v___x_1747_);
v_i_1716_ = v___x_1748_;
v_b_1717_ = v___x_1746_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__1___redArg___boxed(lean_object* v_as_1758_, lean_object* v_sz_1759_, lean_object* v_i_1760_, lean_object* v_b_1761_, lean_object* v___y_1762_){
_start:
{
size_t v_sz_boxed_1763_; size_t v_i_boxed_1764_; lean_object* v_res_1765_; 
v_sz_boxed_1763_ = lean_unbox_usize(v_sz_1759_);
lean_dec(v_sz_1759_);
v_i_boxed_1764_ = lean_unbox_usize(v_i_1760_);
lean_dec(v_i_1760_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__1___redArg(v_as_1758_, v_sz_boxed_1763_, v_i_boxed_1764_, v_b_1761_);
v_res_1765_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1765_, 0, _res.v0);
}
lean_dec_ref(v_as_1758_);
return v_res_1765_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_betaReduce(lean_object* v_params_1766_, lean_object* v_code_1767_, lean_object* v_args_1768_, uint8_t v_mustInline_1769_, lean_object* v_a_1770_, lean_object* v_a_1771_, lean_object* v_a_1772_, lean_object* v_a_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_){
_start:
{
lean_object* v___x_1778_; lean_object* v_subst_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1782_; size_t v_sz_1783_; size_t v___x_1784_; lean_object* v___y_1785_; uint8_t v___y_1786_; 
v___x_1778_ = lean_unsigned_to_nat(0u);
v_subst_1779_ = lean_obj_once(&l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___closed__1, &l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___closed__1_once, _init_l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg___closed__1);
v___x_1780_ = lean_array_get_size(v_args_1768_);
v___x_1781_ = l_Array_toSubarray___redArg(v_args_1768_, v___x_1778_, v___x_1780_);
v___x_1782_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1782_, 0, v_subst_1779_);
lean_ctor_set(v___x_1782_, 1, v___x_1781_);
v_sz_1783_ = lean_array_size(v_params_1766_);
v___x_1784_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__1___redArg(v_params_1766_, v_sz_1783_, v___x_1784_, v___x_1782_);
v___y_1785_ = _res.v0;
v___y_1786_ = _res.v1;
}
if (v___y_1786_ == 0)
{
lean_object* v_fst_1787_; uint8_t v___x_1788_; uint8_t v___x_1789_; lean_object* v___y_1790_; uint8_t v___y_1791_; 
v_fst_1787_ = lean_ctor_get(v___y_1785_, 0);
lean_inc(v_fst_1787_);
lean_dec(v___y_1785_);
v___x_1788_ = 0;
v___x_1789_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Code_internalize(v___x_1788_, v_code_1767_, v_fst_1787_, v___x_1789_, v_a_1773_, v_a_1774_, v_a_1775_, v_a_1776_);
v___y_1790_ = _res.v0;
v___y_1791_ = _res.v1;
}
if (v___y_1791_ == 0)
{
lean_object* v___y_1792_; uint8_t v___y_1793_; 
lean_inc(v___y_1790_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_updateFunDeclInfo___redArg(v___y_1790_, v_mustInline_1769_, v_a_1771_, v_a_1773_, v_a_1774_, v_a_1775_, v_a_1776_);
v___y_1792_ = _res.v0;
v___y_1793_ = _res.v1;
}
if (v___y_1793_ == 0)
{
uint8_t v_tag_1794_; 
lean_dec(v___y_1792_);
v_tag_1794_ = 0;
struct lean_results_1 _res = {v___y_1790_, v_tag_1794_};
return _res;
}
else
{
uint8_t v_tag_1795_; 
lean_dec(v___y_1790_);
v_tag_1795_ = 1;
struct lean_results_1 _res = {v___y_1792_, v_tag_1795_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1790_, v___y_1791_};
return _res;
}
}
else
{
uint8_t v_tag_1796_; 
lean_dec_ref(v_code_1767_);
v_tag_1796_ = 1;
struct lean_results_1 _res = {v___y_1785_, v_tag_1796_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_betaReduce___boxed(lean_object* v_params_1797_, lean_object* v_code_1798_, lean_object* v_args_1799_, lean_object* v_mustInline_1800_, lean_object* v_a_1801_, lean_object* v_a_1802_, lean_object* v_a_1803_, lean_object* v_a_1804_, lean_object* v_a_1805_, lean_object* v_a_1806_, lean_object* v_a_1807_, lean_object* v_a_1808_){
_start:
{
uint8_t v_mustInline_boxed_1809_; lean_object* v_res_1810_; 
v_mustInline_boxed_1809_ = lean_unbox(v_mustInline_1800_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_betaReduce(v_params_1797_, v_code_1798_, v_args_1799_, v_mustInline_boxed_1809_, v_a_1801_, v_a_1802_, v_a_1803_, v_a_1804_, v_a_1805_, v_a_1806_, v_a_1807_);
v_res_1810_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1810_, 0, _res.v0);
}
lean_dec(v_a_1807_);
lean_dec_ref(v_a_1806_);
lean_dec(v_a_1805_);
lean_dec_ref(v_a_1804_);
lean_dec_ref(v_a_1803_);
lean_dec(v_a_1802_);
lean_dec_ref(v_a_1801_);
lean_dec_ref(v_params_1797_);
return v_res_1810_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0(lean_object* v_00_u03b2_1811_, lean_object* v_m_1812_, lean_object* v_a_1813_, lean_object* v_b_1814_){
_start:
{
lean_object* v___x_1815_; 
v___x_1815_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0___redArg(v_m_1812_, v_a_1813_, v_b_1814_);
return v___x_1815_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__1(lean_object* v_as_1816_, size_t v_sz_1817_, size_t v_i_1818_, lean_object* v_b_1819_, lean_object* v___y_1820_, lean_object* v___y_1821_, lean_object* v___y_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__1___redArg(v_as_1816_, v_sz_1817_, v_i_1818_, v_b_1819_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__1___boxed(lean_object* v_as_1830_, lean_object* v_sz_1831_, lean_object* v_i_1832_, lean_object* v_b_1833_, lean_object* v___y_1834_, lean_object* v___y_1835_, lean_object* v___y_1836_, lean_object* v___y_1837_, lean_object* v___y_1838_, lean_object* v___y_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_){
_start:
{
size_t v_sz_boxed_1842_; size_t v_i_boxed_1843_; lean_object* v_res_1844_; 
v_sz_boxed_1842_ = lean_unbox_usize(v_sz_1831_);
lean_dec(v_sz_1831_);
v_i_boxed_1843_ = lean_unbox_usize(v_i_1832_);
lean_dec(v_i_1832_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__1(v_as_1830_, v_sz_boxed_1842_, v_i_boxed_1843_, v_b_1833_, v___y_1834_, v___y_1835_, v___y_1836_, v___y_1837_, v___y_1838_, v___y_1839_, v___y_1840_);
v_res_1844_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1844_, 0, _res.v0);
}
lean_dec(v___y_1840_);
lean_dec_ref(v___y_1839_);
lean_dec(v___y_1838_);
lean_dec_ref(v___y_1837_);
lean_dec_ref(v___y_1836_);
lean_dec(v___y_1835_);
lean_dec_ref(v___y_1834_);
lean_dec_ref(v_as_1830_);
return v_res_1844_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__0(lean_object* v_00_u03b2_1845_, lean_object* v_a_1846_, lean_object* v_x_1847_){
_start:
{
uint8_t v___x_1848_; 
v___x_1848_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__0___redArg(v_a_1846_, v_x_1847_);
return v___x_1848_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1849_, lean_object* v_a_1850_, lean_object* v_x_1851_){
_start:
{
uint8_t v_res_1852_; lean_object* v_r_1853_; 
v_res_1852_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__0(v_00_u03b2_1849_, v_a_1850_, v_x_1851_);
lean_dec(v_x_1851_);
lean_dec(v_a_1850_);
v_r_1853_ = lean_box(v_res_1852_);
return v_r_1853_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1(lean_object* v_00_u03b2_1854_, lean_object* v_data_1855_){
_start:
{
lean_object* v___x_1856_; 
v___x_1856_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1___redArg(v_data_1855_);
return v___x_1856_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__2(lean_object* v_00_u03b2_1857_, lean_object* v_a_1858_, lean_object* v_b_1859_, lean_object* v_x_1860_){
_start:
{
lean_object* v___x_1861_; 
v___x_1861_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__2___redArg(v_a_1858_, v_b_1859_, v_x_1860_);
return v___x_1861_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_1862_, lean_object* v_i_1863_, lean_object* v_source_1864_, lean_object* v_target_1865_){
_start:
{
lean_object* v___x_1866_; 
v___x_1866_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1_spec__2___redArg(v_i_1863_, v_source_1864_, v_target_1865_);
return v___x_1866_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1867_, lean_object* v_x_1868_, lean_object* v_x_1869_){
_start:
{
lean_object* v___x_1870_; 
v___x_1870_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0_spec__1_spec__2_spec__4___redArg(v_x_1868_, v_x_1869_);
return v___x_1870_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(lean_object* v_decl_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_){
_start:
{
uint8_t v___x_1875_; lean_object* v___y_1876_; uint8_t v___y_1877_; 
v___x_1875_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseLetDecl___redArg(v___x_1875_, v_decl_1871_, v_a_1873_);
v___y_1876_ = _res.v0;
v___y_1877_ = _res.v1;
}
if (v___y_1877_ == 0)
{
lean_dec(v___y_1876_);
return l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v_a_1872_);
}
else
{
struct lean_results_1 _res = {v___y_1876_, v___y_1877_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg___boxed(lean_object* v_decl_1880_, lean_object* v_a_1881_, lean_object* v_a_1882_, lean_object* v_a_1883_){
_start:
{
lean_object* v_res_1884_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(v_decl_1880_, v_a_1881_, v_a_1882_);
v_res_1884_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1884_, 0, _res.v0);
}
lean_dec(v_a_1882_);
lean_dec(v_a_1881_);
lean_dec_ref(v_decl_1880_);
return v_res_1884_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_eraseLetDecl(lean_object* v_decl_1885_, lean_object* v_a_1886_, lean_object* v_a_1887_, lean_object* v_a_1888_, lean_object* v_a_1889_, lean_object* v_a_1890_, lean_object* v_a_1891_, lean_object* v_a_1892_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_eraseLetDecl___redArg(v_decl_1885_, v_a_1887_, v_a_1890_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_eraseLetDecl___boxed(lean_object* v_decl_1896_, lean_object* v_a_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_, lean_object* v_a_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_){
_start:
{
lean_object* v_res_1905_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_eraseLetDecl(v_decl_1896_, v_a_1897_, v_a_1898_, v_a_1899_, v_a_1900_, v_a_1901_, v_a_1902_, v_a_1903_);
v_res_1905_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1905_, 0, _res.v0);
}
lean_dec(v_a_1903_);
lean_dec_ref(v_a_1902_);
lean_dec(v_a_1901_);
lean_dec_ref(v_a_1900_);
lean_dec_ref(v_a_1899_);
lean_dec(v_a_1898_);
lean_dec_ref(v_a_1897_);
lean_dec_ref(v_decl_1896_);
return v_res_1905_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_eraseFunDecl___redArg(lean_object* v_decl_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_){
_start:
{
uint8_t v___x_1910_; uint8_t v___x_1911_; lean_object* v___y_1912_; uint8_t v___y_1913_; 
v___x_1910_ = 0;
v___x_1911_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_eraseFunDecl___redArg(v___x_1910_, v_decl_1906_, v___x_1911_, v_a_1908_);
v___y_1912_ = _res.v0;
v___y_1913_ = _res.v1;
}
if (v___y_1913_ == 0)
{
lean_dec(v___y_1912_);
return l_Lean_Compiler_LCNF_Simp_markSimplified___redArg(v_a_1907_);
}
else
{
struct lean_results_1 _res = {v___y_1912_, v___y_1913_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_eraseFunDecl___redArg___boxed(lean_object* v_decl_1916_, lean_object* v_a_1917_, lean_object* v_a_1918_, lean_object* v_a_1919_){
_start:
{
lean_object* v_res_1920_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_eraseFunDecl___redArg(v_decl_1916_, v_a_1917_, v_a_1918_);
v_res_1920_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1920_, 0, _res.v0);
}
lean_dec(v_a_1918_);
lean_dec(v_a_1917_);
lean_dec_ref(v_decl_1916_);
return v_res_1920_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_eraseFunDecl(lean_object* v_decl_1921_, lean_object* v_a_1922_, lean_object* v_a_1923_, lean_object* v_a_1924_, lean_object* v_a_1925_, lean_object* v_a_1926_, lean_object* v_a_1927_, lean_object* v_a_1928_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_eraseFunDecl___redArg(v_decl_1921_, v_a_1923_, v_a_1926_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_eraseFunDecl___boxed(lean_object* v_decl_1932_, lean_object* v_a_1933_, lean_object* v_a_1934_, lean_object* v_a_1935_, lean_object* v_a_1936_, lean_object* v_a_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_){
_start:
{
lean_object* v_res_1941_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_eraseFunDecl(v_decl_1932_, v_a_1933_, v_a_1934_, v_a_1935_, v_a_1936_, v_a_1937_, v_a_1938_, v_a_1939_);
v_res_1941_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1941_, 0, _res.v0);
}
lean_dec(v_a_1939_);
lean_dec_ref(v_a_1938_);
lean_dec(v_a_1937_);
lean_dec_ref(v_a_1936_);
lean_dec_ref(v_a_1935_);
lean_dec(v_a_1934_);
lean_dec_ref(v_a_1933_);
lean_dec_ref(v_decl_1932_);
return v_res_1941_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(lean_object* v_fvarId_1942_, lean_object* v_fvarId_x27_1943_, lean_object* v_a_1944_, lean_object* v_a_1945_, lean_object* v_a_1946_, lean_object* v_a_1947_, lean_object* v_a_1948_){
_start:
{
lean_object* v___x_1950_; lean_object* v_subst_1951_; lean_object* v_used_1952_; lean_object* v_binderRenaming_1953_; lean_object* v_funDeclInfoMap_1954_; uint8_t v_simplified_1955_; lean_object* v_visited_1956_; lean_object* v_inline_1957_; lean_object* v_inlineLocal_1958_; lean_object* v___x_1960_; uint8_t v_isShared_1961_; uint8_t v_isSharedCheck_2000_; 
v___x_1950_ = lean_st_ref_take(v_a_1944_);
v_subst_1951_ = lean_ctor_get(v___x_1950_, 0);
v_used_1952_ = lean_ctor_get(v___x_1950_, 1);
v_binderRenaming_1953_ = lean_ctor_get(v___x_1950_, 2);
v_funDeclInfoMap_1954_ = lean_ctor_get(v___x_1950_, 3);
v_simplified_1955_ = lean_ctor_get_uint8(v___x_1950_, sizeof(void*)*7);
v_visited_1956_ = lean_ctor_get(v___x_1950_, 4);
v_inline_1957_ = lean_ctor_get(v___x_1950_, 5);
v_inlineLocal_1958_ = lean_ctor_get(v___x_1950_, 6);
v_isSharedCheck_2000_ = !lean_is_exclusive(v___x_1950_);
if (v_isSharedCheck_2000_ == 0)
{
v___x_1960_ = v___x_1950_;
v_isShared_1961_ = v_isSharedCheck_2000_;
goto v_resetjp_1959_;
}
else
{
lean_inc(v_inlineLocal_1958_);
lean_inc(v_inline_1957_);
lean_inc(v_visited_1956_);
lean_inc(v_funDeclInfoMap_1954_);
lean_inc(v_binderRenaming_1953_);
lean_inc(v_used_1952_);
lean_inc(v_subst_1951_);
lean_dec(v___x_1950_);
v___x_1960_ = lean_box(0);
v_isShared_1961_ = v_isSharedCheck_2000_;
goto v_resetjp_1959_;
}
v_resetjp_1959_:
{
lean_object* v___x_1962_; lean_object* v___x_1963_; lean_object* v___x_1965_; 
lean_inc(v_fvarId_x27_1943_);
v___x_1962_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1962_, 0, v_fvarId_x27_1943_);
lean_inc(v_fvarId_1942_);
v___x_1963_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00Lean_Compiler_LCNF_Simp_betaReduce_spec__0___redArg(v_subst_1951_, v_fvarId_1942_, v___x_1962_);
if (v_isShared_1961_ == 0)
{
lean_ctor_set(v___x_1960_, 0, v___x_1963_);
v___x_1965_ = v___x_1960_;
goto v_reusejp_1964_;
}
else
{
lean_object* v_reuseFailAlloc_1999_; 
v_reuseFailAlloc_1999_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_1999_, 0, v___x_1963_);
lean_ctor_set(v_reuseFailAlloc_1999_, 1, v_used_1952_);
lean_ctor_set(v_reuseFailAlloc_1999_, 2, v_binderRenaming_1953_);
lean_ctor_set(v_reuseFailAlloc_1999_, 3, v_funDeclInfoMap_1954_);
lean_ctor_set(v_reuseFailAlloc_1999_, 4, v_visited_1956_);
lean_ctor_set(v_reuseFailAlloc_1999_, 5, v_inline_1957_);
lean_ctor_set(v_reuseFailAlloc_1999_, 6, v_inlineLocal_1958_);
lean_ctor_set_uint8(v_reuseFailAlloc_1999_, sizeof(void*)*7, v_simplified_1955_);
v___x_1965_ = v_reuseFailAlloc_1999_;
goto v_reusejp_1964_;
}
v_reusejp_1964_:
{
lean_object* v___x_1966_; lean_object* v___y_1967_; uint8_t v___y_1968_; 
v___x_1966_ = lean_st_ref_put(v_a_1944_, v___x_1965_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getBinderName(v_fvarId_1942_, v_a_1945_, v_a_1946_, v_a_1947_, v_a_1948_);
v___y_1967_ = _res.v0;
v___y_1968_ = _res.v1;
}
if (v___y_1968_ == 0)
{
uint8_t v___x_1969_; 
v___x_1969_ = l_Lean_Name_isInternal(v___y_1967_);
if (v___x_1969_ == 0)
{
lean_object* v___y_1970_; uint8_t v___y_1971_; 
lean_inc(v_fvarId_x27_1943_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getBinderName(v_fvarId_x27_1943_, v_a_1945_, v_a_1946_, v_a_1947_, v_a_1948_);
v___y_1970_ = _res.v0;
v___y_1971_ = _res.v1;
}
if (v___y_1971_ == 0)
{
uint8_t v___x_1972_; 
v___x_1972_ = l_Lean_Name_isInternal(v___y_1970_);
lean_dec(v___y_1970_);
if (v___x_1972_ == 0)
{
lean_object* v___x_1973_; uint8_t v_tag_1974_; 
lean_dec(v___y_1967_);
lean_dec(v_fvarId_x27_1943_);
v___x_1973_ = lean_box(0);
v_tag_1974_ = 0;
struct lean_results_1 _res = {v___x_1973_, v_tag_1974_};
return _res;
}
else
{
lean_object* v___x_1975_; lean_object* v_subst_1976_; lean_object* v_used_1977_; lean_object* v_binderRenaming_1978_; lean_object* v_funDeclInfoMap_1979_; uint8_t v_simplified_1980_; lean_object* v_visited_1981_; lean_object* v_inline_1982_; lean_object* v_inlineLocal_1983_; lean_object* v___x_1985_; uint8_t v_isShared_1986_; uint8_t v_isSharedCheck_1994_; 
v___x_1975_ = lean_st_ref_take(v_a_1944_);
v_subst_1976_ = lean_ctor_get(v___x_1975_, 0);
v_used_1977_ = lean_ctor_get(v___x_1975_, 1);
v_binderRenaming_1978_ = lean_ctor_get(v___x_1975_, 2);
v_funDeclInfoMap_1979_ = lean_ctor_get(v___x_1975_, 3);
v_simplified_1980_ = lean_ctor_get_uint8(v___x_1975_, sizeof(void*)*7);
v_visited_1981_ = lean_ctor_get(v___x_1975_, 4);
v_inline_1982_ = lean_ctor_get(v___x_1975_, 5);
v_inlineLocal_1983_ = lean_ctor_get(v___x_1975_, 6);
v_isSharedCheck_1994_ = !lean_is_exclusive(v___x_1975_);
if (v_isSharedCheck_1994_ == 0)
{
v___x_1985_ = v___x_1975_;
v_isShared_1986_ = v_isSharedCheck_1994_;
goto v_resetjp_1984_;
}
else
{
lean_inc(v_inlineLocal_1983_);
lean_inc(v_inline_1982_);
lean_inc(v_visited_1981_);
lean_inc(v_funDeclInfoMap_1979_);
lean_inc(v_binderRenaming_1978_);
lean_inc(v_used_1977_);
lean_inc(v_subst_1976_);
lean_dec(v___x_1975_);
v___x_1985_ = lean_box(0);
v_isShared_1986_ = v_isSharedCheck_1994_;
goto v_resetjp_1984_;
}
v_resetjp_1984_:
{
lean_object* v___x_1987_; lean_object* v___x_1988_; lean_object* v___x_1990_; 
v___x_1987_ = lean_box(0);
v___x_1988_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lean_instSingletonFVarIdFVarIdSet_spec__1___redArg(v_fvarId_x27_1943_, v___y_1967_, v_binderRenaming_1978_);
if (v_isShared_1986_ == 0)
{
lean_ctor_set(v___x_1985_, 2, v___x_1988_);
v___x_1990_ = v___x_1985_;
goto v_reusejp_1989_;
}
else
{
lean_object* v_reuseFailAlloc_1993_; 
v_reuseFailAlloc_1993_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v_reuseFailAlloc_1993_, 0, v_subst_1976_);
lean_ctor_set(v_reuseFailAlloc_1993_, 1, v_used_1977_);
lean_ctor_set(v_reuseFailAlloc_1993_, 2, v___x_1988_);
lean_ctor_set(v_reuseFailAlloc_1993_, 3, v_funDeclInfoMap_1979_);
lean_ctor_set(v_reuseFailAlloc_1993_, 4, v_visited_1981_);
lean_ctor_set(v_reuseFailAlloc_1993_, 5, v_inline_1982_);
lean_ctor_set(v_reuseFailAlloc_1993_, 6, v_inlineLocal_1983_);
lean_ctor_set_uint8(v_reuseFailAlloc_1993_, sizeof(void*)*7, v_simplified_1980_);
v___x_1990_ = v_reuseFailAlloc_1993_;
goto v_reusejp_1989_;
}
v_reusejp_1989_:
{
lean_object* v___x_1991_; uint8_t v_tag_1992_; 
v___x_1991_ = lean_st_ref_put(v_a_1944_, v___x_1990_);
v_tag_1992_ = 0;
struct lean_results_1 _res = {v___x_1987_, v_tag_1992_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1995_; 
lean_dec(v___y_1967_);
lean_dec(v_fvarId_x27_1943_);
v_tag_1995_ = 1;
struct lean_results_1 _res = {v___y_1970_, v_tag_1995_};
return _res;
}
}
else
{
lean_object* v___x_1996_; uint8_t v_tag_1997_; 
lean_dec(v___y_1967_);
lean_dec(v_fvarId_x27_1943_);
v___x_1996_ = lean_box(0);
v_tag_1997_ = 0;
struct lean_results_1 _res = {v___x_1996_, v_tag_1997_};
return _res;
}
}
else
{
uint8_t v_tag_1998_; 
lean_dec(v_fvarId_x27_1943_);
v_tag_1998_ = 1;
struct lean_results_1 _res = {v___y_1967_, v_tag_1998_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg___boxed(lean_object* v_fvarId_2001_, lean_object* v_fvarId_x27_2002_, lean_object* v_a_2003_, lean_object* v_a_2004_, lean_object* v_a_2005_, lean_object* v_a_2006_, lean_object* v_a_2007_, lean_object* v_a_2008_){
_start:
{
lean_object* v_res_2009_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_2001_, v_fvarId_x27_2002_, v_a_2003_, v_a_2004_, v_a_2005_, v_a_2006_, v_a_2007_);
v_res_2009_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2009_, 0, _res.v0);
}
lean_dec(v_a_2007_);
lean_dec_ref(v_a_2006_);
lean_dec(v_a_2005_);
lean_dec_ref(v_a_2004_);
lean_dec(v_a_2003_);
return v_res_2009_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_addFVarSubst(lean_object* v_fvarId_2010_, lean_object* v_fvarId_x27_2011_, lean_object* v_a_2012_, lean_object* v_a_2013_, lean_object* v_a_2014_, lean_object* v_a_2015_, lean_object* v_a_2016_, lean_object* v_a_2017_, lean_object* v_a_2018_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_addFVarSubst___redArg(v_fvarId_2010_, v_fvarId_x27_2011_, v_a_2013_, v_a_2015_, v_a_2016_, v_a_2017_, v_a_2018_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_addFVarSubst___boxed(lean_object* v_fvarId_2022_, lean_object* v_fvarId_x27_2023_, lean_object* v_a_2024_, lean_object* v_a_2025_, lean_object* v_a_2026_, lean_object* v_a_2027_, lean_object* v_a_2028_, lean_object* v_a_2029_, lean_object* v_a_2030_, lean_object* v_a_2031_){
_start:
{
lean_object* v_res_2032_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_addFVarSubst(v_fvarId_2022_, v_fvarId_x27_2023_, v_a_2024_, v_a_2025_, v_a_2026_, v_a_2027_, v_a_2028_, v_a_2029_, v_a_2030_);
v_res_2032_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2032_, 0, _res.v0);
}
lean_dec(v_a_2030_);
lean_dec_ref(v_a_2029_);
lean_dec(v_a_2028_);
lean_dec_ref(v_a_2027_);
lean_dec_ref(v_a_2026_);
lean_dec(v_a_2025_);
lean_dec_ref(v_a_2024_);
return v_res_2032_;
}
}
lean_object* runtime_initialize_Lean_Compiler_ImplementedByAttr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Renaming(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_ElimDead(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_AlphaEqv(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_PrettyPrinter(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_JpCases(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_FunDeclInfo(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_Config(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_SimpM(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_ImplementedByAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Renaming(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ElimDead(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_AlphaEqv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_PrettyPrinter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_JpCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_FunDeclInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Compiler_LCNF_Simp_instMonadSimpM = _init_l_Lean_Compiler_LCNF_Simp_instMonadSimpM();
lean_mark_persistent(l_Lean_Compiler_LCNF_Simp_instMonadSimpM);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Simp_SimpM(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_ImplementedByAttr(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Renaming(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_ElimDead(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_AlphaEqv(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_PrettyPrinter(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Simp_JpCases(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Simp_FunDeclInfo(uint8_t builtin);
lean_object* initialize_Lean_Compiler_LCNF_Simp_Config(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Simp_SimpM(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_ImplementedByAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Renaming(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_ElimDead(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_AlphaEqv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_PrettyPrinter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Simp_JpCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Simp_FunDeclInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_LCNF_Simp_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Simp_SimpM(builtin);
}
#ifdef __cplusplus
}
#endif
