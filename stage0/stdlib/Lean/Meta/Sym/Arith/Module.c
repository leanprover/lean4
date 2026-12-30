// Lean compiler output
// Module: Lean.Meta.Sym.Arith.Module
// Imports: public import Lean.Meta.Sym.Arith.Types public import Lean.Meta.Sym.Simp.Result public import Lean.Meta.Sym.Simp.App import Lean.Meta.Sym.Arith.Functions public import Lean.Meta.Sym.Arith.Norm import Lean.Meta.Sym.Arith.ToExpr public import Lean.Meta.Sym.Canon import Lean.Meta.Sym.SynthInstance public import Lean.Meta.Sym.LitValues public import Lean.Meta.NatInstTesters public import Lean.Meta.IntInstTesters public import Lean.Meta.Tactic.Grind.Arith.Linear.VarRename public import Lean.Meta.AppBuilder import Lean.Data.RArray public import Init.Grind.Module.NatModuleNorm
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
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_Simp_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_StateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_pure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateT_bind(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_Result_getResultExpr(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_usize_sub(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* l_Lean_mkNatLit(lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Level_ofNat(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* l_Int_toNat(lean_object*);
lean_object* l_Lean_instToExprInt_mkNat(lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Expr_renameVars(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkRawNatLit(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Arith_mkIntLitK(lean_object*);
extern lean_object* l_Lean_eagerReflBoolTrue;
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Level_succ___override(lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
struct lean_results_1 l_Lean_RArray_toExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_RArray_ofFn___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_shareCommon___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Expr_collectVars(lean_object*, lean_object*);
uint8_t lean_expr_lt(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__6(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__2___boxed(lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Id_instMonad___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_mkVarRename(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
extern lean_object* l_Lean_Meta_Sym_Arith_instInhabitedModule_default;
struct lean_results_1 l_Lean_Meta_Sym_Arith_getArithState___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getDecLevel_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_synthInstance_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Int_mkType;
extern lean_object* l_Lean_Nat_mkType;
extern lean_object* l_Lean_Meta_Sym_Arith_arithExt;
struct lean_results_1 l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Arith_homoType_x3f(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed(lean_object*);
lean_object* l_Lean_PersistentHashMap_insert___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_find_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_mkCongrArg___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Simp_mkCongr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_getNatValue_x3f(lean_object*);
lean_object* l_Lean_Meta_Sym_getIntValue_x3f___boxed(lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_mul(lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Poly_combine(lean_object*, lean_object*);
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_instInhabitedReaderT___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_mkEqRefl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_reportIssueIfVerbose___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Simp_mkCongrArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_instDecidableEqNat___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_rawNatLit_x3f(lean_object*);
uint8_t l_instBEqOption_beq___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstOfNatInt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Structural_isInstOfNatNat___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_bind___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_KVMap_instValueNat;
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Meta_Sym_Arith_sym_arith_maxTerms;
lean_object* l_Lean_Option_get___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
lean_object* l_Lean_Meta_Sym_Simp_mkEqTrans___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Grind_Linarith_instBEqPoly_beq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_Arith_getArithState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___closed__1_value),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___closed__2_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___lam__0(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "instHSMul"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(131, 168, 246, 170, 1, 89, 173, 16)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "HSMul"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(226, 107, 25, 48, 80, 144, 236, 217)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "hSMul"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(226, 107, 25, 48, 80, 144, 236, 217)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(23, 127, 6, 115, 121, 139, 223, 188)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "failed to find instance"};
static const lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__0_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "IntModule"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__1 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__1_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "toAddCommGroup"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__2 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__2_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HSub"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__3 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__4 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__4_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hSub"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__5 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__5_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__3_value),LEAN_SCALAR_PTR_LITERAL(121, 130, 45, 212, 110, 237, 236, 233)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__5_value),LEAN_SCALAR_PTR_LITERAL(231, 253, 204, 163, 168, 77, 27, 58)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHSub"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__7 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__7_value),LEAN_SCALAR_PTR_LITERAL(32, 225, 92, 14, 170, 61, 170, 140)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__8 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__8_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "AddCommGroup"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__9 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__9_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toSub"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__10 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__10_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__11 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__11_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__11_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__12 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__12_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__13 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__13_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__11_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toNeg"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__15 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__15_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "zsmul"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__16 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__16_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zero"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__17 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__17_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "toOfNat0"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__18 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__18_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__19 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__19_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__19_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__20 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__20_value;
static lean_once_cell_t l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__21;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__19_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "NatModule"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__25 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__25_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "toAddCommMonoid"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__26 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__26_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__27_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__27_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__27_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__27_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__27_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__25_value),LEAN_SCALAR_PTR_LITERAL(134, 252, 171, 186, 15, 174, 251, 179)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__27_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__26_value),LEAN_SCALAR_PTR_LITERAL(121, 103, 52, 4, 112, 64, 137, 253)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__27 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__27_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__28 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__28_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__28_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__29 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__29_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__30 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__30_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__28_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__30_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "instHAdd"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__32 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__32_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__32_value),LEAN_SCALAR_PTR_LITERAL(229, 81, 239, 34, 203, 244, 36, 133)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__33 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__33_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__34_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "AddCommMonoid"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__34 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__34_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "toAdd"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__35 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__35_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__36_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__36_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__36_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__36_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__36_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__34_value),LEAN_SCALAR_PTR_LITERAL(28, 233, 202, 97, 203, 184, 134, 106)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__36_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__35_value),LEAN_SCALAR_PTR_LITERAL(85, 115, 161, 225, 76, 32, 159, 151)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__36 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__36_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "nsmul"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__37 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__37_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__38_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__38_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__38_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__38_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__38_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__25_value),LEAN_SCALAR_PTR_LITERAL(134, 252, 171, 186, 15, 174, 251, 179)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__38_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__37_value),LEAN_SCALAR_PTR_LITERAL(57, 79, 232, 228, 72, 109, 64, 203)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__38 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__38_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "toZero"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__39 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__39_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__40_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__40_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__40_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__40_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__40_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__34_value),LEAN_SCALAR_PTR_LITERAL(28, 233, 202, 97, 203, 184, 134, 106)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__40_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__40_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__39_value),LEAN_SCALAR_PTR_LITERAL(124, 125, 226, 15, 218, 207, 24, 84)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__40 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__40_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Zero"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__41 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__41_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__41_value),LEAN_SCALAR_PTR_LITERAL(192, 171, 244, 106, 217, 72, 118, 253)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__42 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__42_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__41_value),LEAN_SCALAR_PTR_LITERAL(192, 171, 244, 106, 217, 72, 118, 253)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__17_value),LEAN_SCALAR_PTR_LITERAL(172, 37, 33, 120, 251, 36, 203, 36)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43_value;
static const lean_string_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "toNatModule"};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__44 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__44_value;
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__45_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__45_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__45_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__45_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__45_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__45_value_aux_2),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__44_value),LEAN_SCALAR_PTR_LITERAL(213, 222, 29, 190, 100, 148, 154, 48)}};
static const lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__45 = (const lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__45_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 41, .m_capacity = 41, .m_length = 40, .m_data = "additive normalization does not apply to"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__1;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__3;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__25_value),LEAN_SCALAR_PTR_LITERAL(134, 252, 171, 186, 15, 174, 251, 179)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyModule_x3f___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_classifyModule_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyModule_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 8, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__1_value;
LEAN_EXPORT const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instBEqExprPtr___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_instHashableExprPtr___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Int"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "instNegInt"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__4_value),LEAN_SCALAR_PTR_LITERAL(61, 25, 98, 154, 117, 127, 69, 97)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__7_value),LEAN_SCALAR_PTR_LITERAL(217, 109, 233, 1, 211, 122, 77, 88)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__8 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__8_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly_go(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Linarith"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Expr"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__2_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__2_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 207, 141, 119, 115, 174, 198, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__2_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__2_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(105, 86, 71, 240, 204, 96, 94, 7)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__2_value_aux_3),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__17_value),LEAN_SCALAR_PTR_LITERAL(121, 236, 176, 123, 232, 242, 126, 4)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "var"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 207, 141, 119, 115, 174, 198, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(105, 86, 71, 240, 204, 96, 94, 7)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__5_value_aux_3),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__4_value),LEAN_SCALAR_PTR_LITERAL(180, 14, 161, 210, 87, 20, 146, 171)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "add"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__8_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 207, 141, 119, 115, 174, 198, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__8_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__8_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(105, 86, 71, 240, 204, 96, 94, 7)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__8_value_aux_3),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__7_value),LEAN_SCALAR_PTR_LITERAL(88, 121, 158, 198, 135, 175, 78, 144)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__8 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__8_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "sub"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__10 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__11_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__11_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__11_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__11_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 207, 141, 119, 115, 174, 198, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__11_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__11_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(105, 86, 71, 240, 204, 96, 94, 7)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__11_value_aux_3),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__10_value),LEAN_SCALAR_PTR_LITERAL(163, 244, 246, 246, 100, 198, 17, 84)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__11 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__13_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__13_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 207, 141, 119, 115, 174, 198, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__13_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__13_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(105, 86, 71, 240, 204, 96, 94, 7)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__13_value_aux_3),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__13_value),LEAN_SCALAR_PTR_LITERAL(154, 99, 21, 209, 238, 42, 102, 14)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__13 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__13_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "natMul"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__15 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__16_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__16_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__16_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__16_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__16_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 207, 141, 119, 115, 174, 198, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__16_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__16_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(105, 86, 71, 240, 204, 96, 94, 7)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__16_value_aux_3),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__15_value),LEAN_SCALAR_PTR_LITERAL(50, 107, 187, 27, 62, 91, 183, 33)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__16 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__16_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "intMul"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__18 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__18_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__19_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__19_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__19_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 207, 141, 119, 115, 174, 198, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__19_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__19_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__1_value),LEAN_SCALAR_PTR_LITERAL(105, 86, 71, 240, 204, 96, 94, 7)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__19_value_aux_3),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__18_value),LEAN_SCALAR_PTR_LITERAL(145, 232, 129, 173, 28, 250, 158, 19)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__19 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__19_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "eq_normN_k"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 207, 141, 119, 115, 174, 198, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__2_value),LEAN_SCALAR_PTR_LITERAL(153, 93, 205, 10, 226, 253, 83, 39)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "eq_of_norm_eq"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 207, 141, 119, 115, 174, 198, 240)}};
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__4_value),LEAN_SCALAR_PTR_LITERAL(148, 144, 37, 42, 245, 170, 197, 29)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__5_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__0, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__1___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__2___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__3, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__5_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__4___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__6_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__5___boxed, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__7_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Id_instMonad___lam__6, .m_arity = 4, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__8 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__2_value),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__3_value)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__9 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__9_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*5 + 0, .m_other = 5, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__9_value),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__4_value),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__5_value),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__6_value),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__7_value)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__10 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__10_value),((lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__8_value)}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__11 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__11_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__0, .m_arity = 3, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__11(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__8(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__9(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__38(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0;
static const lean_ctor_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__26(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__42(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__28(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__20(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__16(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__6(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__6___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__5___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__0_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__6___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__1_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__7, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__2_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_getIntValue_x3f___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__3_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__8, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__4_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__9, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__5 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__5_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Grind_Linarith_Poly_combine, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__6 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__6_value;
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__11, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__7 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "_private.Lean.Meta.Sym.Arith.Module.0.Lean.Meta.Sym.Arith.visit"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Meta.Sym.Arith.Module"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "additive term with unexpected instance"};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__1(lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__1(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "symm"};
static const lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Arith_getArithState___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(lean_object* v_e_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_){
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed(lean_object* v_e_13_, lean_object* v_a_14_, lean_object* v_a_15_, lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_){
_start:
{
lean_object* v_res_21_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(v_e_13_, v_a_14_, v_a_15_, v_a_16_, v_a_17_, v_a_18_, v_a_19_);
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
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___lam__0(lean_object* v_e_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_){
_start:
{
return l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_e_22_, v___y_24_, v___y_25_, v___y_26_, v___y_27_, v___y_28_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___lam__0___boxed(lean_object* v_e_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_){
_start:
{
lean_object* v_res_40_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instMonadCanonSymM___lam__0(v_e_32_, v___y_33_, v___y_34_, v___y_35_, v___y_36_, v___y_37_, v___y_38_);
v_res_40_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_40_, 0, _res.v0);
}
lean_dec(v___y_38_);
lean_dec_ref(v___y_37_);
lean_dec(v___y_36_);
lean_dec_ref(v___y_35_);
lean_dec(v___y_34_);
lean_dec_ref(v___y_33_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___lam__0(lean_object* v_a_47_, lean_object* v___x_48_, lean_object* v_s_49_){
_start:
{
lean_object* v_exp_50_; lean_object* v_rings_51_; lean_object* v_semirings_52_; lean_object* v_ncRings_53_; lean_object* v_ncSemirings_54_; lean_object* v_typeClassify_55_; lean_object* v_orders_56_; lean_object* v_typeOrderClassify_57_; lean_object* v_modules_58_; lean_object* v_typeModuleClassify_59_; lean_object* v___x_61_; uint8_t v_isShared_62_; uint8_t v_isSharedCheck_86_; 
v_exp_50_ = lean_ctor_get(v_s_49_, 0);
v_rings_51_ = lean_ctor_get(v_s_49_, 1);
v_semirings_52_ = lean_ctor_get(v_s_49_, 2);
v_ncRings_53_ = lean_ctor_get(v_s_49_, 3);
v_ncSemirings_54_ = lean_ctor_get(v_s_49_, 4);
v_typeClassify_55_ = lean_ctor_get(v_s_49_, 5);
v_orders_56_ = lean_ctor_get(v_s_49_, 6);
v_typeOrderClassify_57_ = lean_ctor_get(v_s_49_, 7);
v_modules_58_ = lean_ctor_get(v_s_49_, 8);
v_typeModuleClassify_59_ = lean_ctor_get(v_s_49_, 9);
v_isSharedCheck_86_ = !lean_is_exclusive(v_s_49_);
if (v_isSharedCheck_86_ == 0)
{
v___x_61_ = v_s_49_;
v_isShared_62_ = v_isSharedCheck_86_;
goto v_resetjp_60_;
}
else
{
lean_inc(v_typeModuleClassify_59_);
lean_inc(v_modules_58_);
lean_inc(v_typeOrderClassify_57_);
lean_inc(v_orders_56_);
lean_inc(v_typeClassify_55_);
lean_inc(v_ncSemirings_54_);
lean_inc(v_ncRings_53_);
lean_inc(v_semirings_52_);
lean_inc(v_rings_51_);
lean_inc(v_exp_50_);
lean_dec(v_s_49_);
v___x_61_ = lean_box(0);
v_isShared_62_ = v_isSharedCheck_86_;
goto v_resetjp_60_;
}
v_resetjp_60_:
{
lean_object* v_type_63_; lean_object* v_u_64_; uint8_t v_integers_65_; lean_object* v_inst_66_; lean_object* v_addFn_67_; lean_object* v_natSMulFn_68_; lean_object* v_zeroNum_69_; lean_object* v_zeroFn_70_; lean_object* v_subFn_x3f_71_; lean_object* v_negFn_x3f_72_; lean_object* v_intSMulFn_x3f_73_; lean_object* v___x_75_; uint8_t v_isShared_76_; uint8_t v_isSharedCheck_84_; 
v_type_63_ = lean_ctor_get(v_a_47_, 1);
v_u_64_ = lean_ctor_get(v_a_47_, 2);
v_integers_65_ = lean_ctor_get_uint8(v_a_47_, sizeof(void*)*11);
v_inst_66_ = lean_ctor_get(v_a_47_, 3);
v_addFn_67_ = lean_ctor_get(v_a_47_, 4);
v_natSMulFn_68_ = lean_ctor_get(v_a_47_, 5);
v_zeroNum_69_ = lean_ctor_get(v_a_47_, 6);
v_zeroFn_70_ = lean_ctor_get(v_a_47_, 7);
v_subFn_x3f_71_ = lean_ctor_get(v_a_47_, 8);
v_negFn_x3f_72_ = lean_ctor_get(v_a_47_, 9);
v_intSMulFn_x3f_73_ = lean_ctor_get(v_a_47_, 10);
v_isSharedCheck_84_ = !lean_is_exclusive(v_a_47_);
if (v_isSharedCheck_84_ == 0)
{
lean_object* v_unused_85_; 
v_unused_85_ = lean_ctor_get(v_a_47_, 0);
lean_dec(v_unused_85_);
v___x_75_ = v_a_47_;
v_isShared_76_ = v_isSharedCheck_84_;
goto v_resetjp_74_;
}
else
{
lean_inc(v_intSMulFn_x3f_73_);
lean_inc(v_negFn_x3f_72_);
lean_inc(v_subFn_x3f_71_);
lean_inc(v_zeroFn_70_);
lean_inc(v_zeroNum_69_);
lean_inc(v_natSMulFn_68_);
lean_inc(v_addFn_67_);
lean_inc(v_inst_66_);
lean_inc(v_u_64_);
lean_inc(v_type_63_);
lean_dec(v_a_47_);
v___x_75_ = lean_box(0);
v_isShared_76_ = v_isSharedCheck_84_;
goto v_resetjp_74_;
}
v_resetjp_74_:
{
lean_object* v___x_78_; 
if (v_isShared_76_ == 0)
{
lean_ctor_set(v___x_75_, 0, v___x_48_);
v___x_78_ = v___x_75_;
goto v_reusejp_77_;
}
else
{
lean_object* v_reuseFailAlloc_83_; 
v_reuseFailAlloc_83_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v_reuseFailAlloc_83_, 0, v___x_48_);
lean_ctor_set(v_reuseFailAlloc_83_, 1, v_type_63_);
lean_ctor_set(v_reuseFailAlloc_83_, 2, v_u_64_);
lean_ctor_set(v_reuseFailAlloc_83_, 3, v_inst_66_);
lean_ctor_set(v_reuseFailAlloc_83_, 4, v_addFn_67_);
lean_ctor_set(v_reuseFailAlloc_83_, 5, v_natSMulFn_68_);
lean_ctor_set(v_reuseFailAlloc_83_, 6, v_zeroNum_69_);
lean_ctor_set(v_reuseFailAlloc_83_, 7, v_zeroFn_70_);
lean_ctor_set(v_reuseFailAlloc_83_, 8, v_subFn_x3f_71_);
lean_ctor_set(v_reuseFailAlloc_83_, 9, v_negFn_x3f_72_);
lean_ctor_set(v_reuseFailAlloc_83_, 10, v_intSMulFn_x3f_73_);
lean_ctor_set_uint8(v_reuseFailAlloc_83_, sizeof(void*)*11, v_integers_65_);
v___x_78_ = v_reuseFailAlloc_83_;
goto v_reusejp_77_;
}
v_reusejp_77_:
{
lean_object* v___x_79_; lean_object* v___x_81_; 
v___x_79_ = lean_array_push(v_modules_58_, v___x_78_);
if (v_isShared_62_ == 0)
{
lean_ctor_set(v___x_61_, 8, v___x_79_);
v___x_81_ = v___x_61_;
goto v_reusejp_80_;
}
else
{
lean_object* v_reuseFailAlloc_82_; 
v_reuseFailAlloc_82_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_82_, 0, v_exp_50_);
lean_ctor_set(v_reuseFailAlloc_82_, 1, v_rings_51_);
lean_ctor_set(v_reuseFailAlloc_82_, 2, v_semirings_52_);
lean_ctor_set(v_reuseFailAlloc_82_, 3, v_ncRings_53_);
lean_ctor_set(v_reuseFailAlloc_82_, 4, v_ncSemirings_54_);
lean_ctor_set(v_reuseFailAlloc_82_, 5, v_typeClassify_55_);
lean_ctor_set(v_reuseFailAlloc_82_, 6, v_orders_56_);
lean_ctor_set(v_reuseFailAlloc_82_, 7, v_typeOrderClassify_57_);
lean_ctor_set(v_reuseFailAlloc_82_, 8, v___x_79_);
lean_ctor_set(v_reuseFailAlloc_82_, 9, v_typeModuleClassify_59_);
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
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2(void){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_90_ = lean_unsigned_to_nat(0u);
v___x_91_ = l_Lean_Level_ofNat(v___x_90_);
return v___x_91_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1(lean_object* v_u_99_, lean_object* v_type_100_, lean_object* v_scalar_101_, lean_object* v_expectedSMulInst_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_){
_start:
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v_inst_x27_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v_inst_121_; lean_object* v___y_122_; lean_object* v___y_123_; lean_object* v___y_124_; lean_object* v___y_125_; lean_object* v___y_126_; lean_object* v___y_127_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___y_135_; uint8_t v___y_136_; 
v___x_110_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__1));
v___x_111_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2);
v___x_112_ = lean_box(0);
lean_inc(v_u_99_);
v___x_113_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_113_, 0, v_u_99_);
lean_ctor_set(v___x_113_, 1, v___x_112_);
lean_inc_ref(v___x_113_);
v___x_114_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_114_, 0, v___x_111_);
lean_ctor_set(v___x_114_, 1, v___x_113_);
v___x_115_ = l_Lean_mkConst(v___x_110_, v___x_114_);
lean_inc_ref_n(v_type_100_, 3);
lean_inc_ref_n(v_scalar_101_, 2);
v_inst_x27_116_ = l_Lean_mkApp3(v___x_115_, v_scalar_101_, v_type_100_, v_expectedSMulInst_102_);
v___x_117_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__4));
v___x_118_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_118_, 0, v_u_99_);
lean_ctor_set(v___x_118_, 1, v___x_113_);
v___x_119_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_119_, 0, v___x_111_);
lean_ctor_set(v___x_119_, 1, v___x_118_);
lean_inc_ref(v___x_119_);
v___x_133_ = l_Lean_mkConst(v___x_117_, v___x_119_);
v___x_134_ = l_Lean_mkApp3(v___x_133_, v_scalar_101_, v_type_100_, v_type_100_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_134_, v___y_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_);
v___y_135_ = _res.v0;
v___y_136_ = _res.v1;
}
if (v___y_136_ == 0)
{
if (!lean_is_scalar(v___y_135_))
{
lean_object* v_val_137_; lean_object* v___x_138_; lean_object* v___y_139_; uint8_t v___y_140_; 
v_val_137_ = lean_ctor_get(v___y_135_, 0);
lean_inc_n(v_val_137_, 2);
lean_dec_ref_known(v___y_135_, 1);
v___x_138_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_138_, v_val_137_, v_inst_x27_116_, v___y_105_, v___y_106_, v___y_107_, v___y_108_);
v___y_139_ = _res.v0;
v___y_140_ = _res.v1;
}
if (v___y_140_ == 0)
{
lean_dec(v___y_139_);
v_inst_121_ = v_val_137_;
v___y_122_ = v___y_103_;
v___y_123_ = v___y_104_;
v___y_124_ = v___y_105_;
v___y_125_ = v___y_106_;
v___y_126_ = v___y_107_;
v___y_127_ = v___y_108_;
goto v___jp_120_;
}
else
{
uint8_t v_tag_141_; 
lean_dec(v_val_137_);
lean_dec_ref_known(v___x_119_, 2);
lean_dec_ref(v_scalar_101_);
lean_dec_ref(v_type_100_);
v_tag_141_ = 1;
struct lean_results_1 _res = {v___y_139_, v_tag_141_};
return _res;
}
}
else
{
v_inst_121_ = v_inst_x27_116_;
v___y_122_ = v___y_103_;
v___y_123_ = v___y_104_;
v___y_124_ = v___y_105_;
v___y_125_ = v___y_106_;
v___y_126_ = v___y_107_;
v___y_127_ = v___y_108_;
goto v___jp_120_;
}
}
else
{
uint8_t v_tag_142_; 
lean_dec_ref_known(v___x_119_, 2);
lean_dec_ref(v_inst_x27_116_);
lean_dec_ref(v_scalar_101_);
lean_dec_ref(v_type_100_);
v_tag_142_ = 1;
struct lean_results_1 _res = {v___y_135_, v_tag_142_};
return _res;
}
v___jp_120_:
{
lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_128_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_129_ = l_Lean_mkConst(v___x_128_, v___x_119_);
lean_inc_ref(v_type_100_);
v___x_130_ = l_Lean_mkApp4(v___x_129_, v_scalar_101_, v_type_100_, v_type_100_, v_inst_121_);
return l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(v___x_130_, v___y_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_, v___y_127_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___boxed(lean_object* v_u_143_, lean_object* v_type_144_, lean_object* v_scalar_145_, lean_object* v_expectedSMulInst_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_){
_start:
{
lean_object* v_res_154_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1(v_u_143_, v_type_144_, v_scalar_145_, v_expectedSMulInst_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_);
v_res_154_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_154_, 0, _res.v0);
}
lean_dec(v___y_152_);
lean_dec_ref(v___y_151_);
lean_dec(v___y_150_);
lean_dec_ref(v___y_149_);
lean_dec(v___y_148_);
lean_dec_ref(v___y_147_);
return v_res_154_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3_spec__5(lean_object* v_msgData_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_, lean_object* v___y_159_){
_start:
{
lean_object* v___x_161_; lean_object* v_env_162_; uint8_t v___x_163_; lean_object* v_env_164_; lean_object* v___x_165_; lean_object* v_toCold_166_; lean_object* v_mctx_167_; lean_object* v_lctx_168_; lean_object* v_options_169_; lean_object* v___x_170_; lean_object* v___x_171_; uint8_t v_tag_172_; 
v___x_161_ = lean_st_ref_get(v___y_159_);
v_env_162_ = lean_ctor_get(v___x_161_, 0);
lean_inc_ref(v_env_162_);
lean_dec(v___x_161_);
v___x_163_ = 0;
v_env_164_ = l_Lean_Environment_setRecordingDeps(v_env_162_, v___x_163_);
v___x_165_ = lean_st_ref_get(v___y_157_);
v_toCold_166_ = lean_ctor_get(v___y_158_, 0);
v_mctx_167_ = lean_ctor_get(v___x_165_, 0);
lean_inc_ref(v_mctx_167_);
lean_dec(v___x_165_);
v_lctx_168_ = lean_ctor_get(v___y_156_, 2);
v_options_169_ = lean_ctor_get(v_toCold_166_, 2);
lean_inc_ref(v_options_169_);
lean_inc_ref(v_lctx_168_);
v___x_170_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_170_, 0, v_env_164_);
lean_ctor_set(v___x_170_, 1, v_mctx_167_);
lean_ctor_set(v___x_170_, 2, v_lctx_168_);
lean_ctor_set(v___x_170_, 3, v_options_169_);
v___x_171_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_171_, 0, v___x_170_);
lean_ctor_set(v___x_171_, 1, v_msgData_155_);
v_tag_172_ = 0;
struct lean_results_1 _res = {v___x_171_, v_tag_172_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3_spec__5___boxed(lean_object* v_msgData_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_){
_start:
{
lean_object* v_res_179_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3_spec__5(v_msgData_173_, v___y_174_, v___y_175_, v___y_176_, v___y_177_);
v_res_179_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_179_, 0, _res.v0);
}
lean_dec(v___y_177_);
lean_dec_ref(v___y_176_);
lean_dec(v___y_175_);
lean_dec_ref(v___y_174_);
return v_res_179_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_msg_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_){
_start:
{
lean_object* v_ref_186_; lean_object* v___y_187_; uint8_t v___y_188_; lean_object* v___x_189_; uint8_t v_tag_190_; 
v_ref_186_ = lean_ctor_get(v___y_183_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3_spec__5(v_msg_180_, v___y_181_, v___y_182_, v___y_183_, v___y_184_);
v___y_187_ = _res.v0;
v___y_188_ = _res.v1;
}
lean_inc(v_ref_186_);
v___x_189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_189_, 0, v_ref_186_);
lean_ctor_set(v___x_189_, 1, v___y_187_);
v_tag_190_ = 1;
struct lean_results_1 _res = {v___x_189_, v_tag_190_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_msg_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_){
_start:
{
lean_object* v_res_197_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___redArg(v_msg_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_);
v_res_197_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_197_, 0, _res.v0);
}
lean_dec(v___y_195_);
lean_dec_ref(v___y_194_);
lean_dec(v___y_193_);
lean_dec_ref(v___y_192_);
return v_res_197_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__1(void){
_start:
{
lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_199_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__0));
v___x_200_ = l_Lean_stringToMessageData(v___x_199_);
return v___x_200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1(lean_object* v_type_201_, lean_object* v___y_202_, lean_object* v___y_203_, lean_object* v___y_204_, lean_object* v___y_205_, lean_object* v___y_206_, lean_object* v___y_207_){
_start:
{
lean_object* v___y_209_; uint8_t v___y_210_; 
lean_inc_ref(v_type_201_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v_type_201_, v___y_203_, v___y_204_, v___y_205_, v___y_206_, v___y_207_);
v___y_209_ = _res.v0;
v___y_210_ = _res.v1;
}
if (v___y_210_ == 0)
{
if (lean_obj_tag(v___y_209_) == 1)
{
lean_object* v_val_211_; uint8_t v_tag_212_; 
lean_dec_ref(v_type_201_);
v_val_211_ = lean_ctor_get(v___y_209_, 0);
lean_inc(v_val_211_);
lean_dec_ref_known(v___y_209_, 1);
v_tag_212_ = 0;
struct lean_results_1 _res = {v_val_211_, v_tag_212_};
return _res;
}
else
{
lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; 
lean_dec(v___y_209_);
v___x_213_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__1, &l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__1_once, _init_l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___closed__1);
v___x_214_ = l_Lean_indentExpr(v_type_201_);
v___x_215_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_215_, 0, v___x_213_);
lean_ctor_set(v___x_215_, 1, v___x_214_);
return l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___redArg(v___x_215_, v___y_204_, v___y_205_, v___y_206_, v___y_207_);
}
}
else
{
uint8_t v_tag_218_; 
lean_dec_ref(v_type_201_);
v_tag_218_ = 1;
struct lean_results_1 _res = {v___y_209_, v_tag_218_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_type_219_, lean_object* v___y_220_, lean_object* v___y_221_, lean_object* v___y_222_, lean_object* v___y_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_){
_start:
{
lean_object* v_res_227_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1(v_type_219_, v___y_220_, v___y_221_, v___y_222_, v___y_223_, v___y_224_, v___y_225_);
v_res_227_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_227_, 0, _res.v0);
}
lean_dec(v___y_225_);
lean_dec_ref(v___y_224_);
lean_dec(v___y_223_);
lean_dec_ref(v___y_222_);
lean_dec(v___y_221_);
lean_dec_ref(v___y_220_);
return v_res_227_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0(lean_object* v_type_228_, lean_object* v_u_229_, lean_object* v_instDeclName_230_, lean_object* v_declName_231_, lean_object* v_expectedInst_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_){
_start:
{
lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___y_246_; uint8_t v___y_247_; 
v___x_240_ = lean_box(0);
lean_inc_n(v_u_229_, 2);
v___x_241_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_241_, 0, v_u_229_);
lean_ctor_set(v___x_241_, 1, v___x_240_);
v___x_242_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_242_, 0, v_u_229_);
lean_ctor_set(v___x_242_, 1, v___x_241_);
v___x_243_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_243_, 0, v_u_229_);
lean_ctor_set(v___x_243_, 1, v___x_242_);
lean_inc_ref(v___x_243_);
v___x_244_ = l_Lean_mkConst(v_instDeclName_230_, v___x_243_);
lean_inc_ref_n(v_type_228_, 3);
v___x_245_ = l_Lean_mkApp3(v___x_244_, v_type_228_, v_type_228_, v_type_228_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1(v___x_245_, v___y_233_, v___y_234_, v___y_235_, v___y_236_, v___y_237_, v___y_238_);
v___y_246_ = _res.v0;
v___y_247_ = _res.v1;
}
if (v___y_247_ == 0)
{
lean_object* v___y_248_; uint8_t v___y_249_; 
lean_inc(v___y_246_);
lean_inc(v_declName_231_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_231_, v___y_246_, v_expectedInst_232_, v___y_235_, v___y_236_, v___y_237_, v___y_238_);
v___y_248_ = _res.v0;
v___y_249_ = _res.v1;
}
if (v___y_249_ == 0)
{
lean_object* v___x_250_; lean_object* v___x_251_; 
lean_dec(v___y_248_);
v___x_250_ = l_Lean_mkConst(v_declName_231_, v___x_243_);
lean_inc_ref_n(v_type_228_, 2);
v___x_251_ = l_Lean_mkApp4(v___x_250_, v_type_228_, v_type_228_, v_type_228_, v___y_246_);
return l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(v___x_251_, v___y_233_, v___y_234_, v___y_235_, v___y_236_, v___y_237_, v___y_238_);
}
else
{
uint8_t v_tag_254_; 
lean_dec(v___y_246_);
lean_dec_ref_known(v___x_243_, 2);
lean_dec(v_declName_231_);
lean_dec_ref(v_type_228_);
v_tag_254_ = 1;
struct lean_results_1 _res = {v___y_248_, v_tag_254_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_243_, 2);
lean_dec_ref(v_expectedInst_232_);
lean_dec(v_declName_231_);
lean_dec_ref(v_type_228_);
struct lean_results_1 _res = {v___y_246_, v___y_247_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0___boxed(lean_object* v_type_255_, lean_object* v_u_256_, lean_object* v_instDeclName_257_, lean_object* v_declName_258_, lean_object* v_expectedInst_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
lean_object* v_res_267_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0(v_type_255_, v_u_256_, v_instDeclName_257_, v_declName_258_, v_expectedInst_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
v_res_267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_267_, 0, _res.v0);
}
lean_dec(v___y_265_);
lean_dec_ref(v___y_264_);
lean_dec(v___y_263_);
lean_dec_ref(v___y_262_);
lean_dec(v___y_261_);
lean_dec_ref(v___y_260_);
return v_res_267_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__2(lean_object* v_type_268_, lean_object* v_u_269_, lean_object* v_instDeclName_270_, lean_object* v_declName_271_, lean_object* v_expectedInst_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_){
_start:
{
lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___y_284_; uint8_t v___y_285_; 
v___x_280_ = lean_box(0);
v___x_281_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_281_, 0, v_u_269_);
lean_ctor_set(v___x_281_, 1, v___x_280_);
lean_inc_ref(v___x_281_);
v___x_282_ = l_Lean_mkConst(v_instDeclName_270_, v___x_281_);
lean_inc_ref(v_type_268_);
v___x_283_ = l_Lean_Expr_app___override(v___x_282_, v_type_268_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1(v___x_283_, v___y_273_, v___y_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_);
v___y_284_ = _res.v0;
v___y_285_ = _res.v1;
}
if (v___y_285_ == 0)
{
lean_object* v___y_286_; uint8_t v___y_287_; 
lean_inc(v___y_284_);
lean_inc(v_declName_271_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v_declName_271_, v___y_284_, v_expectedInst_272_, v___y_275_, v___y_276_, v___y_277_, v___y_278_);
v___y_286_ = _res.v0;
v___y_287_ = _res.v1;
}
if (v___y_287_ == 0)
{
lean_object* v___x_288_; lean_object* v___x_289_; 
lean_dec(v___y_286_);
v___x_288_ = l_Lean_mkConst(v_declName_271_, v___x_281_);
v___x_289_ = l_Lean_mkAppB(v___x_288_, v_type_268_, v___y_284_);
return l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(v___x_289_, v___y_273_, v___y_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_);
}
else
{
uint8_t v_tag_292_; 
lean_dec(v___y_284_);
lean_dec_ref_known(v___x_281_, 2);
lean_dec(v_declName_271_);
lean_dec_ref(v_type_268_);
v_tag_292_ = 1;
struct lean_results_1 _res = {v___y_286_, v_tag_292_};
return _res;
}
}
else
{
lean_dec_ref_known(v___x_281_, 2);
lean_dec_ref(v_expectedInst_272_);
lean_dec(v_declName_271_);
lean_dec_ref(v_type_268_);
struct lean_results_1 _res = {v___y_284_, v___y_285_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__2___boxed(lean_object* v_type_293_, lean_object* v_u_294_, lean_object* v_instDeclName_295_, lean_object* v_declName_296_, lean_object* v_expectedInst_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_){
_start:
{
lean_object* v_res_305_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__2(v_type_293_, v_u_294_, v_instDeclName_295_, v_declName_296_, v_expectedInst_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_);
v_res_305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_305_, 0, _res.v0);
}
lean_dec(v___y_303_);
lean_dec_ref(v___y_302_);
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec(v___y_299_);
lean_dec_ref(v___y_298_);
return v_res_305_;
}
}
static lean_object* _init_l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__21(void){
_start:
{
lean_object* v___x_335_; lean_object* v___x_336_; 
v___x_335_ = lean_unsigned_to_nat(0u);
v___x_336_ = l_Lean_mkRawNatLit(v___x_335_);
return v___x_336_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0(lean_object* v_type_390_, lean_object* v_u_391_, lean_object* v_inst_392_, uint8_t v_integers_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_){
_start:
{
lean_object* v___y_402_; lean_object* v___y_403_; lean_object* v___y_404_; lean_object* v___y_405_; lean_object* v___y_406_; lean_object* v___y_407_; lean_object* v___y_408_; lean_object* v___y_409_; lean_object* v___y_410_; lean_object* v_ofNatInst_411_; lean_object* v___y_412_; lean_object* v___y_413_; lean_object* v___y_414_; lean_object* v___y_415_; lean_object* v___y_416_; lean_object* v___y_417_; lean_object* v___y_469_; lean_object* v___y_470_; lean_object* v___y_471_; lean_object* v___y_472_; lean_object* v___y_473_; lean_object* v___y_474_; lean_object* v_zeroInst_475_; lean_object* v___y_476_; lean_object* v___y_477_; lean_object* v___y_478_; lean_object* v___y_479_; lean_object* v___y_480_; lean_object* v___y_481_; lean_object* v___y_508_; 
if (v_integers_393_ == 0)
{
lean_inc_ref(v_inst_392_);
v___y_508_ = v_inst_392_;
goto v___jp_507_;
}
else
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; 
v___x_549_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__45));
v___x_550_ = lean_box(0);
lean_inc(v_u_391_);
v___x_551_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_551_, 0, v_u_391_);
lean_ctor_set(v___x_551_, 1, v___x_550_);
v___x_552_ = l_Lean_mkConst(v___x_549_, v___x_551_);
lean_inc_ref(v_inst_392_);
lean_inc_ref(v_type_390_);
v___x_553_ = l_Lean_mkAppB(v___x_552_, v_type_390_, v_inst_392_);
v___y_508_ = v___x_553_;
goto v___jp_507_;
}
v___jp_401_:
{
lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___y_422_; uint8_t v___y_423_; 
v___x_418_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__0));
lean_inc_ref(v___y_405_);
v___x_419_ = l_Lean_Name_mkStr2(v___y_405_, v___x_418_);
lean_inc(v___y_404_);
v___x_420_ = l_Lean_mkConst(v___x_419_, v___y_404_);
lean_inc_ref(v_type_390_);
v___x_421_ = l_Lean_mkApp3(v___x_420_, v_type_390_, v___y_403_, v_ofNatInst_411_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(v___x_421_, v___y_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_);
v___y_422_ = _res.v0;
v___y_423_ = _res.v1;
}
if (v___y_423_ == 0)
{
lean_object* v___x_424_; lean_object* v_mod_425_; 
v___x_424_ = lean_box(0);
lean_inc_ref(v___y_407_);
lean_inc(v___y_422_);
lean_inc_ref(v___y_410_);
lean_inc_ref(v___y_408_);
lean_inc_ref(v_inst_392_);
lean_inc(v_u_391_);
lean_inc_ref(v_type_390_);
lean_inc(v___y_409_);
v_mod_425_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v_mod_425_, 0, v___y_409_);
lean_ctor_set(v_mod_425_, 1, v_type_390_);
lean_ctor_set(v_mod_425_, 2, v_u_391_);
lean_ctor_set(v_mod_425_, 3, v_inst_392_);
lean_ctor_set(v_mod_425_, 4, v___y_408_);
lean_ctor_set(v_mod_425_, 5, v___y_410_);
lean_ctor_set(v_mod_425_, 6, v___y_422_);
lean_ctor_set(v_mod_425_, 7, v___y_407_);
lean_ctor_set(v_mod_425_, 8, v___x_424_);
lean_ctor_set(v_mod_425_, 9, v___x_424_);
lean_ctor_set(v_mod_425_, 10, v___x_424_);
lean_ctor_set_uint8(v_mod_425_, sizeof(void*)*11, v_integers_393_);
if (v_integers_393_ == 0)
{
uint8_t v_tag_426_; 
lean_dec(v___y_422_);
lean_dec_ref(v___y_410_);
lean_dec(v___y_409_);
lean_dec_ref(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec(v___y_404_);
lean_dec_ref(v_inst_392_);
lean_dec(v_u_391_);
lean_dec_ref(v_type_390_);
v_tag_426_ = 0;
struct lean_results_1 _res = {v_mod_425_, v_tag_426_};
return _res;
}
else
{
lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v_group_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___y_442_; uint8_t v___y_443_; 
lean_dec_ref_known(v_mod_425_, 11);
v___x_427_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__1));
v___x_428_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__2));
lean_inc_ref_n(v___y_406_, 2);
lean_inc_ref_n(v___y_402_, 2);
v___x_429_ = l_Lean_Name_mkStr4(v___y_402_, v___y_406_, v___x_427_, v___x_428_);
lean_inc_n(v___y_404_, 3);
v___x_430_ = l_Lean_mkConst(v___x_429_, v___y_404_);
lean_inc_ref(v_inst_392_);
lean_inc_ref_n(v_type_390_, 4);
v_group_431_ = l_Lean_mkAppB(v___x_430_, v_type_390_, v_inst_392_);
v___x_432_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__4));
v___x_433_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6));
v___x_434_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__8));
v___x_435_ = l_Lean_mkConst(v___x_434_, v___y_404_);
v___x_436_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__9));
v___x_437_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__10));
v___x_438_ = l_Lean_Name_mkStr4(v___y_402_, v___y_406_, v___x_436_, v___x_437_);
v___x_439_ = l_Lean_mkConst(v___x_438_, v___y_404_);
lean_inc_ref(v_group_431_);
v___x_440_ = l_Lean_mkAppB(v___x_439_, v_type_390_, v_group_431_);
v___x_441_ = l_Lean_mkAppB(v___x_435_, v_type_390_, v___x_440_);
lean_inc(v_u_391_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0(v_type_390_, v_u_391_, v___x_432_, v___x_433_, v___x_441_, v___y_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_);
v___y_442_ = _res.v0;
v___y_443_ = _res.v1;
}
if (v___y_443_ == 0)
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___y_450_; uint8_t v___y_451_; 
v___x_444_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__12));
v___x_445_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_446_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__15));
lean_inc_ref(v___y_406_);
lean_inc_ref(v___y_402_);
v___x_447_ = l_Lean_Name_mkStr4(v___y_402_, v___y_406_, v___x_436_, v___x_446_);
lean_inc(v___y_404_);
v___x_448_ = l_Lean_mkConst(v___x_447_, v___y_404_);
lean_inc_ref_n(v_type_390_, 2);
v___x_449_ = l_Lean_mkAppB(v___x_448_, v_type_390_, v_group_431_);
lean_inc(v_u_391_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkUnaryFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__2(v_type_390_, v_u_391_, v___x_444_, v___x_445_, v___x_449_, v___y_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_);
v___y_450_ = _res.v0;
v___y_451_ = _res.v1;
}
if (v___y_451_ == 0)
{
lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___y_457_; uint8_t v___y_458_; 
v___x_452_ = l_Lean_Int_mkType;
v___x_453_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__16));
lean_inc_ref(v___y_406_);
lean_inc_ref(v___y_402_);
v___x_454_ = l_Lean_Name_mkStr4(v___y_402_, v___y_406_, v___x_427_, v___x_453_);
v___x_455_ = l_Lean_mkConst(v___x_454_, v___y_404_);
lean_inc_ref(v_inst_392_);
lean_inc_ref_n(v_type_390_, 2);
v___x_456_ = l_Lean_mkAppB(v___x_455_, v_type_390_, v_inst_392_);
lean_inc(v_u_391_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1(v_u_391_, v_type_390_, v___x_452_, v___x_456_, v___y_412_, v___y_413_, v___y_414_, v___y_415_, v___y_416_, v___y_417_);
v___y_457_ = _res.v0;
v___y_458_ = _res.v1;
}
if (v___y_458_ == 0)
{
lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; uint8_t v_tag_463_; 
v___x_459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_459_, 0, v___y_442_);
v___x_460_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_460_, 0, v___y_450_);
v___x_461_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_461_, 0, v___y_457_);
v___x_462_ = lean_alloc_ctor(0, 11, 1);
lean_ctor_set(v___x_462_, 0, v___y_409_);
lean_ctor_set(v___x_462_, 1, v_type_390_);
lean_ctor_set(v___x_462_, 2, v_u_391_);
lean_ctor_set(v___x_462_, 3, v_inst_392_);
lean_ctor_set(v___x_462_, 4, v___y_408_);
lean_ctor_set(v___x_462_, 5, v___y_410_);
lean_ctor_set(v___x_462_, 6, v___y_422_);
lean_ctor_set(v___x_462_, 7, v___y_407_);
lean_ctor_set(v___x_462_, 8, v___x_459_);
lean_ctor_set(v___x_462_, 9, v___x_460_);
lean_ctor_set(v___x_462_, 10, v___x_461_);
lean_ctor_set_uint8(v___x_462_, sizeof(void*)*11, v_integers_393_);
v_tag_463_ = 0;
struct lean_results_1 _res = {v___x_462_, v_tag_463_};
return _res;
}
else
{
uint8_t v_tag_464_; 
lean_dec(v___y_450_);
lean_dec(v___y_442_);
lean_dec(v___y_422_);
lean_dec_ref(v___y_410_);
lean_dec(v___y_409_);
lean_dec_ref(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec_ref(v_inst_392_);
lean_dec(v_u_391_);
lean_dec_ref(v_type_390_);
v_tag_464_ = 1;
struct lean_results_1 _res = {v___y_457_, v_tag_464_};
return _res;
}
}
else
{
uint8_t v_tag_465_; 
lean_dec(v___y_442_);
lean_dec(v___y_422_);
lean_dec_ref(v___y_410_);
lean_dec(v___y_409_);
lean_dec_ref(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec(v___y_404_);
lean_dec_ref(v_inst_392_);
lean_dec(v_u_391_);
lean_dec_ref(v_type_390_);
v_tag_465_ = 1;
struct lean_results_1 _res = {v___y_450_, v_tag_465_};
return _res;
}
}
else
{
uint8_t v_tag_466_; 
lean_dec_ref(v_group_431_);
lean_dec(v___y_422_);
lean_dec_ref(v___y_410_);
lean_dec(v___y_409_);
lean_dec_ref(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec(v___y_404_);
lean_dec_ref(v_inst_392_);
lean_dec(v_u_391_);
lean_dec_ref(v_type_390_);
v_tag_466_ = 1;
struct lean_results_1 _res = {v___y_442_, v_tag_466_};
return _res;
}
}
}
else
{
uint8_t v_tag_467_; 
lean_dec_ref(v___y_410_);
lean_dec(v___y_409_);
lean_dec_ref(v___y_408_);
lean_dec_ref(v___y_407_);
lean_dec(v___y_404_);
lean_dec_ref(v_inst_392_);
lean_dec(v_u_391_);
lean_dec_ref(v_type_390_);
v_tag_467_ = 1;
struct lean_results_1 _res = {v___y_422_, v_tag_467_};
return _res;
}
}
v___jp_468_:
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___y_486_; uint8_t v___y_487_; 
v___x_482_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__17));
lean_inc_ref(v___y_469_);
v___x_483_ = l_Lean_Name_mkStr2(v___y_469_, v___x_482_);
lean_inc(v___y_471_);
v___x_484_ = l_Lean_mkConst(v___x_483_, v___y_471_);
lean_inc_ref(v_zeroInst_475_);
lean_inc_ref(v_type_390_);
v___x_485_ = l_Lean_mkAppB(v___x_484_, v_type_390_, v_zeroInst_475_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn(v___x_485_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_);
v___y_486_ = _res.v0;
v___y_487_ = _res.v1;
}
if (v___y_487_ == 0)
{
lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v_ofNatInst_x27_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___y_498_; uint8_t v___y_499_; 
v___x_488_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__18));
lean_inc_ref(v___y_469_);
v___x_489_ = l_Lean_Name_mkStr2(v___y_469_, v___x_488_);
lean_inc_n(v___y_471_, 2);
v___x_490_ = l_Lean_mkConst(v___x_489_, v___y_471_);
lean_inc_ref_n(v_type_390_, 2);
v_ofNatInst_x27_491_ = l_Lean_mkAppB(v___x_490_, v_type_390_, v_zeroInst_475_);
v___x_492_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__19));
v___x_493_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__20));
v___x_494_ = l_Lean_mkConst(v___x_493_, v___y_471_);
v___x_495_ = lean_unsigned_to_nat(0u);
v___x_496_ = lean_obj_once(&l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__21, &l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__21_once, _init_l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__21);
v___x_497_ = l_Lean_mkAppB(v___x_494_, v_type_390_, v___x_496_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_497_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_);
v___y_498_ = _res.v0;
v___y_499_ = _res.v1;
}
if (v___y_499_ == 0)
{
if (!lean_is_scalar(v___y_498_))
{
lean_object* v_val_500_; lean_object* v___x_501_; lean_object* v___y_502_; uint8_t v___y_503_; 
v_val_500_ = lean_ctor_get(v___y_498_, 0);
lean_inc_n(v_val_500_, 2);
lean_dec_ref_known(v___y_498_, 1);
v___x_501_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_501_, v_val_500_, v_ofNatInst_x27_491_, v___y_478_, v___y_479_, v___y_480_, v___y_481_);
v___y_502_ = _res.v0;
v___y_503_ = _res.v1;
}
if (v___y_503_ == 0)
{
lean_dec(v___y_502_);
v___y_402_ = v___y_470_;
v___y_403_ = v___x_496_;
v___y_404_ = v___y_471_;
v___y_405_ = v___x_492_;
v___y_406_ = v___y_472_;
v___y_407_ = v___y_486_;
v___y_408_ = v___y_473_;
v___y_409_ = v___x_495_;
v___y_410_ = v___y_474_;
v_ofNatInst_411_ = v_val_500_;
v___y_412_ = v___y_476_;
v___y_413_ = v___y_477_;
v___y_414_ = v___y_478_;
v___y_415_ = v___y_479_;
v___y_416_ = v___y_480_;
v___y_417_ = v___y_481_;
goto v___jp_401_;
}
else
{
uint8_t v_tag_504_; 
lean_dec(v_val_500_);
lean_dec(v___y_486_);
lean_dec_ref(v___y_474_);
lean_dec_ref(v___y_473_);
lean_dec(v___y_471_);
lean_dec_ref(v_inst_392_);
lean_dec(v_u_391_);
lean_dec_ref(v_type_390_);
v_tag_504_ = 1;
struct lean_results_1 _res = {v___y_502_, v_tag_504_};
return _res;
}
}
else
{
v___y_402_ = v___y_470_;
v___y_403_ = v___x_496_;
v___y_404_ = v___y_471_;
v___y_405_ = v___x_492_;
v___y_406_ = v___y_472_;
v___y_407_ = v___y_486_;
v___y_408_ = v___y_473_;
v___y_409_ = v___x_495_;
v___y_410_ = v___y_474_;
v_ofNatInst_411_ = v_ofNatInst_x27_491_;
v___y_412_ = v___y_476_;
v___y_413_ = v___y_477_;
v___y_414_ = v___y_478_;
v___y_415_ = v___y_479_;
v___y_416_ = v___y_480_;
v___y_417_ = v___y_481_;
goto v___jp_401_;
}
}
else
{
uint8_t v_tag_505_; 
lean_dec_ref(v_ofNatInst_x27_491_);
lean_dec(v___y_486_);
lean_dec_ref(v___y_474_);
lean_dec_ref(v___y_473_);
lean_dec(v___y_471_);
lean_dec_ref(v_inst_392_);
lean_dec(v_u_391_);
lean_dec_ref(v_type_390_);
v_tag_505_ = 1;
struct lean_results_1 _res = {v___y_498_, v_tag_505_};
return _res;
}
}
else
{
uint8_t v_tag_506_; 
lean_dec_ref(v_zeroInst_475_);
lean_dec_ref(v___y_474_);
lean_dec_ref(v___y_473_);
lean_dec(v___y_471_);
lean_dec_ref(v_inst_392_);
lean_dec(v_u_391_);
lean_dec_ref(v_type_390_);
v_tag_506_ = 1;
struct lean_results_1 _res = {v___y_486_, v_tag_506_};
return _res;
}
}
v___jp_507_:
{
lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v_monoid_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___y_524_; uint8_t v___y_525_; 
v___x_509_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__23));
v___x_510_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__24));
v___x_511_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__27));
v___x_512_ = lean_box(0);
lean_inc_n(v_u_391_, 2);
v___x_513_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_513_, 0, v_u_391_);
lean_ctor_set(v___x_513_, 1, v___x_512_);
lean_inc_ref_n(v___x_513_, 3);
v___x_514_ = l_Lean_mkConst(v___x_511_, v___x_513_);
lean_inc_ref(v___y_508_);
lean_inc_ref_n(v_type_390_, 4);
v_monoid_515_ = l_Lean_mkAppB(v___x_514_, v_type_390_, v___y_508_);
v___x_516_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__29));
v___x_517_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31));
v___x_518_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__33));
v___x_519_ = l_Lean_mkConst(v___x_518_, v___x_513_);
v___x_520_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__36));
v___x_521_ = l_Lean_mkConst(v___x_520_, v___x_513_);
lean_inc_ref(v_monoid_515_);
v___x_522_ = l_Lean_mkAppB(v___x_521_, v_type_390_, v_monoid_515_);
v___x_523_ = l_Lean_mkAppB(v___x_519_, v_type_390_, v___x_522_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0(v_type_390_, v_u_391_, v___x_516_, v___x_517_, v___x_523_, v___y_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
v___y_524_ = _res.v0;
v___y_525_ = _res.v1;
}
if (v___y_525_ == 0)
{
lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; lean_object* v___y_530_; uint8_t v___y_531_; 
v___x_526_ = l_Lean_Nat_mkType;
v___x_527_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__38));
lean_inc_ref(v___x_513_);
v___x_528_ = l_Lean_mkConst(v___x_527_, v___x_513_);
lean_inc_ref_n(v_type_390_, 2);
v___x_529_ = l_Lean_mkAppB(v___x_528_, v_type_390_, v___y_508_);
lean_inc(v_u_391_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1(v_u_391_, v_type_390_, v___x_526_, v___x_529_, v___y_394_, v___y_395_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
v___y_530_ = _res.v0;
v___y_531_ = _res.v1;
}
if (v___y_531_ == 0)
{
lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v_zeroInst_x27_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___y_539_; uint8_t v___y_540_; 
v___x_532_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__40));
lean_inc_ref_n(v___x_513_, 2);
v___x_533_ = l_Lean_mkConst(v___x_532_, v___x_513_);
lean_inc_ref_n(v_type_390_, 2);
v_zeroInst_x27_534_ = l_Lean_mkAppB(v___x_533_, v_type_390_, v_monoid_515_);
v___x_535_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__41));
v___x_536_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__42));
v___x_537_ = l_Lean_mkConst(v___x_536_, v___x_513_);
v___x_538_ = l_Lean_Expr_app___override(v___x_537_, v_type_390_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_538_, v___y_395_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
v___y_539_ = _res.v0;
v___y_540_ = _res.v1;
}
if (v___y_540_ == 0)
{
if (!lean_is_scalar(v___y_539_))
{
lean_object* v_val_541_; lean_object* v___x_542_; lean_object* v___y_543_; uint8_t v___y_544_; 
v_val_541_ = lean_ctor_get(v___y_539_, 0);
lean_inc_n(v_val_541_, 2);
lean_dec_ref_known(v___y_539_, 1);
v___x_542_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_checkInst(v___x_542_, v_val_541_, v_zeroInst_x27_534_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
v___y_543_ = _res.v0;
v___y_544_ = _res.v1;
}
if (v___y_544_ == 0)
{
lean_dec(v___y_543_);
v___y_469_ = v___x_535_;
v___y_470_ = v___x_509_;
v___y_471_ = v___x_513_;
v___y_472_ = v___x_510_;
v___y_473_ = v___y_524_;
v___y_474_ = v___y_530_;
v_zeroInst_475_ = v_val_541_;
v___y_476_ = v___y_394_;
v___y_477_ = v___y_395_;
v___y_478_ = v___y_396_;
v___y_479_ = v___y_397_;
v___y_480_ = v___y_398_;
v___y_481_ = v___y_399_;
goto v___jp_468_;
}
else
{
uint8_t v_tag_545_; 
lean_dec(v_val_541_);
lean_dec(v___y_530_);
lean_dec(v___y_524_);
lean_dec_ref_known(v___x_513_, 2);
lean_dec_ref(v_inst_392_);
lean_dec(v_u_391_);
lean_dec_ref(v_type_390_);
v_tag_545_ = 1;
struct lean_results_1 _res = {v___y_543_, v_tag_545_};
return _res;
}
}
else
{
v___y_469_ = v___x_535_;
v___y_470_ = v___x_509_;
v___y_471_ = v___x_513_;
v___y_472_ = v___x_510_;
v___y_473_ = v___y_524_;
v___y_474_ = v___y_530_;
v_zeroInst_475_ = v_zeroInst_x27_534_;
v___y_476_ = v___y_394_;
v___y_477_ = v___y_395_;
v___y_478_ = v___y_396_;
v___y_479_ = v___y_397_;
v___y_480_ = v___y_398_;
v___y_481_ = v___y_399_;
goto v___jp_468_;
}
}
else
{
uint8_t v_tag_546_; 
lean_dec_ref(v_zeroInst_x27_534_);
lean_dec(v___y_530_);
lean_dec(v___y_524_);
lean_dec_ref_known(v___x_513_, 2);
lean_dec_ref(v_inst_392_);
lean_dec(v_u_391_);
lean_dec_ref(v_type_390_);
v_tag_546_ = 1;
struct lean_results_1 _res = {v___y_539_, v_tag_546_};
return _res;
}
}
else
{
uint8_t v_tag_547_; 
lean_dec(v___y_524_);
lean_dec_ref(v_monoid_515_);
lean_dec_ref_known(v___x_513_, 2);
lean_dec_ref(v_inst_392_);
lean_dec(v_u_391_);
lean_dec_ref(v_type_390_);
v_tag_547_ = 1;
struct lean_results_1 _res = {v___y_530_, v_tag_547_};
return _res;
}
}
else
{
uint8_t v_tag_548_; 
lean_dec_ref(v_monoid_515_);
lean_dec_ref_known(v___x_513_, 2);
lean_dec_ref(v___y_508_);
lean_dec_ref(v_inst_392_);
lean_dec(v_u_391_);
lean_dec_ref(v_type_390_);
v_tag_548_ = 1;
struct lean_results_1 _res = {v___y_524_, v_tag_548_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___boxed(lean_object* v_type_554_, lean_object* v_u_555_, lean_object* v_inst_556_, lean_object* v_integers_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_){
_start:
{
uint8_t v_integers_boxed_565_; lean_object* v_res_566_; 
v_integers_boxed_565_ = lean_unbox(v_integers_557_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0(v_type_554_, v_u_555_, v_inst_556_, v_integers_boxed_565_, v___y_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_, v___y_563_);
v_res_566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_566_, 0, _res.v0);
}
lean_dec(v___y_563_);
lean_dec_ref(v___y_562_);
lean_dec(v___y_561_);
lean_dec_ref(v___y_560_);
lean_dec(v___y_559_);
lean_dec_ref(v___y_558_);
return v_res_566_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__1(void){
_start:
{
lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_568_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__0));
v___x_569_ = l_Lean_stringToMessageData(v___x_568_);
return v___x_569_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__3(void){
_start:
{
lean_object* v___x_571_; lean_object* v___x_572_; 
v___x_571_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__2));
v___x_572_ = l_Lean_stringToMessageData(v___x_571_);
return v___x_572_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f(lean_object* v_type_581_, lean_object* v_a_582_, lean_object* v_a_583_, lean_object* v_a_584_, lean_object* v_a_585_, lean_object* v_a_586_, lean_object* v_a_587_){
_start:
{
lean_object* v___y_592_; uint8_t v___y_593_; 
lean_inc_ref(v_type_581_);
{
struct lean_results_1 _res = l_Lean_Meta_getDecLevel_x3f(v_type_581_, v_a_584_, v_a_585_, v_a_586_, v_a_587_);
v___y_592_ = _res.v0;
v___y_593_ = _res.v1;
}
if (v___y_593_ == 0)
{
if (lean_obj_tag(v___y_592_) == 1)
{
lean_object* v_val_594_; lean_object* v___x_596_; uint8_t v_isShared_597_; uint8_t v_isSharedCheck_661_; 
v_val_594_ = lean_ctor_get(v___y_592_, 0);
v_isSharedCheck_661_ = !lean_is_exclusive(v___y_592_);
if (v_isSharedCheck_661_ == 0)
{
v___x_596_ = v___y_592_;
v_isShared_597_ = v_isSharedCheck_661_;
goto v_resetjp_595_;
}
else
{
lean_inc(v_val_594_);
lean_dec(v___y_592_);
v___x_596_ = lean_box(0);
v_isShared_597_ = v_isSharedCheck_661_;
goto v_resetjp_595_;
}
v_resetjp_595_:
{
lean_object* v_fst_599_; uint8_t v_snd_600_; lean_object* v___y_601_; lean_object* v___y_602_; lean_object* v___y_603_; lean_object* v___y_604_; lean_object* v___y_605_; lean_object* v___y_606_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___y_646_; uint8_t v___y_647_; 
v___x_641_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__4));
v___x_642_ = lean_box(0);
lean_inc(v_val_594_);
v___x_643_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_643_, 0, v_val_594_);
lean_ctor_set(v___x_643_, 1, v___x_642_);
lean_inc_ref(v___x_643_);
v___x_644_ = l_Lean_mkConst(v___x_641_, v___x_643_);
lean_inc_ref(v_type_581_);
v___x_645_ = l_Lean_Expr_app___override(v___x_644_, v_type_581_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_645_, v_a_583_, v_a_584_, v_a_585_, v_a_586_, v_a_587_);
v___y_646_ = _res.v0;
v___y_647_ = _res.v1;
}
if (v___y_647_ == 0)
{
if (!lean_is_scalar(v___y_646_))
{
lean_object* v_val_658_; uint8_t v___x_659_; 
lean_dec_ref_known(v___x_643_, 2);
v_val_658_ = lean_ctor_get(v___y_646_, 0);
lean_inc(v_val_658_);
lean_dec_ref_known(v___y_646_, 1);
v___x_659_ = 1;
v_fst_599_ = v_val_658_;
v_snd_600_ = v___x_659_;
v___y_601_ = v_a_582_;
v___y_602_ = v_a_583_;
v___y_603_ = v_a_584_;
v___y_604_ = v_a_585_;
v___y_605_ = v_a_586_;
v___y_606_ = v_a_587_;
goto v___jp_598_;
}
else
{
lean_object* v___x_648_; lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___y_651_; uint8_t v___y_652_; 
v___x_648_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__5));
v___x_649_ = l_Lean_mkConst(v___x_648_, v___x_643_);
lean_inc_ref(v_type_581_);
v___x_650_ = l_Lean_Expr_app___override(v___x_649_, v_type_581_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_synthInstance_x3f___redArg(v___x_650_, v_a_583_, v_a_584_, v_a_585_, v_a_586_, v_a_587_);
v___y_651_ = _res.v0;
v___y_652_ = _res.v1;
}
if (v___y_652_ == 0)
{
if (lean_obj_tag(v___y_651_) == 1)
{
lean_object* v_val_653_; uint8_t v___x_654_; 
v_val_653_ = lean_ctor_get(v___y_651_, 0);
lean_inc(v_val_653_);
lean_dec_ref_known(v___y_651_, 1);
v___x_654_ = 0;
v_fst_599_ = v_val_653_;
v_snd_600_ = v___x_654_;
v___y_601_ = v_a_582_;
v___y_602_ = v_a_583_;
v___y_603_ = v_a_584_;
v___y_604_ = v_a_585_;
v___y_605_ = v_a_586_;
v___y_606_ = v_a_587_;
goto v___jp_598_;
}
else
{
lean_object* v___x_655_; uint8_t v_tag_656_; 
lean_dec(v___y_651_);
lean_del_object(v___x_596_);
lean_dec(v_val_594_);
lean_dec_ref(v_type_581_);
v___x_655_ = lean_box(0);
v_tag_656_ = 0;
struct lean_results_1 _res = {v___x_655_, v_tag_656_};
return _res;
}
}
else
{
uint8_t v_tag_657_; 
lean_del_object(v___x_596_);
lean_dec(v_val_594_);
lean_dec_ref(v_type_581_);
v_tag_657_ = 1;
struct lean_results_1 _res = {v___y_651_, v_tag_657_};
return _res;
}
}
}
else
{
uint8_t v_tag_660_; 
lean_dec_ref_known(v___x_643_, 2);
lean_del_object(v___x_596_);
lean_dec(v_val_594_);
lean_dec_ref(v_type_581_);
v_tag_660_ = 1;
struct lean_results_1 _res = {v___y_646_, v_tag_660_};
return _res;
}
v___jp_598_:
{
lean_object* v___y_607_; uint8_t v___y_608_; 
lean_inc_ref(v_type_581_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0(v_type_581_, v_val_594_, v_fst_599_, v_snd_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_);
v___y_607_ = _res.v0;
v___y_608_ = _res.v1;
}
if (v___y_608_ == 0)
{
lean_object* v___y_609_; uint8_t v___y_610_; 
lean_dec_ref(v_type_581_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v___y_602_, v___y_605_);
v___y_609_ = _res.v0;
v___y_610_ = _res.v1;
}
if (v___y_610_ == 0)
{
lean_object* v_modules_611_; lean_object* v___x_612_; lean_object* v___f_613_; lean_object* v___x_614_; lean_object* v___y_615_; uint8_t v___y_616_; 
v_modules_611_ = lean_ctor_get(v___y_609_, 8);
lean_inc_ref(v_modules_611_);
lean_dec(v___y_609_);
v___x_612_ = lean_array_get_size(v_modules_611_);
lean_dec_ref(v_modules_611_);
v___f_613_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___lam__0), 3, 2);
lean_closure_set(v___f_613_, 0, v___y_607_);
lean_closure_set(v___f_613_, 1, v___x_612_);
v___x_614_ = l_Lean_Meta_Sym_Arith_arithExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_614_, v___f_613_, v___y_602_);
v___y_615_ = _res.v0;
v___y_616_ = _res.v1;
}
if (v___y_616_ == 0)
{
lean_object* v___x_618_; 
lean_dec(v___y_615_);
if (v_isShared_597_ == 0)
{
lean_ctor_set(v___x_596_, 0, v___x_612_);
v___x_618_ = v___x_596_;
goto v_reusejp_617_;
}
else
{
lean_object* v_reuseFailAlloc_620_; 
v_reuseFailAlloc_620_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_620_, 0, v___x_612_);
v___x_618_ = v_reuseFailAlloc_620_;
goto v_reusejp_617_;
}
v_reusejp_617_:
{
uint8_t v_tag_619_; 
v_tag_619_ = 0;
struct lean_results_1 _res = {v___x_618_, v_tag_619_};
return _res;
}
}
else
{
uint8_t v_tag_621_; 
lean_del_object(v___x_596_);
v_tag_621_ = 1;
struct lean_results_1 _res = {v___y_615_, v_tag_621_};
return _res;
}
}
else
{
uint8_t v_tag_622_; 
lean_dec(v___y_607_);
lean_del_object(v___x_596_);
v_tag_622_ = 1;
struct lean_results_1 _res = {v___y_609_, v_tag_622_};
return _res;
}
}
else
{
uint8_t v___x_623_; 
lean_del_object(v___x_596_);
v___x_623_ = l_Lean_Exception_isInterrupt(v___y_607_);
if (v___x_623_ == 0)
{
uint8_t v___x_624_; 
lean_inc(v___y_607_);
v___x_624_ = l_Lean_Exception_isRuntime(v___y_607_);
if (v___x_624_ == 0)
{
lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___y_632_; uint8_t v___y_633_; 
v___x_625_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__1);
v___x_626_ = l_Lean_indentExpr(v_type_581_);
v___x_627_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_627_, 0, v___x_625_);
lean_ctor_set(v___x_627_, 1, v___x_626_);
v___x_628_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___closed__3);
v___x_629_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_629_, 0, v___x_627_);
lean_ctor_set(v___x_629_, 1, v___x_628_);
v___x_630_ = l_Lean_Exception_toMessageData(v___y_607_);
lean_dec(v___y_607_);
v___x_631_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_631_, 0, v___x_629_);
lean_ctor_set(v___x_631_, 1, v___x_630_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v___y_601_);
v___y_632_ = _res.v0;
v___y_633_ = _res.v1;
}
if (v___y_633_ == 0)
{
uint8_t v_verbose_634_; 
v_verbose_634_ = lean_ctor_get_uint8(v___y_632_, 0);
lean_dec(v___y_632_);
if (v_verbose_634_ == 0)
{
lean_dec_ref_known(v___x_631_, 2);
goto v___jp_589_;
}
else
{
lean_object* v___y_635_; uint8_t v___y_636_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_631_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_);
v___y_635_ = _res.v0;
v___y_636_ = _res.v1;
}
if (v___y_636_ == 0)
{
lean_dec(v___y_635_);
goto v___jp_589_;
}
else
{
uint8_t v_tag_637_; 
v_tag_637_ = 1;
struct lean_results_1 _res = {v___y_635_, v_tag_637_};
return _res;
}
}
}
else
{
uint8_t v_tag_638_; 
lean_dec_ref_known(v___x_631_, 2);
v_tag_638_ = 1;
struct lean_results_1 _res = {v___y_632_, v_tag_638_};
return _res;
}
}
else
{
uint8_t v_tag_639_; 
lean_dec_ref(v_type_581_);
v_tag_639_ = 1;
struct lean_results_1 _res = {v___y_607_, v_tag_639_};
return _res;
}
}
else
{
uint8_t v_tag_640_; 
lean_dec_ref(v_type_581_);
v_tag_640_ = 1;
struct lean_results_1 _res = {v___y_607_, v_tag_640_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_662_; uint8_t v_tag_663_; 
lean_dec(v___y_592_);
lean_dec_ref(v_type_581_);
v___x_662_ = lean_box(0);
v_tag_663_ = 0;
struct lean_results_1 _res = {v___x_662_, v_tag_663_};
return _res;
}
}
else
{
uint8_t v_tag_664_; 
lean_dec_ref(v_type_581_);
v_tag_664_ = 1;
struct lean_results_1 _res = {v___y_592_, v_tag_664_};
return _res;
}
v___jp_589_:
{
lean_object* v___x_590_; uint8_t v_tag_591_; 
v___x_590_ = lean_box(0);
v_tag_591_ = 0;
struct lean_results_1 _res = {v___x_590_, v_tag_591_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f___boxed(lean_object* v_type_665_, lean_object* v_a_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_){
_start:
{
lean_object* v_res_673_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f(v_type_665_, v_a_666_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_);
v_res_673_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_673_, 0, _res.v0);
}
lean_dec(v_a_671_);
lean_dec_ref(v_a_670_);
lean_dec(v_a_669_);
lean_dec_ref(v_a_668_);
lean_dec(v_a_667_);
lean_dec_ref(v_a_666_);
return v_res_673_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_674_, lean_object* v_msg_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___redArg(v_msg_675_, v___y_678_, v___y_679_, v___y_680_, v___y_681_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_685_, lean_object* v_msg_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_){
_start:
{
lean_object* v_res_694_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Sym_Arith_MonadCanon_synthInstance___at___00__private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkBinHomoFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__0_spec__1_spec__3(v_00_u03b1_685_, v_msg_686_, v___y_687_, v___y_688_, v___y_689_, v___y_690_, v___y_691_, v___y_692_);
v_res_694_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_694_, 0, _res.v0);
}
lean_dec(v___y_692_);
lean_dec_ref(v___y_691_);
lean_dec(v___y_690_);
lean_dec_ref(v___y_689_);
lean_dec(v___y_688_);
lean_dec_ref(v___y_687_);
return v_res_694_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4_spec__5___redArg(lean_object* v_x_695_, lean_object* v_x_696_, lean_object* v_x_697_, lean_object* v_x_698_){
_start:
{
lean_object* v_ks_699_; lean_object* v_vs_700_; lean_object* v___x_702_; uint8_t v_isShared_703_; uint8_t v_isSharedCheck_726_; 
v_ks_699_ = lean_ctor_get(v_x_695_, 0);
v_vs_700_ = lean_ctor_get(v_x_695_, 1);
v_isSharedCheck_726_ = !lean_is_exclusive(v_x_695_);
if (v_isSharedCheck_726_ == 0)
{
v___x_702_ = v_x_695_;
v_isShared_703_ = v_isSharedCheck_726_;
goto v_resetjp_701_;
}
else
{
lean_inc(v_vs_700_);
lean_inc(v_ks_699_);
lean_dec(v_x_695_);
v___x_702_ = lean_box(0);
v_isShared_703_ = v_isSharedCheck_726_;
goto v_resetjp_701_;
}
v_resetjp_701_:
{
lean_object* v___x_704_; uint8_t v___x_705_; 
v___x_704_ = lean_array_get_size(v_ks_699_);
v___x_705_ = lean_nat_dec_lt(v_x_696_, v___x_704_);
if (v___x_705_ == 0)
{
lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___x_709_; 
lean_dec(v_x_696_);
v___x_706_ = lean_array_push(v_ks_699_, v_x_697_);
v___x_707_ = lean_array_push(v_vs_700_, v_x_698_);
if (v_isShared_703_ == 0)
{
lean_ctor_set(v___x_702_, 1, v___x_707_);
lean_ctor_set(v___x_702_, 0, v___x_706_);
v___x_709_ = v___x_702_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v___x_706_);
lean_ctor_set(v_reuseFailAlloc_710_, 1, v___x_707_);
v___x_709_ = v_reuseFailAlloc_710_;
goto v_reusejp_708_;
}
v_reusejp_708_:
{
return v___x_709_;
}
}
else
{
lean_object* v_k_x27_711_; size_t v___x_712_; size_t v___x_713_; uint8_t v___x_714_; 
v_k_x27_711_ = lean_array_fget_borrowed(v_ks_699_, v_x_696_);
v___x_712_ = lean_ptr_addr(v_x_697_);
v___x_713_ = lean_ptr_addr(v_k_x27_711_);
v___x_714_ = lean_usize_dec_eq(v___x_712_, v___x_713_);
if (v___x_714_ == 0)
{
lean_object* v___x_716_; 
if (v_isShared_703_ == 0)
{
v___x_716_ = v___x_702_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_720_; 
v_reuseFailAlloc_720_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_720_, 0, v_ks_699_);
lean_ctor_set(v_reuseFailAlloc_720_, 1, v_vs_700_);
v___x_716_ = v_reuseFailAlloc_720_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
lean_object* v___x_717_; lean_object* v___x_718_; 
v___x_717_ = lean_unsigned_to_nat(1u);
v___x_718_ = lean_nat_add(v_x_696_, v___x_717_);
lean_dec(v_x_696_);
v_x_695_ = v___x_716_;
v_x_696_ = v___x_718_;
goto _start;
}
}
else
{
lean_object* v___x_721_; lean_object* v___x_722_; lean_object* v___x_724_; 
v___x_721_ = lean_array_fset(v_ks_699_, v_x_696_, v_x_697_);
v___x_722_ = lean_array_fset(v_vs_700_, v_x_696_, v_x_698_);
lean_dec(v_x_696_);
if (v_isShared_703_ == 0)
{
lean_ctor_set(v___x_702_, 1, v___x_722_);
lean_ctor_set(v___x_702_, 0, v___x_721_);
v___x_724_ = v___x_702_;
goto v_reusejp_723_;
}
else
{
lean_object* v_reuseFailAlloc_725_; 
v_reuseFailAlloc_725_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_725_, 0, v___x_721_);
lean_ctor_set(v_reuseFailAlloc_725_, 1, v___x_722_);
v___x_724_ = v_reuseFailAlloc_725_;
goto v_reusejp_723_;
}
v_reusejp_723_:
{
return v___x_724_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4___redArg(lean_object* v_n_727_, lean_object* v_k_728_, lean_object* v_v_729_){
_start:
{
lean_object* v___x_730_; lean_object* v___x_731_; 
v___x_730_ = lean_unsigned_to_nat(0u);
v___x_731_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4_spec__5___redArg(v_n_727_, v___x_730_, v_k_728_, v_v_729_);
return v___x_731_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_732_; 
v___x_732_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_732_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(lean_object* v_x_733_, size_t v_x_734_, size_t v_x_735_, lean_object* v_x_736_, lean_object* v_x_737_){
_start:
{
if (lean_ptr_tag(v_x_733_) == 0)
{
lean_object* v_es_738_; size_t v___x_739_; size_t v___x_740_; lean_object* v_j_741_; lean_object* v___x_742_; uint8_t v___x_743_; 
v_es_738_ = lean_ctor_get(v_x_733_, 0);
v___x_739_ = ((size_t)31ULL);
v___x_740_ = lean_usize_land(v_x_734_, v___x_739_);
v_j_741_ = lean_usize_to_nat(v___x_740_);
v___x_742_ = lean_array_get_size(v_es_738_);
v___x_743_ = lean_nat_dec_lt(v_j_741_, v___x_742_);
if (v___x_743_ == 0)
{
lean_dec(v_j_741_);
lean_dec(v_x_737_);
lean_dec_ref(v_x_736_);
return v_x_733_;
}
else
{
lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_785_; 
lean_inc_ref(v_es_738_);
v_isSharedCheck_785_ = !lean_is_exclusive(v_x_733_);
if (v_isSharedCheck_785_ == 0)
{
lean_object* v_unused_786_; 
v_unused_786_ = lean_ctor_get(v_x_733_, 0);
lean_dec(v_unused_786_);
v___x_745_ = v_x_733_;
v_isShared_746_ = v_isSharedCheck_785_;
goto v_resetjp_744_;
}
else
{
lean_dec(v_x_733_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_785_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v_xs_747_; lean_object* v_v_748_; lean_object* v___x_749_; lean_object* v_xs_x27_750_; lean_object* v___y_752_; 
v_xs_747_ = lean_ensure_exclusive_array(v_es_738_);
v_v_748_ = lean_array_fget_borrowed(v_xs_747_, v_j_741_);
v___x_749_ = lean_box(0);
v_xs_x27_750_ = lean_array_fset_exclusive_no_dec(v_xs_747_, v_j_741_, v___x_749_);
switch(lean_obj_tag(v_v_748_))
{
case 0:
{
lean_object* v_key_757_; lean_object* v_val_758_; lean_object* v___x_760_; uint8_t v_isShared_761_; uint8_t v_isSharedCheck_770_; 
v_key_757_ = lean_ctor_get(v_v_748_, 0);
v_val_758_ = lean_ctor_get(v_v_748_, 1);
v_isSharedCheck_770_ = !lean_is_exclusive(v_v_748_);
if (v_isSharedCheck_770_ == 0)
{
v___x_760_ = v_v_748_;
v_isShared_761_ = v_isSharedCheck_770_;
goto v_resetjp_759_;
}
else
{
lean_inc(v_val_758_);
lean_inc(v_key_757_);
lean_dec(v_v_748_);
v___x_760_ = lean_box(0);
v_isShared_761_ = v_isSharedCheck_770_;
goto v_resetjp_759_;
}
v_resetjp_759_:
{
size_t v___x_762_; size_t v___x_763_; uint8_t v___x_764_; 
v___x_762_ = lean_ptr_addr(v_x_736_);
v___x_763_ = lean_ptr_addr(v_key_757_);
v___x_764_ = lean_usize_dec_eq(v___x_762_, v___x_763_);
if (v___x_764_ == 0)
{
lean_object* v___x_765_; lean_object* v___x_766_; 
lean_del_object(v___x_760_);
v___x_765_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_757_, v_val_758_, v_x_736_, v_x_737_);
v___x_766_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_766_, 0, v___x_765_);
v___y_752_ = v___x_766_;
goto v___jp_751_;
}
else
{
lean_object* v___x_768_; 
lean_dec(v_val_758_);
lean_dec(v_key_757_);
if (v_isShared_761_ == 0)
{
lean_ctor_set(v___x_760_, 1, v_x_737_);
lean_ctor_set(v___x_760_, 0, v_x_736_);
v___x_768_ = v___x_760_;
goto v_reusejp_767_;
}
else
{
lean_object* v_reuseFailAlloc_769_; 
v_reuseFailAlloc_769_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_769_, 0, v_x_736_);
lean_ctor_set(v_reuseFailAlloc_769_, 1, v_x_737_);
v___x_768_ = v_reuseFailAlloc_769_;
goto v_reusejp_767_;
}
v_reusejp_767_:
{
v___y_752_ = v___x_768_;
goto v___jp_751_;
}
}
}
}
case 1:
{
lean_object* v_node_771_; lean_object* v___x_773_; uint8_t v_isShared_774_; uint8_t v_isSharedCheck_783_; 
v_node_771_ = lean_ctor_get(v_v_748_, 0);
v_isSharedCheck_783_ = !lean_is_exclusive(v_v_748_);
if (v_isSharedCheck_783_ == 0)
{
v___x_773_ = v_v_748_;
v_isShared_774_ = v_isSharedCheck_783_;
goto v_resetjp_772_;
}
else
{
lean_inc(v_node_771_);
lean_dec(v_v_748_);
v___x_773_ = lean_box(0);
v_isShared_774_ = v_isSharedCheck_783_;
goto v_resetjp_772_;
}
v_resetjp_772_:
{
size_t v___x_775_; size_t v___x_776_; size_t v___x_777_; size_t v___x_778_; lean_object* v___x_779_; lean_object* v___x_781_; 
v___x_775_ = ((size_t)5ULL);
v___x_776_ = lean_usize_shift_right(v_x_734_, v___x_775_);
v___x_777_ = ((size_t)1ULL);
v___x_778_ = lean_usize_add(v_x_735_, v___x_777_);
v___x_779_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_node_771_, v___x_776_, v___x_778_, v_x_736_, v_x_737_);
if (v_isShared_774_ == 0)
{
lean_ctor_set(v___x_773_, 0, v___x_779_);
v___x_781_ = v___x_773_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_782_; 
v_reuseFailAlloc_782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_782_, 0, v___x_779_);
v___x_781_ = v_reuseFailAlloc_782_;
goto v_reusejp_780_;
}
v_reusejp_780_:
{
v___y_752_ = v___x_781_;
goto v___jp_751_;
}
}
}
case 2:
{
lean_object* v___x_784_; 
v___x_784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_784_, 0, v_x_736_);
lean_ctor_set(v___x_784_, 1, v_x_737_);
v___y_752_ = v___x_784_;
goto v___jp_751_;
}
default: LEAN_UNREACHABLE();
}
v___jp_751_:
{
lean_object* v___x_753_; lean_object* v___x_755_; 
v___x_753_ = lean_array_fset(v_xs_x27_750_, v_j_741_, v___y_752_);
lean_dec(v_j_741_);
if (v_isShared_746_ == 0)
{
lean_ctor_set(v___x_745_, 0, v___x_753_);
v___x_755_ = v___x_745_;
goto v_reusejp_754_;
}
else
{
lean_object* v_reuseFailAlloc_756_; 
v_reuseFailAlloc_756_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_756_, 0, v___x_753_);
v___x_755_ = v_reuseFailAlloc_756_;
goto v_reusejp_754_;
}
v_reusejp_754_:
{
return v___x_755_;
}
}
}
}
}
else
{
lean_object* v_ks_787_; lean_object* v_vs_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_806_; 
v_ks_787_ = lean_ctor_get(v_x_733_, 0);
v_vs_788_ = lean_ctor_get(v_x_733_, 1);
v_isSharedCheck_806_ = !lean_is_exclusive(v_x_733_);
if (v_isSharedCheck_806_ == 0)
{
v___x_790_ = v_x_733_;
v_isShared_791_ = v_isSharedCheck_806_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_vs_788_);
lean_inc(v_ks_787_);
lean_dec(v_x_733_);
v___x_790_ = lean_box(0);
v_isShared_791_ = v_isSharedCheck_806_;
goto v_resetjp_789_;
}
v_resetjp_789_:
{
lean_object* v___x_793_; 
if (v_isShared_791_ == 0)
{
v___x_793_ = v___x_790_;
goto v_reusejp_792_;
}
else
{
lean_object* v_reuseFailAlloc_805_; 
v_reuseFailAlloc_805_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_805_, 0, v_ks_787_);
lean_ctor_set(v_reuseFailAlloc_805_, 1, v_vs_788_);
v___x_793_ = v_reuseFailAlloc_805_;
goto v_reusejp_792_;
}
v_reusejp_792_:
{
lean_object* v_newNode_794_; size_t v___x_795_; uint8_t v___x_796_; 
v_newNode_794_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4___redArg(v___x_793_, v_x_736_, v_x_737_);
v___x_795_ = ((size_t)7ULL);
v___x_796_ = lean_usize_dec_le(v___x_795_, v_x_735_);
if (v___x_796_ == 0)
{
lean_object* v___x_797_; lean_object* v___x_798_; uint8_t v___x_799_; 
v___x_797_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_794_);
v___x_798_ = lean_unsigned_to_nat(4u);
v___x_799_ = lean_nat_dec_lt(v___x_797_, v___x_798_);
lean_dec(v___x_797_);
if (v___x_799_ == 0)
{
lean_object* v_ks_800_; lean_object* v_vs_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; 
v_ks_800_ = lean_ctor_get(v_newNode_794_, 0);
lean_inc_ref(v_ks_800_);
v_vs_801_ = lean_ctor_get(v_newNode_794_, 1);
lean_inc_ref(v_vs_801_);
lean_dec_ref(v_newNode_794_);
v___x_802_ = lean_unsigned_to_nat(0u);
v___x_803_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___closed__0);
v___x_804_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg(v_x_735_, v_ks_800_, v_vs_801_, v___x_802_, v___x_803_);
lean_dec_ref(v_vs_801_);
lean_dec_ref(v_ks_800_);
return v___x_804_;
}
else
{
return v_newNode_794_;
}
}
else
{
return v_newNode_794_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg(size_t v_depth_807_, lean_object* v_keys_808_, lean_object* v_vals_809_, lean_object* v_i_810_, lean_object* v_entries_811_){
_start:
{
lean_object* v___x_812_; uint8_t v___x_813_; 
v___x_812_ = lean_array_get_size(v_keys_808_);
v___x_813_ = lean_nat_dec_lt(v_i_810_, v___x_812_);
if (v___x_813_ == 0)
{
lean_dec(v_i_810_);
return v_entries_811_;
}
else
{
lean_object* v_k_814_; lean_object* v_v_815_; size_t v___x_816_; size_t v___x_817_; size_t v___x_818_; uint64_t v___x_819_; size_t v_h_820_; size_t v___x_821_; lean_object* v___x_822_; size_t v___x_823_; size_t v___x_824_; size_t v___x_825_; size_t v_h_826_; lean_object* v___x_827_; lean_object* v___x_828_; 
v_k_814_ = lean_array_fget_borrowed(v_keys_808_, v_i_810_);
v_v_815_ = lean_array_fget_borrowed(v_vals_809_, v_i_810_);
v___x_816_ = lean_ptr_addr(v_k_814_);
v___x_817_ = ((size_t)3ULL);
v___x_818_ = lean_usize_shift_right(v___x_816_, v___x_817_);
v___x_819_ = lean_usize_to_uint64(v___x_818_);
v_h_820_ = lean_uint64_to_usize(v___x_819_);
v___x_821_ = ((size_t)5ULL);
v___x_822_ = lean_unsigned_to_nat(1u);
v___x_823_ = ((size_t)1ULL);
v___x_824_ = lean_usize_sub(v_depth_807_, v___x_823_);
v___x_825_ = lean_usize_mul(v___x_821_, v___x_824_);
v_h_826_ = lean_usize_shift_right(v_h_820_, v___x_825_);
v___x_827_ = lean_nat_add(v_i_810_, v___x_822_);
lean_dec(v_i_810_);
lean_inc(v_v_815_);
lean_inc(v_k_814_);
v___x_828_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_entries_811_, v_h_826_, v_depth_807_, v_k_814_, v_v_815_);
v_i_810_ = v___x_827_;
v_entries_811_ = v___x_828_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_depth_830_, lean_object* v_keys_831_, lean_object* v_vals_832_, lean_object* v_i_833_, lean_object* v_entries_834_){
_start:
{
size_t v_depth_boxed_835_; lean_object* v_res_836_; 
v_depth_boxed_835_ = lean_unbox_usize(v_depth_830_);
lean_dec(v_depth_830_);
v_res_836_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg(v_depth_boxed_835_, v_keys_831_, v_vals_832_, v_i_833_, v_entries_834_);
lean_dec_ref(v_vals_832_);
lean_dec_ref(v_keys_831_);
return v_res_836_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg___boxed(lean_object* v_x_837_, lean_object* v_x_838_, lean_object* v_x_839_, lean_object* v_x_840_, lean_object* v_x_841_){
_start:
{
size_t v_x_1606__boxed_842_; size_t v_x_1607__boxed_843_; lean_object* v_res_844_; 
v_x_1606__boxed_842_ = lean_unbox_usize(v_x_838_);
lean_dec(v_x_838_);
v_x_1607__boxed_843_ = lean_unbox_usize(v_x_839_);
lean_dec(v_x_839_);
v_res_844_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_x_837_, v_x_1606__boxed_842_, v_x_1607__boxed_843_, v_x_840_, v_x_841_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1___redArg(lean_object* v_x_845_, lean_object* v_x_846_, lean_object* v_x_847_){
_start:
{
size_t v___x_848_; size_t v___x_849_; size_t v___x_850_; uint64_t v___x_851_; size_t v___x_852_; size_t v___x_853_; lean_object* v___x_854_; 
v___x_848_ = lean_ptr_addr(v_x_846_);
v___x_849_ = ((size_t)3ULL);
v___x_850_ = lean_usize_shift_right(v___x_848_, v___x_849_);
v___x_851_ = lean_usize_to_uint64(v___x_850_);
v___x_852_ = lean_uint64_to_usize(v___x_851_);
v___x_853_ = ((size_t)1ULL);
v___x_854_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_x_845_, v___x_852_, v___x_853_, v_x_846_, v_x_847_);
return v___x_854_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyModule_x3f___lam__0(lean_object* v_type_855_, lean_object* v_a_856_, lean_object* v_s_857_){
_start:
{
lean_object* v_exp_858_; lean_object* v_rings_859_; lean_object* v_semirings_860_; lean_object* v_ncRings_861_; lean_object* v_ncSemirings_862_; lean_object* v_typeClassify_863_; lean_object* v_orders_864_; lean_object* v_typeOrderClassify_865_; lean_object* v_modules_866_; lean_object* v_typeModuleClassify_867_; lean_object* v___x_869_; uint8_t v_isShared_870_; uint8_t v_isSharedCheck_875_; 
v_exp_858_ = lean_ctor_get(v_s_857_, 0);
v_rings_859_ = lean_ctor_get(v_s_857_, 1);
v_semirings_860_ = lean_ctor_get(v_s_857_, 2);
v_ncRings_861_ = lean_ctor_get(v_s_857_, 3);
v_ncSemirings_862_ = lean_ctor_get(v_s_857_, 4);
v_typeClassify_863_ = lean_ctor_get(v_s_857_, 5);
v_orders_864_ = lean_ctor_get(v_s_857_, 6);
v_typeOrderClassify_865_ = lean_ctor_get(v_s_857_, 7);
v_modules_866_ = lean_ctor_get(v_s_857_, 8);
v_typeModuleClassify_867_ = lean_ctor_get(v_s_857_, 9);
v_isSharedCheck_875_ = !lean_is_exclusive(v_s_857_);
if (v_isSharedCheck_875_ == 0)
{
v___x_869_ = v_s_857_;
v_isShared_870_ = v_isSharedCheck_875_;
goto v_resetjp_868_;
}
else
{
lean_inc(v_typeModuleClassify_867_);
lean_inc(v_modules_866_);
lean_inc(v_typeOrderClassify_865_);
lean_inc(v_orders_864_);
lean_inc(v_typeClassify_863_);
lean_inc(v_ncSemirings_862_);
lean_inc(v_ncRings_861_);
lean_inc(v_semirings_860_);
lean_inc(v_rings_859_);
lean_inc(v_exp_858_);
lean_dec(v_s_857_);
v___x_869_ = lean_box(0);
v_isShared_870_ = v_isSharedCheck_875_;
goto v_resetjp_868_;
}
v_resetjp_868_:
{
lean_object* v___x_871_; lean_object* v___x_873_; 
v___x_871_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1___redArg(v_typeModuleClassify_867_, v_type_855_, v_a_856_);
if (v_isShared_870_ == 0)
{
lean_ctor_set(v___x_869_, 9, v___x_871_);
v___x_873_ = v___x_869_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_874_; 
v_reuseFailAlloc_874_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_874_, 0, v_exp_858_);
lean_ctor_set(v_reuseFailAlloc_874_, 1, v_rings_859_);
lean_ctor_set(v_reuseFailAlloc_874_, 2, v_semirings_860_);
lean_ctor_set(v_reuseFailAlloc_874_, 3, v_ncRings_861_);
lean_ctor_set(v_reuseFailAlloc_874_, 4, v_ncSemirings_862_);
lean_ctor_set(v_reuseFailAlloc_874_, 5, v_typeClassify_863_);
lean_ctor_set(v_reuseFailAlloc_874_, 6, v_orders_864_);
lean_ctor_set(v_reuseFailAlloc_874_, 7, v_typeOrderClassify_865_);
lean_ctor_set(v_reuseFailAlloc_874_, 8, v_modules_866_);
lean_ctor_set(v_reuseFailAlloc_874_, 9, v___x_871_);
v___x_873_ = v_reuseFailAlloc_874_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
return v___x_873_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_876_, lean_object* v_vals_877_, lean_object* v_k_878_, lean_object* v_miss_879_, size_t v_i_880_){
_start:
{
size_t v___x_881_; uint8_t v___x_882_; 
v___x_881_ = lean_array_size(v_keys_876_);
v___x_882_ = lean_usize_dec_lt(v_i_880_, v___x_881_);
if (v___x_882_ == 0)
{
lean_inc(v_miss_879_);
return v_miss_879_;
}
else
{
lean_object* v_key_883_; size_t v___x_884_; size_t v___x_885_; uint8_t v___x_886_; 
v_key_883_ = lean_array_uget_borrowed(v_keys_876_, v_i_880_);
v___x_884_ = lean_ptr_addr(v_k_878_);
v___x_885_ = lean_ptr_addr(v_key_883_);
v___x_886_ = lean_usize_dec_eq(v___x_884_, v___x_885_);
if (v___x_886_ == 0)
{
size_t v___x_887_; size_t v___x_888_; 
v___x_887_ = ((size_t)1ULL);
v___x_888_ = lean_usize_add(v_i_880_, v___x_887_);
v_i_880_ = v___x_888_;
goto _start;
}
else
{
lean_object* v___x_890_; lean_object* v___x_891_; 
v___x_890_ = lean_array_uget_borrowed(v_vals_877_, v_i_880_);
lean_inc(v___x_890_);
v___x_891_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_891_, 0, v___x_890_);
return v___x_891_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_892_, lean_object* v_vals_893_, lean_object* v_k_894_, lean_object* v_miss_895_, lean_object* v_i_896_){
_start:
{
size_t v_i_boxed_897_; lean_object* v_res_898_; 
v_i_boxed_897_ = lean_unbox_usize(v_i_896_);
lean_dec(v_i_896_);
v_res_898_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(v_keys_892_, v_vals_893_, v_k_894_, v_miss_895_, v_i_boxed_897_);
lean_dec(v_miss_895_);
lean_dec_ref(v_k_894_);
lean_dec_ref(v_vals_893_);
lean_dec_ref(v_keys_892_);
return v_res_898_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(lean_object* v_x_899_, size_t v_x_900_, lean_object* v_x_901_){
_start:
{
if (lean_ptr_tag(v_x_899_) == 0)
{
lean_object* v_es_902_; lean_object* v___x_903_; size_t v___x_904_; size_t v___x_905_; lean_object* v_j_906_; lean_object* v___x_907_; 
v_es_902_ = lean_ctor_get(v_x_899_, 0);
v___x_903_ = lean_box(2);
v___x_904_ = ((size_t)31ULL);
v___x_905_ = lean_usize_land(v_x_900_, v___x_904_);
v_j_906_ = lean_usize_to_nat(v___x_905_);
v___x_907_ = lean_array_get_borrowed(v___x_903_, v_es_902_, v_j_906_);
lean_dec(v_j_906_);
switch(lean_obj_tag(v___x_907_))
{
case 0:
{
lean_object* v_key_908_; lean_object* v_val_909_; size_t v___x_910_; size_t v___x_911_; uint8_t v___x_912_; 
v_key_908_ = lean_ctor_get(v___x_907_, 0);
v_val_909_ = lean_ctor_get(v___x_907_, 1);
v___x_910_ = lean_ptr_addr(v_x_901_);
v___x_911_ = lean_ptr_addr(v_key_908_);
v___x_912_ = lean_usize_dec_eq(v___x_910_, v___x_911_);
if (v___x_912_ == 0)
{
lean_object* v___x_913_; 
v___x_913_ = lean_box(0);
return v___x_913_;
}
else
{
lean_object* v___x_914_; 
lean_inc(v_val_909_);
v___x_914_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_914_, 0, v_val_909_);
return v___x_914_;
}
}
case 1:
{
lean_object* v_node_915_; size_t v___x_916_; size_t v___x_917_; 
v_node_915_ = lean_ctor_get(v___x_907_, 0);
v___x_916_ = ((size_t)5ULL);
v___x_917_ = lean_usize_shift_right(v_x_900_, v___x_916_);
v_x_899_ = v_node_915_;
v_x_900_ = v___x_917_;
goto _start;
}
case 2:
{
lean_object* v___x_919_; 
v___x_919_ = lean_box(0);
return v___x_919_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_920_; lean_object* v_vs_921_; lean_object* v___x_922_; size_t v_i_923_; lean_object* v___x_924_; 
v_ks_920_ = lean_ctor_get(v_x_899_, 0);
v_vs_921_ = lean_ctor_get(v_x_899_, 1);
v___x_922_ = lean_box(0);
v_i_923_ = ((size_t)0ULL);
v___x_924_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(v_ks_920_, v_vs_921_, v_x_901_, v___x_922_, v_i_923_);
return v___x_924_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_925_, lean_object* v_x_926_, lean_object* v_x_927_){
_start:
{
size_t v_x_1825__boxed_928_; lean_object* v_res_929_; 
v_x_1825__boxed_928_ = lean_unbox_usize(v_x_926_);
lean_dec(v_x_926_);
v_res_929_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(v_x_925_, v_x_1825__boxed_928_, v_x_927_);
lean_dec_ref(v_x_927_);
lean_dec_ref(v_x_925_);
return v_res_929_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(lean_object* v_x_930_, lean_object* v_x_931_){
_start:
{
size_t v___x_932_; size_t v___x_933_; size_t v___x_934_; uint64_t v___x_935_; size_t v___x_936_; lean_object* v___x_937_; 
v___x_932_ = lean_ptr_addr(v_x_931_);
v___x_933_ = ((size_t)3ULL);
v___x_934_ = lean_usize_shift_right(v___x_932_, v___x_933_);
v___x_935_ = lean_usize_to_uint64(v___x_934_);
v___x_936_ = lean_uint64_to_usize(v___x_935_);
v___x_937_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(v_x_930_, v___x_936_, v_x_931_);
return v___x_937_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg___boxed(lean_object* v_x_938_, lean_object* v_x_939_){
_start:
{
lean_object* v_res_940_; 
v_res_940_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(v_x_938_, v_x_939_);
lean_dec_ref(v_x_939_);
lean_dec_ref(v_x_938_);
return v_res_940_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Arith_classifyModule_x3f(lean_object* v_type_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_){
_start:
{
lean_object* v___y_949_; uint8_t v___y_950_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v_a_943_, v_a_946_);
v___y_949_ = _res.v0;
v___y_950_ = _res.v1;
}
if (v___y_950_ == 0)
{
lean_object* v_typeModuleClassify_951_; lean_object* v___x_952_; 
v_typeModuleClassify_951_ = lean_ctor_get(v___y_949_, 9);
lean_inc_ref(v_typeModuleClassify_951_);
lean_dec(v___y_949_);
v___x_952_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(v_typeModuleClassify_951_, v_type_941_);
lean_dec_ref(v_typeModuleClassify_951_);
if (lean_obj_tag(v___x_952_) == 1)
{
lean_object* v_val_953_; uint8_t v_tag_954_; 
lean_dec_ref(v_type_941_);
v_val_953_ = lean_ctor_get(v___x_952_, 0);
lean_inc(v_val_953_);
lean_dec_ref_known(v___x_952_, 1);
v_tag_954_ = 0;
struct lean_results_1 _res = {v_val_953_, v_tag_954_};
return _res;
}
else
{
lean_object* v___y_955_; uint8_t v___y_956_; 
lean_dec(v___x_952_);
lean_inc_ref(v_type_941_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f(v_type_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_, v_a_947_);
v___y_955_ = _res.v0;
v___y_956_ = _res.v1;
}
if (v___y_956_ == 0)
{
lean_object* v___f_957_; lean_object* v___x_958_; lean_object* v___y_959_; uint8_t v___y_960_; 
lean_inc(v___y_955_);
v___f_957_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_classifyModule_x3f___lam__0), 3, 2);
lean_closure_set(v___f_957_, 0, v_type_941_);
lean_closure_set(v___f_957_, 1, v___y_955_);
v___x_958_ = l_Lean_Meta_Sym_Arith_arithExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_SymExtension_modifyStateImpl___redArg(v___x_958_, v___f_957_, v_a_943_);
v___y_959_ = _res.v0;
v___y_960_ = _res.v1;
}
if (v___y_960_ == 0)
{
uint8_t v_tag_961_; 
lean_dec(v___y_959_);
v_tag_961_ = 0;
struct lean_results_1 _res = {v___y_955_, v_tag_961_};
return _res;
}
else
{
uint8_t v_tag_962_; 
lean_dec(v___y_955_);
v_tag_962_ = 1;
struct lean_results_1 _res = {v___y_959_, v_tag_962_};
return _res;
}
}
else
{
lean_dec_ref(v_type_941_);
struct lean_results_1 _res = {v___y_955_, v___y_956_};
return _res;
}
}
}
else
{
uint8_t v_tag_963_; 
lean_dec_ref(v_type_941_);
v_tag_963_ = 1;
struct lean_results_1 _res = {v___y_949_, v_tag_963_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_classifyModule_x3f___boxed(lean_object* v_type_964_, lean_object* v_a_965_, lean_object* v_a_966_, lean_object* v_a_967_, lean_object* v_a_968_, lean_object* v_a_969_, lean_object* v_a_970_, lean_object* v_a_971_){
_start:
{
lean_object* v_res_972_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_classifyModule_x3f(v_type_964_, v_a_965_, v_a_966_, v_a_967_, v_a_968_, v_a_969_, v_a_970_);
v_res_972_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_972_, 0, _res.v0);
}
lean_dec(v_a_970_);
lean_dec_ref(v_a_969_);
lean_dec(v_a_968_);
lean_dec_ref(v_a_967_);
lean_dec(v_a_966_);
lean_dec_ref(v_a_965_);
return v_res_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0(lean_object* v_00_u03b2_973_, lean_object* v_x_974_, lean_object* v_x_975_){
_start:
{
lean_object* v___x_976_; 
v___x_976_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___redArg(v_x_974_, v_x_975_);
return v___x_976_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0___boxed(lean_object* v_00_u03b2_977_, lean_object* v_x_978_, lean_object* v_x_979_){
_start:
{
lean_object* v_res_980_; 
v_res_980_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0(v_00_u03b2_977_, v_x_978_, v_x_979_);
lean_dec_ref(v_x_979_);
lean_dec_ref(v_x_978_);
return v_res_980_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1(lean_object* v_00_u03b2_981_, lean_object* v_x_982_, lean_object* v_x_983_, lean_object* v_x_984_){
_start:
{
lean_object* v___x_985_; 
v___x_985_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1___redArg(v_x_982_, v_x_983_, v_x_984_);
return v___x_985_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0(lean_object* v_00_u03b2_986_, lean_object* v_x_987_, size_t v_x_988_, lean_object* v_x_989_){
_start:
{
lean_object* v___x_990_; 
v___x_990_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___redArg(v_x_987_, v_x_988_, v_x_989_);
return v___x_990_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_991_, lean_object* v_x_992_, lean_object* v_x_993_, lean_object* v_x_994_){
_start:
{
size_t v_x_1951__boxed_995_; lean_object* v_res_996_; 
v_x_1951__boxed_995_ = lean_unbox_usize(v_x_993_);
lean_dec(v_x_993_);
v_res_996_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0(v_00_u03b2_991_, v_x_992_, v_x_1951__boxed_995_, v_x_994_);
lean_dec_ref(v_x_994_);
lean_dec_ref(v_x_992_);
return v_res_996_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2(lean_object* v_00_u03b2_997_, lean_object* v_x_998_, size_t v_x_999_, size_t v_x_1000_, lean_object* v_x_1001_, lean_object* v_x_1002_){
_start:
{
lean_object* v___x_1003_; 
v___x_1003_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___redArg(v_x_998_, v_x_999_, v_x_1000_, v_x_1001_, v_x_1002_);
return v___x_1003_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1004_, lean_object* v_x_1005_, lean_object* v_x_1006_, lean_object* v_x_1007_, lean_object* v_x_1008_, lean_object* v_x_1009_){
_start:
{
size_t v_x_1962__boxed_1010_; size_t v_x_1963__boxed_1011_; lean_object* v_res_1012_; 
v_x_1962__boxed_1010_ = lean_unbox_usize(v_x_1006_);
lean_dec(v_x_1006_);
v_x_1963__boxed_1011_ = lean_unbox_usize(v_x_1007_);
lean_dec(v_x_1007_);
v_res_1012_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2(v_00_u03b2_1004_, v_x_1005_, v_x_1962__boxed_1010_, v_x_1963__boxed_1011_, v_x_1008_, v_x_1009_);
return v_res_1012_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1013_, lean_object* v_keys_1014_, lean_object* v_vals_1015_, lean_object* v_heq_1016_, lean_object* v_k_1017_, lean_object* v_miss_1018_, size_t v_i_1019_){
_start:
{
lean_object* v___x_1020_; 
v___x_1020_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___redArg(v_keys_1014_, v_vals_1015_, v_k_1017_, v_miss_1018_, v_i_1019_);
return v___x_1020_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_1021_, lean_object* v_keys_1022_, lean_object* v_vals_1023_, lean_object* v_heq_1024_, lean_object* v_k_1025_, lean_object* v_miss_1026_, lean_object* v_i_1027_){
_start:
{
size_t v_i_boxed_1028_; lean_object* v_res_1029_; 
v_i_boxed_1028_ = lean_unbox_usize(v_i_1027_);
lean_dec(v_i_1027_);
v_res_1029_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__0_spec__0_spec__1(v_00_u03b2_1021_, v_keys_1022_, v_vals_1023_, v_heq_1024_, v_k_1025_, v_miss_1026_, v_i_boxed_1028_);
lean_dec(v_miss_1026_);
lean_dec_ref(v_k_1025_);
lean_dec_ref(v_vals_1023_);
lean_dec_ref(v_keys_1022_);
return v_res_1029_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_1030_, lean_object* v_n_1031_, lean_object* v_k_1032_, lean_object* v_v_1033_){
_start:
{
lean_object* v___x_1034_; 
v___x_1034_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4___redArg(v_n_1031_, v_k_1032_, v_v_1033_);
return v___x_1034_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_1035_, size_t v_depth_1036_, lean_object* v_keys_1037_, lean_object* v_vals_1038_, lean_object* v_heq_1039_, lean_object* v_i_1040_, lean_object* v_entries_1041_){
_start:
{
lean_object* v___x_1042_; 
v___x_1042_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___redArg(v_depth_1036_, v_keys_1037_, v_vals_1038_, v_i_1040_, v_entries_1041_);
return v___x_1042_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1043_, lean_object* v_depth_1044_, lean_object* v_keys_1045_, lean_object* v_vals_1046_, lean_object* v_heq_1047_, lean_object* v_i_1048_, lean_object* v_entries_1049_){
_start:
{
size_t v_depth_boxed_1050_; lean_object* v_res_1051_; 
v_depth_boxed_1050_ = lean_unbox_usize(v_depth_1044_);
lean_dec(v_depth_1044_);
v_res_1051_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__5(v_00_u03b2_1043_, v_depth_boxed_1050_, v_keys_1045_, v_vals_1046_, v_heq_1047_, v_i_1048_, v_entries_1049_);
lean_dec_ref(v_vals_1046_);
lean_dec_ref(v_keys_1045_);
return v_res_1051_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4_spec__5(lean_object* v_00_u03b2_1052_, lean_object* v_x_1053_, lean_object* v_x_1054_, lean_object* v_x_1055_, lean_object* v_x_1056_){
_start:
{
lean_object* v___x_1057_; 
v___x_1057_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Sym_Arith_classifyModule_x3f_spec__1_spec__2_spec__4_spec__5___redArg(v_x_1053_, v_x_1054_, v_x_1055_, v_x_1056_);
return v___x_1057_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(lean_object* v_x_1058_){
_start:
{
if (!lean_is_scalar(v_x_1058_))
{
lean_object* v_p_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; 
v_p_1060_ = lean_ctor_get(v_x_1058_, 2);
v___x_1061_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(v_p_1060_);
v___x_1062_ = lean_unsigned_to_nat(1u);
v___x_1063_ = lean_nat_add(v___x_1061_, v___x_1062_);
lean_dec(v___x_1061_);
return v___x_1063_;
}
else
{
lean_object* v___x_1059_; 
v___x_1059_ = lean_unsigned_to_nat(0u);
return v___x_1059_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength___boxed(lean_object* v_x_1064_){
_start:
{
lean_object* v_res_1065_; 
v_res_1065_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(v_x_1064_);
lean_dec(v_x_1064_);
return v_res_1065_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults(lean_object* v_e_1074_, lean_object* v_e_u2081_1075_, lean_object* v_r_u2081_1076_, lean_object* v_r_u2082_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_, lean_object* v_a_1081_, lean_object* v_a_1082_, lean_object* v_a_1083_){
_start:
{
if (lean_ptr_tag(v_r_u2081_1076_) == 0)
{
lean_dec_ref(v_e_u2081_1075_);
lean_dec_ref(v_e_1074_);
if (lean_ptr_tag(v_r_u2082_1077_) == 0)
{
uint8_t v_contextDependent_1085_; uint8_t v_done_1086_; uint8_t v_contextDependent_1087_; lean_object* v___x_1089_; uint8_t v_isShared_1090_; uint8_t v_isSharedCheck_1097_; 
v_contextDependent_1085_ = lean_ctor_get_uint8(v_r_u2081_1076_, 1);
lean_dec_ref_known(v_r_u2081_1076_, 0);
v_done_1086_ = lean_ctor_get_uint8(v_r_u2082_1077_, 0);
v_contextDependent_1087_ = lean_ctor_get_uint8(v_r_u2082_1077_, 1);
v_isSharedCheck_1097_ = !lean_is_exclusive(v_r_u2082_1077_);
if (v_isSharedCheck_1097_ == 0)
{
v___x_1089_ = v_r_u2082_1077_;
v_isShared_1090_ = v_isSharedCheck_1097_;
goto v_resetjp_1088_;
}
else
{
lean_dec(v_r_u2082_1077_);
v___x_1089_ = lean_box(0);
v_isShared_1090_ = v_isSharedCheck_1097_;
goto v_resetjp_1088_;
}
v_resetjp_1088_:
{
uint8_t v___y_1092_; 
if (v_contextDependent_1085_ == 0)
{
v___y_1092_ = v_contextDependent_1087_;
goto v___jp_1091_;
}
else
{
v___y_1092_ = v_contextDependent_1085_;
goto v___jp_1091_;
}
v___jp_1091_:
{
lean_object* v___x_1094_; 
if (v_isShared_1090_ == 0)
{
v___x_1094_ = v___x_1089_;
goto v_reusejp_1093_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v_reuseFailAlloc_1096_, 0, v_done_1086_);
v___x_1094_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1093_;
}
v_reusejp_1093_:
{
uint8_t v_tag_1095_; 
lean_ctor_set_uint8(v___x_1094_, 1, v___y_1092_);
v_tag_1095_ = 0;
struct lean_results_1 _res = {v___x_1094_, v_tag_1095_};
return _res;
}
}
}
}
else
{
uint8_t v_contextDependent_1098_; lean_object* v_e_x27_1099_; lean_object* v_proof_1100_; uint8_t v_done_1101_; uint8_t v_contextDependent_1102_; lean_object* v___x_1104_; uint8_t v_isShared_1105_; uint8_t v_isSharedCheck_1112_; 
v_contextDependent_1098_ = lean_ctor_get_uint8(v_r_u2081_1076_, 1);
lean_dec_ref_known(v_r_u2081_1076_, 0);
v_e_x27_1099_ = lean_ctor_get(v_r_u2082_1077_, 0);
v_proof_1100_ = lean_ctor_get(v_r_u2082_1077_, 1);
v_done_1101_ = lean_ctor_get_uint8(v_r_u2082_1077_, sizeof(void*)*2);
v_contextDependent_1102_ = lean_ctor_get_uint8(v_r_u2082_1077_, sizeof(void*)*2 + 1);
v_isSharedCheck_1112_ = !lean_is_exclusive(v_r_u2082_1077_);
if (v_isSharedCheck_1112_ == 0)
{
v___x_1104_ = v_r_u2082_1077_;
v_isShared_1105_ = v_isSharedCheck_1112_;
goto v_resetjp_1103_;
}
else
{
lean_inc(v_proof_1100_);
lean_inc(v_e_x27_1099_);
lean_dec(v_r_u2082_1077_);
v___x_1104_ = lean_box(0);
v_isShared_1105_ = v_isSharedCheck_1112_;
goto v_resetjp_1103_;
}
v_resetjp_1103_:
{
uint8_t v___y_1107_; 
if (v_contextDependent_1098_ == 0)
{
v___y_1107_ = v_contextDependent_1102_;
goto v___jp_1106_;
}
else
{
v___y_1107_ = v_contextDependent_1098_;
goto v___jp_1106_;
}
v___jp_1106_:
{
lean_object* v___x_1109_; 
if (v_isShared_1105_ == 0)
{
v___x_1109_ = v___x_1104_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1111_; 
v_reuseFailAlloc_1111_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1111_, 0, v_e_x27_1099_);
lean_ctor_set(v_reuseFailAlloc_1111_, 1, v_proof_1100_);
lean_ctor_set_uint8(v_reuseFailAlloc_1111_, sizeof(void*)*2, v_done_1101_);
v___x_1109_ = v_reuseFailAlloc_1111_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
uint8_t v_tag_1110_; 
lean_ctor_set_uint8(v___x_1109_, sizeof(void*)*2 + 1, v___y_1107_);
v_tag_1110_ = 0;
struct lean_results_1 _res = {v___x_1109_, v_tag_1110_};
return _res;
}
}
}
}
}
else
{
if (lean_ptr_tag(v_r_u2082_1077_) == 0)
{
lean_object* v_proof_1113_; uint8_t v_contextDependent_1114_; lean_object* v___x_1116_; uint8_t v_isShared_1117_; uint8_t v_isSharedCheck_1126_; 
lean_dec_ref(v_e_1074_);
v_proof_1113_ = lean_ctor_get(v_r_u2081_1076_, 1);
v_contextDependent_1114_ = lean_ctor_get_uint8(v_r_u2081_1076_, sizeof(void*)*2 + 1);
v_isSharedCheck_1126_ = !lean_is_exclusive(v_r_u2081_1076_);
if (v_isSharedCheck_1126_ == 0)
{
lean_object* v_unused_1127_; 
v_unused_1127_ = lean_ctor_get(v_r_u2081_1076_, 0);
lean_dec(v_unused_1127_);
v___x_1116_ = v_r_u2081_1076_;
v_isShared_1117_ = v_isSharedCheck_1126_;
goto v_resetjp_1115_;
}
else
{
lean_inc(v_proof_1113_);
lean_dec(v_r_u2081_1076_);
v___x_1116_ = lean_box(0);
v_isShared_1117_ = v_isSharedCheck_1126_;
goto v_resetjp_1115_;
}
v_resetjp_1115_:
{
uint8_t v_done_1118_; uint8_t v_contextDependent_1119_; uint8_t v___y_1121_; 
v_done_1118_ = lean_ctor_get_uint8(v_r_u2082_1077_, 0);
v_contextDependent_1119_ = lean_ctor_get_uint8(v_r_u2082_1077_, 1);
lean_dec_ref_known(v_r_u2082_1077_, 0);
if (v_contextDependent_1114_ == 0)
{
v___y_1121_ = v_contextDependent_1119_;
goto v___jp_1120_;
}
else
{
v___y_1121_ = v_contextDependent_1114_;
goto v___jp_1120_;
}
v___jp_1120_:
{
lean_object* v___x_1123_; 
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 0, v_e_u2081_1075_);
v___x_1123_ = v___x_1116_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v_e_u2081_1075_);
lean_ctor_set(v_reuseFailAlloc_1125_, 1, v_proof_1113_);
v___x_1123_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
uint8_t v_tag_1124_; 
lean_ctor_set_uint8(v___x_1123_, sizeof(void*)*2, v_done_1118_);
lean_ctor_set_uint8(v___x_1123_, sizeof(void*)*2 + 1, v___y_1121_);
v_tag_1124_ = 0;
struct lean_results_1 _res = {v___x_1123_, v_tag_1124_};
return _res;
}
}
}
}
else
{
lean_object* v_proof_1128_; uint8_t v_contextDependent_1129_; lean_object* v_e_x27_1130_; lean_object* v_proof_1131_; uint8_t v_done_1132_; uint8_t v_contextDependent_1133_; lean_object* v___x_1135_; uint8_t v_isShared_1136_; uint8_t v_isSharedCheck_1146_; 
v_proof_1128_ = lean_ctor_get(v_r_u2081_1076_, 1);
lean_inc_ref(v_proof_1128_);
v_contextDependent_1129_ = lean_ctor_get_uint8(v_r_u2081_1076_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_r_u2081_1076_, 2);
v_e_x27_1130_ = lean_ctor_get(v_r_u2082_1077_, 0);
v_proof_1131_ = lean_ctor_get(v_r_u2082_1077_, 1);
v_done_1132_ = lean_ctor_get_uint8(v_r_u2082_1077_, sizeof(void*)*2);
v_contextDependent_1133_ = lean_ctor_get_uint8(v_r_u2082_1077_, sizeof(void*)*2 + 1);
v_isSharedCheck_1146_ = !lean_is_exclusive(v_r_u2082_1077_);
if (v_isSharedCheck_1146_ == 0)
{
v___x_1135_ = v_r_u2082_1077_;
v_isShared_1136_ = v_isSharedCheck_1146_;
goto v_resetjp_1134_;
}
else
{
lean_inc(v_proof_1131_);
lean_inc(v_e_x27_1130_);
lean_dec(v_r_u2082_1077_);
v___x_1135_ = lean_box(0);
v_isShared_1136_ = v_isSharedCheck_1146_;
goto v_resetjp_1134_;
}
v_resetjp_1134_:
{
lean_object* v___y_1137_; uint8_t v___y_1138_; 
lean_inc_ref(v_e_x27_1130_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkEqTrans(v_e_1074_, v_e_u2081_1075_, v_proof_1128_, v_e_x27_1130_, v_proof_1131_, v_a_1078_, v_a_1079_, v_a_1080_, v_a_1081_, v_a_1082_, v_a_1083_);
v___y_1137_ = _res.v0;
v___y_1138_ = _res.v1;
}
if (v___y_1138_ == 0)
{
uint8_t v___y_1140_; 
if (v_contextDependent_1129_ == 0)
{
v___y_1140_ = v_contextDependent_1133_;
goto v___jp_1139_;
}
else
{
v___y_1140_ = v_contextDependent_1129_;
goto v___jp_1139_;
}
v___jp_1139_:
{
lean_object* v___x_1142_; 
if (v_isShared_1136_ == 0)
{
lean_ctor_set(v___x_1135_, 1, v___y_1137_);
v___x_1142_ = v___x_1135_;
goto v_reusejp_1141_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v_e_x27_1130_);
lean_ctor_set(v_reuseFailAlloc_1144_, 1, v___y_1137_);
lean_ctor_set_uint8(v_reuseFailAlloc_1144_, sizeof(void*)*2, v_done_1132_);
v___x_1142_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1141_;
}
v_reusejp_1141_:
{
uint8_t v_tag_1143_; 
lean_ctor_set_uint8(v___x_1142_, sizeof(void*)*2 + 1, v___y_1140_);
v_tag_1143_ = 0;
struct lean_results_1 _res = {v___x_1142_, v_tag_1143_};
return _res;
}
}
}
else
{
uint8_t v_tag_1145_; 
lean_del_object(v___x_1135_);
lean_dec_ref(v_e_x27_1130_);
v_tag_1145_ = 1;
struct lean_results_1 _res = {v___y_1137_, v_tag_1145_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults___boxed(lean_object* v_e_1147_, lean_object* v_e_u2081_1148_, lean_object* v_r_u2081_1149_, lean_object* v_r_u2082_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_, lean_object* v_a_1155_, lean_object* v_a_1156_, lean_object* v_a_1157_){
_start:
{
lean_object* v_res_1158_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults(v_e_1147_, v_e_u2081_1148_, v_r_u2081_1149_, v_r_u2082_1150_, v_a_1151_, v_a_1152_, v_a_1153_, v_a_1154_, v_a_1155_, v_a_1156_);
v_res_1158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1158_, 0, _res.v0);
}
lean_dec(v_a_1156_);
lean_dec_ref(v_a_1155_);
lean_dec(v_a_1154_);
lean_dec_ref(v_a_1153_);
lean_dec(v_a_1152_);
lean_dec_ref(v_a_1151_);
return v_res_1158_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__0(lean_object* v___x_1159_, lean_object* v_toPure_1160_, lean_object* v_____x_1161_){
_start:
{
lean_object* v_snd_1162_; lean_object* v___x_1164_; uint8_t v_isShared_1165_; uint8_t v_isSharedCheck_1170_; 
v_snd_1162_ = lean_ctor_get(v_____x_1161_, 1);
v_isSharedCheck_1170_ = !lean_is_exclusive(v_____x_1161_);
if (v_isSharedCheck_1170_ == 0)
{
lean_object* v_unused_1171_; 
v_unused_1171_ = lean_ctor_get(v_____x_1161_, 0);
lean_dec(v_unused_1171_);
v___x_1164_ = v_____x_1161_;
v_isShared_1165_ = v_isSharedCheck_1170_;
goto v_resetjp_1163_;
}
else
{
lean_inc(v_snd_1162_);
lean_dec(v_____x_1161_);
v___x_1164_ = lean_box(0);
v_isShared_1165_ = v_isSharedCheck_1170_;
goto v_resetjp_1163_;
}
v_resetjp_1163_:
{
lean_object* v___x_1167_; 
if (v_isShared_1165_ == 0)
{
lean_ctor_set(v___x_1164_, 0, v___x_1159_);
v___x_1167_ = v___x_1164_;
goto v_reusejp_1166_;
}
else
{
lean_object* v_reuseFailAlloc_1169_; 
v_reuseFailAlloc_1169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1169_, 0, v___x_1159_);
lean_ctor_set(v_reuseFailAlloc_1169_, 1, v_snd_1162_);
v___x_1167_ = v_reuseFailAlloc_1169_;
goto v_reusejp_1166_;
}
v_reusejp_1166_:
{
lean_object* v___x_1168_; 
v___x_1168_ = lean_apply_2(v_toPure_1160_, lean_box(0), v___x_1167_);
return v___x_1168_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__1(lean_object* v_toPure_1172_, lean_object* v_e_1173_, lean_object* v___f_1174_, lean_object* v___f_1175_, lean_object* v_toBind_1176_, lean_object* v_____x_1177_){
_start:
{
lean_object* v_fst_1178_; lean_object* v_snd_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1205_; 
v_fst_1178_ = lean_ctor_get(v_____x_1177_, 0);
v_snd_1179_ = lean_ctor_get(v_____x_1177_, 1);
v_isSharedCheck_1205_ = !lean_is_exclusive(v_____x_1177_);
if (v_isSharedCheck_1205_ == 0)
{
v___x_1181_ = v_____x_1177_;
v_isShared_1182_ = v_isSharedCheck_1205_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_snd_1179_);
lean_inc(v_fst_1178_);
lean_dec(v_____x_1177_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1205_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
lean_object* v_vars_1183_; lean_object* v_vars_1184_; lean_object* v_varMap_1185_; lean_object* v_one_x3f_1186_; lean_object* v_maxTerms_1187_; lean_object* v___x_1189_; uint8_t v_isShared_1190_; uint8_t v_isSharedCheck_1204_; 
v_vars_1183_ = lean_ctor_get(v_fst_1178_, 0);
lean_inc_ref(v_vars_1183_);
lean_dec(v_fst_1178_);
v_vars_1184_ = lean_ctor_get(v_snd_1179_, 0);
v_varMap_1185_ = lean_ctor_get(v_snd_1179_, 1);
v_one_x3f_1186_ = lean_ctor_get(v_snd_1179_, 2);
v_maxTerms_1187_ = lean_ctor_get(v_snd_1179_, 3);
v_isSharedCheck_1204_ = !lean_is_exclusive(v_snd_1179_);
if (v_isSharedCheck_1204_ == 0)
{
v___x_1189_ = v_snd_1179_;
v_isShared_1190_ = v_isSharedCheck_1204_;
goto v_resetjp_1188_;
}
else
{
lean_inc(v_maxTerms_1187_);
lean_inc(v_one_x3f_1186_);
lean_inc(v_varMap_1185_);
lean_inc(v_vars_1184_);
lean_dec(v_snd_1179_);
v___x_1189_ = lean_box(0);
v_isShared_1190_ = v_isSharedCheck_1204_;
goto v_resetjp_1188_;
}
v_resetjp_1188_:
{
lean_object* v___x_1191_; lean_object* v___f_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1197_; 
v___x_1191_ = lean_array_get_size(v_vars_1183_);
lean_dec_ref(v_vars_1183_);
lean_inc(v_toPure_1172_);
v___f_1192_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1192_, 0, v___x_1191_);
lean_closure_set(v___f_1192_, 1, v_toPure_1172_);
v___x_1193_ = lean_box(0);
lean_inc_ref(v_e_1173_);
v___x_1194_ = lean_array_push(v_vars_1184_, v_e_1173_);
v___x_1195_ = l_Lean_PersistentHashMap_insert___redArg(v___f_1174_, v___f_1175_, v_varMap_1185_, v_e_1173_, v___x_1191_);
if (v_isShared_1190_ == 0)
{
lean_ctor_set(v___x_1189_, 1, v___x_1195_);
lean_ctor_set(v___x_1189_, 0, v___x_1194_);
v___x_1197_ = v___x_1189_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1203_; 
v_reuseFailAlloc_1203_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1203_, 0, v___x_1194_);
lean_ctor_set(v_reuseFailAlloc_1203_, 1, v___x_1195_);
lean_ctor_set(v_reuseFailAlloc_1203_, 2, v_one_x3f_1186_);
lean_ctor_set(v_reuseFailAlloc_1203_, 3, v_maxTerms_1187_);
v___x_1197_ = v_reuseFailAlloc_1203_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
lean_object* v___x_1199_; 
if (v_isShared_1182_ == 0)
{
lean_ctor_set(v___x_1181_, 1, v___x_1197_);
lean_ctor_set(v___x_1181_, 0, v___x_1193_);
v___x_1199_ = v___x_1181_;
goto v_reusejp_1198_;
}
else
{
lean_object* v_reuseFailAlloc_1202_; 
v_reuseFailAlloc_1202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1202_, 0, v___x_1193_);
lean_ctor_set(v_reuseFailAlloc_1202_, 1, v___x_1197_);
v___x_1199_ = v_reuseFailAlloc_1202_;
goto v_reusejp_1198_;
}
v_reusejp_1198_:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; 
v___x_1200_ = lean_apply_2(v_toPure_1172_, lean_box(0), v___x_1199_);
v___x_1201_ = lean_apply_4(v_toBind_1176_, lean_box(0), lean_box(0), v___x_1200_, v___f_1192_);
return v___x_1201_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__2(lean_object* v___f_1206_, lean_object* v___f_1207_, lean_object* v_e_1208_, lean_object* v_toPure_1209_, lean_object* v_toBind_1210_, lean_object* v___f_1211_, lean_object* v_____x_1212_){
_start:
{
lean_object* v_fst_1213_; lean_object* v_snd_1214_; lean_object* v___x_1216_; uint8_t v_isShared_1217_; uint8_t v_isSharedCheck_1230_; 
v_fst_1213_ = lean_ctor_get(v_____x_1212_, 0);
v_snd_1214_ = lean_ctor_get(v_____x_1212_, 1);
v_isSharedCheck_1230_ = !lean_is_exclusive(v_____x_1212_);
if (v_isSharedCheck_1230_ == 0)
{
v___x_1216_ = v_____x_1212_;
v_isShared_1217_ = v_isSharedCheck_1230_;
goto v_resetjp_1215_;
}
else
{
lean_inc(v_snd_1214_);
lean_inc(v_fst_1213_);
lean_dec(v_____x_1212_);
v___x_1216_ = lean_box(0);
v_isShared_1217_ = v_isSharedCheck_1230_;
goto v_resetjp_1215_;
}
v_resetjp_1215_:
{
lean_object* v_varMap_1218_; lean_object* v___x_1219_; 
v_varMap_1218_ = lean_ctor_get(v_fst_1213_, 1);
lean_inc_ref(v_varMap_1218_);
lean_dec(v_fst_1213_);
v___x_1219_ = l_Lean_PersistentHashMap_find_x3f___redArg(v___f_1206_, v___f_1207_, v_varMap_1218_, v_e_1208_);
lean_dec_ref(v_varMap_1218_);
if (lean_obj_tag(v___x_1219_) == 1)
{
lean_object* v_val_1220_; lean_object* v___x_1222_; 
lean_dec(v___f_1211_);
lean_dec(v_toBind_1210_);
v_val_1220_ = lean_ctor_get(v___x_1219_, 0);
lean_inc(v_val_1220_);
lean_dec_ref_known(v___x_1219_, 1);
if (v_isShared_1217_ == 0)
{
lean_ctor_set(v___x_1216_, 0, v_val_1220_);
v___x_1222_ = v___x_1216_;
goto v_reusejp_1221_;
}
else
{
lean_object* v_reuseFailAlloc_1224_; 
v_reuseFailAlloc_1224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1224_, 0, v_val_1220_);
lean_ctor_set(v_reuseFailAlloc_1224_, 1, v_snd_1214_);
v___x_1222_ = v_reuseFailAlloc_1224_;
goto v_reusejp_1221_;
}
v_reusejp_1221_:
{
lean_object* v___x_1223_; 
v___x_1223_ = lean_apply_2(v_toPure_1209_, lean_box(0), v___x_1222_);
return v___x_1223_;
}
}
else
{
lean_object* v___x_1226_; 
lean_dec(v___x_1219_);
lean_inc(v_snd_1214_);
if (v_isShared_1217_ == 0)
{
lean_ctor_set(v___x_1216_, 0, v_snd_1214_);
v___x_1226_ = v___x_1216_;
goto v_reusejp_1225_;
}
else
{
lean_object* v_reuseFailAlloc_1229_; 
v_reuseFailAlloc_1229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1229_, 0, v_snd_1214_);
lean_ctor_set(v_reuseFailAlloc_1229_, 1, v_snd_1214_);
v___x_1226_ = v_reuseFailAlloc_1229_;
goto v_reusejp_1225_;
}
v_reusejp_1225_:
{
lean_object* v___x_1227_; lean_object* v___x_1228_; 
v___x_1227_ = lean_apply_2(v_toPure_1209_, lean_box(0), v___x_1226_);
v___x_1228_ = lean_apply_4(v_toBind_1210_, lean_box(0), lean_box(0), v___x_1227_, v___f_1211_);
return v___x_1228_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(lean_object* v_inst_1233_, lean_object* v_e_1234_, lean_object* v_a_1235_){
_start:
{
lean_object* v_toApplicative_1236_; lean_object* v_toBind_1237_; lean_object* v___x_1239_; uint8_t v_isShared_1240_; uint8_t v_isSharedCheck_1251_; 
v_toApplicative_1236_ = lean_ctor_get(v_inst_1233_, 0);
v_toBind_1237_ = lean_ctor_get(v_inst_1233_, 1);
v_isSharedCheck_1251_ = !lean_is_exclusive(v_inst_1233_);
if (v_isSharedCheck_1251_ == 0)
{
v___x_1239_ = v_inst_1233_;
v_isShared_1240_ = v_isSharedCheck_1251_;
goto v_resetjp_1238_;
}
else
{
lean_inc(v_toBind_1237_);
lean_inc(v_toApplicative_1236_);
lean_dec(v_inst_1233_);
v___x_1239_ = lean_box(0);
v_isShared_1240_ = v_isSharedCheck_1251_;
goto v_resetjp_1238_;
}
v_resetjp_1238_:
{
lean_object* v_toPure_1241_; lean_object* v___f_1242_; lean_object* v___f_1243_; lean_object* v___f_1244_; lean_object* v___f_1245_; lean_object* v___x_1247_; 
v_toPure_1241_ = lean_ctor_get(v_toApplicative_1236_, 1);
lean_inc_n(v_toPure_1241_, 3);
lean_dec_ref(v_toApplicative_1236_);
v___f_1242_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___closed__0));
v___f_1243_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___closed__1));
lean_inc_n(v_toBind_1237_, 2);
lean_inc_ref(v_e_1234_);
v___f_1244_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__1), 6, 5);
lean_closure_set(v___f_1244_, 0, v_toPure_1241_);
lean_closure_set(v___f_1244_, 1, v_e_1234_);
lean_closure_set(v___f_1244_, 2, v___f_1242_);
lean_closure_set(v___f_1244_, 3, v___f_1243_);
lean_closure_set(v___f_1244_, 4, v_toBind_1237_);
v___f_1245_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg___lam__2), 7, 6);
lean_closure_set(v___f_1245_, 0, v___f_1242_);
lean_closure_set(v___f_1245_, 1, v___f_1243_);
lean_closure_set(v___f_1245_, 2, v_e_1234_);
lean_closure_set(v___f_1245_, 3, v_toPure_1241_);
lean_closure_set(v___f_1245_, 4, v_toBind_1237_);
lean_closure_set(v___f_1245_, 5, v___f_1244_);
lean_inc_ref(v_a_1235_);
if (v_isShared_1240_ == 0)
{
lean_ctor_set(v___x_1239_, 1, v_a_1235_);
lean_ctor_set(v___x_1239_, 0, v_a_1235_);
v___x_1247_ = v___x_1239_;
goto v_reusejp_1246_;
}
else
{
lean_object* v_reuseFailAlloc_1250_; 
v_reuseFailAlloc_1250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1250_, 0, v_a_1235_);
lean_ctor_set(v_reuseFailAlloc_1250_, 1, v_a_1235_);
v___x_1247_ = v_reuseFailAlloc_1250_;
goto v_reusejp_1246_;
}
v_reusejp_1246_:
{
lean_object* v___x_1248_; lean_object* v___x_1249_; 
v___x_1248_ = lean_apply_2(v_toPure_1241_, lean_box(0), v___x_1247_);
v___x_1249_ = lean_apply_4(v_toBind_1237_, lean_box(0), lean_box(0), v___x_1248_, v___f_1245_);
return v___x_1249_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar(lean_object* v_m_1252_, lean_object* v_inst_1253_, lean_object* v_e_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_){
_start:
{
lean_object* v___x_1257_; 
v___x_1257_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(v_inst_1253_, v_e_1254_, v_a_1256_);
return v___x_1257_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___boxed(lean_object* v_m_1258_, lean_object* v_inst_1259_, lean_object* v_e_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_){
_start:
{
lean_object* v_res_1263_; 
v_res_1263_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar(v_m_1258_, v_inst_1259_, v_e_1260_, v_a_1261_, v_a_1262_);
lean_dec_ref(v_a_1261_);
return v_res_1263_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1264_ = lean_unsigned_to_nat(1u);
v___x_1265_ = lean_nat_to_int(v___x_1264_);
return v___x_1265_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0(lean_object* v_toApplicative_1266_, lean_object* v_r_1267_, uint8_t v_kept_1268_, lean_object* v_____x_1269_){
_start:
{
lean_object* v_fst_1270_; lean_object* v_snd_1271_; lean_object* v___x_1273_; uint8_t v_isShared_1274_; uint8_t v_isSharedCheck_1285_; 
v_fst_1270_ = lean_ctor_get(v_____x_1269_, 0);
v_snd_1271_ = lean_ctor_get(v_____x_1269_, 1);
v_isSharedCheck_1285_ = !lean_is_exclusive(v_____x_1269_);
if (v_isSharedCheck_1285_ == 0)
{
v___x_1273_ = v_____x_1269_;
v_isShared_1274_ = v_isSharedCheck_1285_;
goto v_resetjp_1272_;
}
else
{
lean_inc(v_snd_1271_);
lean_inc(v_fst_1270_);
lean_dec(v_____x_1269_);
v___x_1273_ = lean_box(0);
v_isShared_1274_ = v_isSharedCheck_1285_;
goto v_resetjp_1272_;
}
v_resetjp_1272_:
{
lean_object* v_toPure_1275_; lean_object* v___x_1276_; lean_object* v___x_1277_; lean_object* v___x_1278_; lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v___x_1282_; 
v_toPure_1275_ = lean_ctor_get(v_toApplicative_1266_, 1);
lean_inc(v_toPure_1275_);
lean_dec_ref(v_toApplicative_1266_);
lean_inc(v_fst_1270_);
v___x_1276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1276_, 0, v_fst_1270_);
v___x_1277_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1278_ = lean_box(0);
v___x_1279_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1279_, 0, v___x_1277_);
lean_ctor_set(v___x_1279_, 1, v_fst_1270_);
lean_ctor_set(v___x_1279_, 2, v___x_1278_);
v___x_1280_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1280_, 0, v_r_1267_);
lean_ctor_set(v___x_1280_, 1, v___x_1276_);
lean_ctor_set(v___x_1280_, 2, v___x_1279_);
lean_ctor_set_uint8(v___x_1280_, sizeof(void*)*3, v_kept_1268_);
if (v_isShared_1274_ == 0)
{
lean_ctor_set(v___x_1273_, 0, v___x_1280_);
v___x_1282_ = v___x_1273_;
goto v_reusejp_1281_;
}
else
{
lean_object* v_reuseFailAlloc_1284_; 
v_reuseFailAlloc_1284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1284_, 0, v___x_1280_);
lean_ctor_set(v_reuseFailAlloc_1284_, 1, v_snd_1271_);
v___x_1282_ = v_reuseFailAlloc_1284_;
goto v_reusejp_1281_;
}
v_reusejp_1281_:
{
lean_object* v___x_1283_; 
v___x_1283_ = lean_apply_2(v_toPure_1275_, lean_box(0), v___x_1282_);
return v___x_1283_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___boxed(lean_object* v_toApplicative_1286_, lean_object* v_r_1287_, lean_object* v_kept_1288_, lean_object* v_____x_1289_){
_start:
{
uint8_t v_kept_boxed_1290_; lean_object* v_res_1291_; 
v_kept_boxed_1290_ = lean_unbox(v_kept_1288_);
v_res_1291_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0(v_toApplicative_1286_, v_r_1287_, v_kept_boxed_1290_, v_____x_1289_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(lean_object* v_inst_1292_, lean_object* v_e_u2081_1293_, lean_object* v_r_1294_, uint8_t v_kept_1295_, lean_object* v_a_1296_){
_start:
{
lean_object* v_toApplicative_1297_; lean_object* v_toBind_1298_; lean_object* v___x_1299_; lean_object* v___f_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; 
v_toApplicative_1297_ = lean_ctor_get(v_inst_1292_, 0);
v_toBind_1298_ = lean_ctor_get(v_inst_1292_, 1);
lean_inc(v_toBind_1298_);
v___x_1299_ = lean_box(v_kept_1295_);
lean_inc_ref(v_toApplicative_1297_);
v___f_1300_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1300_, 0, v_toApplicative_1297_);
lean_closure_set(v___f_1300_, 1, v_r_1294_);
lean_closure_set(v___f_1300_, 2, v___x_1299_);
v___x_1301_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(v_inst_1292_, v_e_u2081_1293_, v_a_1296_);
v___x_1302_ = lean_apply_4(v_toBind_1298_, lean_box(0), lean_box(0), v___x_1301_, v___f_1300_);
return v___x_1302_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___boxed(lean_object* v_inst_1303_, lean_object* v_e_u2081_1304_, lean_object* v_r_1305_, lean_object* v_kept_1306_, lean_object* v_a_1307_){
_start:
{
uint8_t v_kept_boxed_1308_; lean_object* v_res_1309_; 
v_kept_boxed_1308_ = lean_unbox(v_kept_1306_);
v_res_1309_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_1303_, v_e_u2081_1304_, v_r_1305_, v_kept_boxed_1308_, v_a_1307_);
return v_res_1309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom(lean_object* v_m_1310_, lean_object* v_inst_1311_, lean_object* v_e_u2081_1312_, lean_object* v_r_1313_, uint8_t v_kept_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_){
_start:
{
lean_object* v___x_1317_; 
v___x_1317_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_1311_, v_e_u2081_1312_, v_r_1313_, v_kept_1314_, v_a_1316_);
return v___x_1317_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___boxed(lean_object* v_m_1318_, lean_object* v_inst_1319_, lean_object* v_e_u2081_1320_, lean_object* v_r_1321_, lean_object* v_kept_1322_, lean_object* v_a_1323_, lean_object* v_a_1324_){
_start:
{
uint8_t v_kept_boxed_1325_; lean_object* v_res_1326_; 
v_kept_boxed_1325_ = lean_unbox(v_kept_1322_);
v_res_1326_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom(v_m_1318_, v_inst_1319_, v_e_u2081_1320_, v_r_1321_, v_kept_boxed_1325_, v_a_1323_, v_a_1324_);
lean_dec_ref(v_a_1323_);
return v_res_1326_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0(lean_object* v_fn_1327_, lean_object* v_toPure_1328_, lean_object* v_____x_1329_){
_start:
{
lean_object* v_fst_1330_; lean_object* v_snd_1331_; lean_object* v___x_1333_; uint8_t v_isShared_1334_; uint8_t v_isSharedCheck_1343_; 
v_fst_1330_ = lean_ctor_get(v_____x_1329_, 0);
v_snd_1331_ = lean_ctor_get(v_____x_1329_, 1);
v_isSharedCheck_1343_ = !lean_is_exclusive(v_____x_1329_);
if (v_isSharedCheck_1343_ == 0)
{
v___x_1333_ = v_____x_1329_;
v_isShared_1334_ = v_isSharedCheck_1343_;
goto v_resetjp_1332_;
}
else
{
lean_inc(v_snd_1331_);
lean_inc(v_fst_1330_);
lean_dec(v_____x_1329_);
v___x_1333_ = lean_box(0);
v_isShared_1334_ = v_isSharedCheck_1343_;
goto v_resetjp_1332_;
}
v_resetjp_1332_:
{
size_t v___x_1335_; size_t v___x_1336_; uint8_t v___x_1337_; lean_object* v___x_1338_; lean_object* v___x_1340_; 
v___x_1335_ = lean_ptr_addr(v_fn_1327_);
v___x_1336_ = lean_ptr_addr(v_fst_1330_);
lean_dec(v_fst_1330_);
v___x_1337_ = lean_usize_dec_eq(v___x_1335_, v___x_1336_);
v___x_1338_ = lean_box(v___x_1337_);
if (v_isShared_1334_ == 0)
{
lean_ctor_set(v___x_1333_, 0, v___x_1338_);
v___x_1340_ = v___x_1333_;
goto v_reusejp_1339_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v___x_1338_);
lean_ctor_set(v_reuseFailAlloc_1342_, 1, v_snd_1331_);
v___x_1340_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1339_;
}
v_reusejp_1339_:
{
lean_object* v___x_1341_; 
v___x_1341_ = lean_apply_2(v_toPure_1328_, lean_box(0), v___x_1340_);
return v___x_1341_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0___boxed(lean_object* v_fn_1344_, lean_object* v_toPure_1345_, lean_object* v_____x_1346_){
_start:
{
lean_object* v_res_1347_; 
v_res_1347_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0(v_fn_1344_, v_toPure_1345_, v_____x_1346_);
lean_dec_ref(v_fn_1344_);
return v_res_1347_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__1(lean_object* v_a_1348_, lean_object* v_toPure_1349_, lean_object* v_a_1350_){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; 
v___x_1351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1351_, 0, v_a_1350_);
lean_ctor_set(v___x_1351_, 1, v_a_1348_);
v___x_1352_ = lean_apply_2(v_toPure_1349_, lean_box(0), v___x_1351_);
return v___x_1352_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(lean_object* v_inst_1353_, lean_object* v_inst_1354_, lean_object* v_fn_1355_, lean_object* v_pre_1356_, lean_object* v_a_1357_){
_start:
{
size_t v___x_1358_; size_t v___x_1359_; uint8_t v___x_1360_; 
v___x_1358_ = lean_ptr_addr(v_fn_1355_);
v___x_1359_ = lean_ptr_addr(v_pre_1356_);
v___x_1360_ = lean_usize_dec_eq(v___x_1358_, v___x_1359_);
if (v___x_1360_ == 0)
{
lean_object* v_toApplicative_1361_; lean_object* v_toBind_1362_; lean_object* v_toPure_1363_; lean_object* v___f_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___f_1367_; lean_object* v___x_1368_; lean_object* v___x_1369_; 
v_toApplicative_1361_ = lean_ctor_get(v_inst_1353_, 0);
lean_inc_ref(v_toApplicative_1361_);
v_toBind_1362_ = lean_ctor_get(v_inst_1353_, 1);
lean_inc_n(v_toBind_1362_, 2);
lean_dec_ref(v_inst_1353_);
v_toPure_1363_ = lean_ctor_get(v_toApplicative_1361_, 1);
lean_inc_n(v_toPure_1363_, 2);
lean_dec_ref(v_toApplicative_1361_);
v___f_1364_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_1364_, 0, v_fn_1355_);
lean_closure_set(v___f_1364_, 1, v_toPure_1363_);
v___x_1365_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_1365_, 0, v_pre_1356_);
v___x_1366_ = lean_apply_2(v_inst_1354_, lean_box(0), v___x_1365_);
v___f_1367_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1367_, 0, v_a_1357_);
lean_closure_set(v___f_1367_, 1, v_toPure_1363_);
v___x_1368_ = lean_apply_4(v_toBind_1362_, lean_box(0), lean_box(0), v___x_1366_, v___f_1367_);
v___x_1369_ = lean_apply_4(v_toBind_1362_, lean_box(0), lean_box(0), v___x_1368_, v___f_1364_);
return v___x_1369_;
}
else
{
lean_object* v_toApplicative_1370_; lean_object* v___x_1372_; uint8_t v_isShared_1373_; uint8_t v_isSharedCheck_1380_; 
lean_dec_ref(v_pre_1356_);
lean_dec_ref(v_fn_1355_);
lean_dec(v_inst_1354_);
v_toApplicative_1370_ = lean_ctor_get(v_inst_1353_, 0);
v_isSharedCheck_1380_ = !lean_is_exclusive(v_inst_1353_);
if (v_isSharedCheck_1380_ == 0)
{
lean_object* v_unused_1381_; 
v_unused_1381_ = lean_ctor_get(v_inst_1353_, 1);
lean_dec(v_unused_1381_);
v___x_1372_ = v_inst_1353_;
v_isShared_1373_ = v_isSharedCheck_1380_;
goto v_resetjp_1371_;
}
else
{
lean_inc(v_toApplicative_1370_);
lean_dec(v_inst_1353_);
v___x_1372_ = lean_box(0);
v_isShared_1373_ = v_isSharedCheck_1380_;
goto v_resetjp_1371_;
}
v_resetjp_1371_:
{
lean_object* v_toPure_1374_; lean_object* v___x_1375_; lean_object* v___x_1377_; 
v_toPure_1374_ = lean_ctor_get(v_toApplicative_1370_, 1);
lean_inc(v_toPure_1374_);
lean_dec_ref(v_toApplicative_1370_);
v___x_1375_ = lean_box(v___x_1360_);
if (v_isShared_1373_ == 0)
{
lean_ctor_set(v___x_1372_, 1, v_a_1357_);
lean_ctor_set(v___x_1372_, 0, v___x_1375_);
v___x_1377_ = v___x_1372_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v___x_1375_);
lean_ctor_set(v_reuseFailAlloc_1379_, 1, v_a_1357_);
v___x_1377_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1376_;
}
v_reusejp_1376_:
{
lean_object* v___x_1378_; 
v___x_1378_ = lean_apply_2(v_toPure_1374_, lean_box(0), v___x_1377_);
return v___x_1378_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst(lean_object* v_m_1382_, lean_object* v_inst_1383_, lean_object* v_inst_1384_, lean_object* v_fn_1385_, lean_object* v_pre_1386_, lean_object* v_a_1387_, lean_object* v_a_1388_){
_start:
{
lean_object* v___x_1389_; 
v___x_1389_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_1383_, v_inst_1384_, v_fn_1385_, v_pre_1386_, v_a_1388_);
return v___x_1389_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___boxed(lean_object* v_m_1390_, lean_object* v_inst_1391_, lean_object* v_inst_1392_, lean_object* v_fn_1393_, lean_object* v_pre_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_){
_start:
{
lean_object* v_res_1397_; 
v_res_1397_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst(v_m_1390_, v_inst_1391_, v_inst_1392_, v_fn_1393_, v_pre_1394_, v_a_1395_, v_a_1396_);
lean_dec_ref(v_a_1395_);
return v_res_1397_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__0(lean_object* v_fst_1398_, lean_object* v_toPure_1399_, lean_object* v_____x_1400_){
_start:
{
lean_object* v_snd_1401_; lean_object* v___x_1403_; uint8_t v_isShared_1404_; uint8_t v_isSharedCheck_1409_; 
v_snd_1401_ = lean_ctor_get(v_____x_1400_, 1);
v_isSharedCheck_1409_ = !lean_is_exclusive(v_____x_1400_);
if (v_isSharedCheck_1409_ == 0)
{
lean_object* v_unused_1410_; 
v_unused_1410_ = lean_ctor_get(v_____x_1400_, 0);
lean_dec(v_unused_1410_);
v___x_1403_ = v_____x_1400_;
v_isShared_1404_ = v_isSharedCheck_1409_;
goto v_resetjp_1402_;
}
else
{
lean_inc(v_snd_1401_);
lean_dec(v_____x_1400_);
v___x_1403_ = lean_box(0);
v_isShared_1404_ = v_isSharedCheck_1409_;
goto v_resetjp_1402_;
}
v_resetjp_1402_:
{
lean_object* v___x_1406_; 
if (v_isShared_1404_ == 0)
{
lean_ctor_set(v___x_1403_, 0, v_fst_1398_);
v___x_1406_ = v___x_1403_;
goto v_reusejp_1405_;
}
else
{
lean_object* v_reuseFailAlloc_1408_; 
v_reuseFailAlloc_1408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1408_, 0, v_fst_1398_);
lean_ctor_set(v_reuseFailAlloc_1408_, 1, v_snd_1401_);
v___x_1406_ = v_reuseFailAlloc_1408_;
goto v_reusejp_1405_;
}
v_reusejp_1405_:
{
lean_object* v___x_1407_; 
v___x_1407_ = lean_apply_2(v_toPure_1399_, lean_box(0), v___x_1406_);
return v___x_1407_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__1(lean_object* v_toPure_1411_, lean_object* v_toBind_1412_, lean_object* v_____x_1413_){
_start:
{
lean_object* v_snd_1414_; lean_object* v_fst_1415_; lean_object* v___x_1417_; uint8_t v_isShared_1418_; uint8_t v_isSharedCheck_1438_; 
v_snd_1414_ = lean_ctor_get(v_____x_1413_, 1);
v_fst_1415_ = lean_ctor_get(v_____x_1413_, 0);
v_isSharedCheck_1438_ = !lean_is_exclusive(v_____x_1413_);
if (v_isSharedCheck_1438_ == 0)
{
v___x_1417_ = v_____x_1413_;
v_isShared_1418_ = v_isSharedCheck_1438_;
goto v_resetjp_1416_;
}
else
{
lean_inc(v_snd_1414_);
lean_inc(v_fst_1415_);
lean_dec(v_____x_1413_);
v___x_1417_ = lean_box(0);
v_isShared_1418_ = v_isSharedCheck_1438_;
goto v_resetjp_1416_;
}
v_resetjp_1416_:
{
lean_object* v_vars_1419_; lean_object* v_varMap_1420_; lean_object* v_maxTerms_1421_; lean_object* v___x_1423_; uint8_t v_isShared_1424_; uint8_t v_isSharedCheck_1436_; 
v_vars_1419_ = lean_ctor_get(v_snd_1414_, 0);
v_varMap_1420_ = lean_ctor_get(v_snd_1414_, 1);
v_maxTerms_1421_ = lean_ctor_get(v_snd_1414_, 3);
v_isSharedCheck_1436_ = !lean_is_exclusive(v_snd_1414_);
if (v_isSharedCheck_1436_ == 0)
{
lean_object* v_unused_1437_; 
v_unused_1437_ = lean_ctor_get(v_snd_1414_, 2);
lean_dec(v_unused_1437_);
v___x_1423_ = v_snd_1414_;
v_isShared_1424_ = v_isSharedCheck_1436_;
goto v_resetjp_1422_;
}
else
{
lean_inc(v_maxTerms_1421_);
lean_inc(v_varMap_1420_);
lean_inc(v_vars_1419_);
lean_dec(v_snd_1414_);
v___x_1423_ = lean_box(0);
v_isShared_1424_ = v_isSharedCheck_1436_;
goto v_resetjp_1422_;
}
v_resetjp_1422_:
{
lean_object* v___f_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1429_; 
lean_inc(v_toPure_1411_);
lean_inc(v_fst_1415_);
v___f_1425_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1425_, 0, v_fst_1415_);
lean_closure_set(v___f_1425_, 1, v_toPure_1411_);
v___x_1426_ = lean_box(0);
v___x_1427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1427_, 0, v_fst_1415_);
if (v_isShared_1424_ == 0)
{
lean_ctor_set(v___x_1423_, 2, v___x_1427_);
v___x_1429_ = v___x_1423_;
goto v_reusejp_1428_;
}
else
{
lean_object* v_reuseFailAlloc_1435_; 
v_reuseFailAlloc_1435_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_1435_, 0, v_vars_1419_);
lean_ctor_set(v_reuseFailAlloc_1435_, 1, v_varMap_1420_);
lean_ctor_set(v_reuseFailAlloc_1435_, 2, v___x_1427_);
lean_ctor_set(v_reuseFailAlloc_1435_, 3, v_maxTerms_1421_);
v___x_1429_ = v_reuseFailAlloc_1435_;
goto v_reusejp_1428_;
}
v_reusejp_1428_:
{
lean_object* v___x_1431_; 
if (v_isShared_1418_ == 0)
{
lean_ctor_set(v___x_1417_, 1, v___x_1429_);
lean_ctor_set(v___x_1417_, 0, v___x_1426_);
v___x_1431_ = v___x_1417_;
goto v_reusejp_1430_;
}
else
{
lean_object* v_reuseFailAlloc_1434_; 
v_reuseFailAlloc_1434_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1434_, 0, v___x_1426_);
lean_ctor_set(v_reuseFailAlloc_1434_, 1, v___x_1429_);
v___x_1431_ = v_reuseFailAlloc_1434_;
goto v_reusejp_1430_;
}
v_reusejp_1430_:
{
lean_object* v___x_1432_; lean_object* v___x_1433_; 
v___x_1432_ = lean_apply_2(v_toPure_1411_, lean_box(0), v___x_1431_);
v___x_1433_ = lean_apply_4(v_toBind_1412_, lean_box(0), lean_box(0), v___x_1432_, v___f_1425_);
return v___x_1433_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2(lean_object* v_snd_1439_, lean_object* v_toPure_1440_, lean_object* v_a_1441_){
_start:
{
lean_object* v___x_1442_; lean_object* v___x_1443_; 
v___x_1442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1442_, 0, v_a_1441_);
lean_ctor_set(v___x_1442_, 1, v_snd_1439_);
v___x_1443_ = lean_apply_2(v_toPure_1440_, lean_box(0), v___x_1442_);
return v___x_1443_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0(void){
_start:
{
lean_object* v___x_1444_; lean_object* v___x_1445_; 
v___x_1444_ = lean_unsigned_to_nat(0u);
v___x_1445_ = lean_nat_to_int(v___x_1444_);
return v___x_1445_;
}
}
static uint8_t _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1(void){
_start:
{
lean_object* v___x_1446_; lean_object* v___x_1447_; uint8_t v___x_1448_; 
v___x_1446_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1447_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0);
v___x_1448_ = lean_int_dec_le(v___x_1447_, v___x_1446_);
return v___x_1448_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2(void){
_start:
{
lean_object* v___x_1449_; lean_object* v___x_1450_; lean_object* v___x_1451_; 
v___x_1449_ = lean_box(0);
v___x_1450_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2, &l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__2);
v___x_1451_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1451_, 0, v___x_1450_);
lean_ctor_set(v___x_1451_, 1, v___x_1449_);
return v___x_1451_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3(void){
_start:
{
lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; 
v___x_1452_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__2);
v___x_1453_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_1454_ = l_Lean_Expr_const___override(v___x_1453_, v___x_1452_);
return v___x_1454_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6(void){
_start:
{
lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; 
v___x_1458_ = lean_box(0);
v___x_1459_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_1460_ = l_Lean_Expr_const___override(v___x_1459_, v___x_1458_);
return v___x_1460_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9(void){
_start:
{
lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; 
v___x_1465_ = lean_box(0);
v___x_1466_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__8));
v___x_1467_ = l_Lean_Expr_const___override(v___x_1466_, v___x_1465_);
return v___x_1467_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10(void){
_start:
{
lean_object* v___x_1468_; lean_object* v___x_1469_; 
v___x_1468_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1469_ = lean_int_neg(v___x_1468_);
return v___x_1469_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11(void){
_start:
{
lean_object* v___x_1470_; lean_object* v___x_1471_; 
v___x_1470_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10);
v___x_1471_ = l_Int_toNat(v___x_1470_);
return v___x_1471_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12(void){
_start:
{
lean_object* v___x_1472_; lean_object* v___x_1473_; 
v___x_1472_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__11);
v___x_1473_ = l_Lean_instToExprInt_mkNat(v___x_1472_);
return v___x_1473_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13(void){
_start:
{
lean_object* v___x_1474_; lean_object* v___x_1475_; lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; 
v___x_1474_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__12);
v___x_1475_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9);
v___x_1476_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6);
v___x_1477_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3);
v___x_1478_ = l_Lean_mkApp3(v___x_1477_, v___x_1476_, v___x_1475_, v___x_1474_);
return v___x_1478_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14(void){
_start:
{
lean_object* v___x_1479_; lean_object* v___x_1480_; 
v___x_1479_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1480_ = l_Int_toNat(v___x_1479_);
return v___x_1480_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15(void){
_start:
{
lean_object* v___x_1481_; lean_object* v___x_1482_; 
v___x_1481_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__14);
v___x_1482_ = l_Lean_instToExprInt_mkNat(v___x_1481_);
return v___x_1482_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16(void){
_start:
{
lean_object* v___x_1483_; lean_object* v___x_1484_; 
v___x_1483_ = lean_unsigned_to_nat(1u);
v___x_1484_ = l_Lean_mkNatLit(v___x_1483_);
return v___x_1484_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3(lean_object* v_toPure_1485_, lean_object* v_inst_1486_, lean_object* v_toBind_1487_, lean_object* v___f_1488_, uint8_t v_isNat_1489_, lean_object* v_____x_1490_){
_start:
{
lean_object* v_fst_1491_; lean_object* v_snd_1492_; lean_object* v___x_1494_; uint8_t v_isShared_1495_; uint8_t v_isSharedCheck_1513_; 
v_fst_1491_ = lean_ctor_get(v_____x_1490_, 0);
v_snd_1492_ = lean_ctor_get(v_____x_1490_, 1);
v_isSharedCheck_1513_ = !lean_is_exclusive(v_____x_1490_);
if (v_isSharedCheck_1513_ == 0)
{
v___x_1494_ = v_____x_1490_;
v_isShared_1495_ = v_isSharedCheck_1513_;
goto v_resetjp_1493_;
}
else
{
lean_inc(v_snd_1492_);
lean_inc(v_fst_1491_);
lean_dec(v_____x_1490_);
v___x_1494_ = lean_box(0);
v_isShared_1495_ = v_isSharedCheck_1513_;
goto v_resetjp_1493_;
}
v_resetjp_1493_:
{
lean_object* v___y_1497_; lean_object* v_one_x3f_1503_; 
v_one_x3f_1503_ = lean_ctor_get(v_fst_1491_, 2);
lean_inc(v_one_x3f_1503_);
lean_dec(v_fst_1491_);
if (lean_obj_tag(v_one_x3f_1503_) == 1)
{
lean_object* v_val_1504_; lean_object* v___x_1506_; 
lean_dec(v___f_1488_);
lean_dec(v_toBind_1487_);
lean_dec(v_inst_1486_);
v_val_1504_ = lean_ctor_get(v_one_x3f_1503_, 0);
lean_inc(v_val_1504_);
lean_dec_ref_known(v_one_x3f_1503_, 1);
if (v_isShared_1495_ == 0)
{
lean_ctor_set(v___x_1494_, 0, v_val_1504_);
v___x_1506_ = v___x_1494_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1508_; 
v_reuseFailAlloc_1508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1508_, 0, v_val_1504_);
lean_ctor_set(v_reuseFailAlloc_1508_, 1, v_snd_1492_);
v___x_1506_ = v_reuseFailAlloc_1508_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
lean_object* v___x_1507_; 
v___x_1507_ = lean_apply_2(v_toPure_1485_, lean_box(0), v___x_1506_);
return v___x_1507_;
}
}
else
{
lean_dec(v_one_x3f_1503_);
lean_del_object(v___x_1494_);
if (v_isNat_1489_ == 0)
{
uint8_t v___x_1509_; 
v___x_1509_ = lean_uint8_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__1);
if (v___x_1509_ == 0)
{
lean_object* v___x_1510_; 
v___x_1510_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__13);
v___y_1497_ = v___x_1510_;
goto v___jp_1496_;
}
else
{
lean_object* v___x_1511_; 
v___x_1511_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__15);
v___y_1497_ = v___x_1511_;
goto v___jp_1496_;
}
}
else
{
lean_object* v___x_1512_; 
v___x_1512_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__16);
v___y_1497_ = v___x_1512_;
goto v___jp_1496_;
}
}
v___jp_1496_:
{
lean_object* v___x_1498_; lean_object* v___x_1499_; lean_object* v___f_1500_; lean_object* v___x_1501_; lean_object* v___x_1502_; 
lean_inc_ref(v___y_1497_);
v___x_1498_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_1498_, 0, v___y_1497_);
v___x_1499_ = lean_apply_2(v_inst_1486_, lean_box(0), v___x_1498_);
v___f_1500_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_1500_, 0, v_snd_1492_);
lean_closure_set(v___f_1500_, 1, v_toPure_1485_);
lean_inc(v_toBind_1487_);
v___x_1501_ = lean_apply_4(v_toBind_1487_, lean_box(0), lean_box(0), v___x_1499_, v___f_1500_);
v___x_1502_ = lean_apply_4(v_toBind_1487_, lean_box(0), lean_box(0), v___x_1501_, v___f_1488_);
return v___x_1502_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___boxed(lean_object* v_toPure_1514_, lean_object* v_inst_1515_, lean_object* v_toBind_1516_, lean_object* v___f_1517_, lean_object* v_isNat_1518_, lean_object* v_____x_1519_){
_start:
{
uint8_t v_isNat_boxed_1520_; lean_object* v_res_1521_; 
v_isNat_boxed_1520_ = lean_unbox(v_isNat_1518_);
v_res_1521_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3(v_toPure_1514_, v_inst_1515_, v_toBind_1516_, v___f_1517_, v_isNat_boxed_1520_, v_____x_1519_);
return v_res_1521_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(lean_object* v_inst_1522_, lean_object* v_inst_1523_, uint8_t v_isNat_1524_, lean_object* v_a_1525_){
_start:
{
lean_object* v_toApplicative_1526_; lean_object* v_toBind_1527_; lean_object* v___x_1529_; uint8_t v_isShared_1530_; uint8_t v_isSharedCheck_1540_; 
v_toApplicative_1526_ = lean_ctor_get(v_inst_1522_, 0);
v_toBind_1527_ = lean_ctor_get(v_inst_1522_, 1);
v_isSharedCheck_1540_ = !lean_is_exclusive(v_inst_1522_);
if (v_isSharedCheck_1540_ == 0)
{
v___x_1529_ = v_inst_1522_;
v_isShared_1530_ = v_isSharedCheck_1540_;
goto v_resetjp_1528_;
}
else
{
lean_inc(v_toBind_1527_);
lean_inc(v_toApplicative_1526_);
lean_dec(v_inst_1522_);
v___x_1529_ = lean_box(0);
v_isShared_1530_ = v_isSharedCheck_1540_;
goto v_resetjp_1528_;
}
v_resetjp_1528_:
{
lean_object* v_toPure_1531_; lean_object* v___f_1532_; lean_object* v___x_1533_; lean_object* v___f_1534_; lean_object* v___x_1536_; 
v_toPure_1531_ = lean_ctor_get(v_toApplicative_1526_, 1);
lean_inc_n(v_toPure_1531_, 3);
lean_dec_ref(v_toApplicative_1526_);
lean_inc_n(v_toBind_1527_, 2);
v___f_1532_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__1), 3, 2);
lean_closure_set(v___f_1532_, 0, v_toPure_1531_);
lean_closure_set(v___f_1532_, 1, v_toBind_1527_);
v___x_1533_ = lean_box(v_isNat_1524_);
v___f_1534_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___boxed), 6, 5);
lean_closure_set(v___f_1534_, 0, v_toPure_1531_);
lean_closure_set(v___f_1534_, 1, v_inst_1523_);
lean_closure_set(v___f_1534_, 2, v_toBind_1527_);
lean_closure_set(v___f_1534_, 3, v___f_1532_);
lean_closure_set(v___f_1534_, 4, v___x_1533_);
lean_inc_ref(v_a_1525_);
if (v_isShared_1530_ == 0)
{
lean_ctor_set(v___x_1529_, 1, v_a_1525_);
lean_ctor_set(v___x_1529_, 0, v_a_1525_);
v___x_1536_ = v___x_1529_;
goto v_reusejp_1535_;
}
else
{
lean_object* v_reuseFailAlloc_1539_; 
v_reuseFailAlloc_1539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1539_, 0, v_a_1525_);
lean_ctor_set(v_reuseFailAlloc_1539_, 1, v_a_1525_);
v___x_1536_ = v_reuseFailAlloc_1539_;
goto v_reusejp_1535_;
}
v_reusejp_1535_:
{
lean_object* v___x_1537_; lean_object* v___x_1538_; 
v___x_1537_ = lean_apply_2(v_toPure_1531_, lean_box(0), v___x_1536_);
v___x_1538_ = lean_apply_4(v_toBind_1527_, lean_box(0), lean_box(0), v___x_1537_, v___f_1534_);
return v___x_1538_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___boxed(lean_object* v_inst_1541_, lean_object* v_inst_1542_, lean_object* v_isNat_1543_, lean_object* v_a_1544_){
_start:
{
uint8_t v_isNat_boxed_1545_; lean_object* v_res_1546_; 
v_isNat_boxed_1545_ = lean_unbox(v_isNat_1543_);
v_res_1546_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(v_inst_1541_, v_inst_1542_, v_isNat_boxed_1545_, v_a_1544_);
return v_res_1546_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne(lean_object* v_m_1547_, lean_object* v_inst_1548_, lean_object* v_inst_1549_, uint8_t v_isNat_1550_, lean_object* v_a_1551_, lean_object* v_a_1552_){
_start:
{
lean_object* v___x_1553_; 
v___x_1553_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(v_inst_1548_, v_inst_1549_, v_isNat_1550_, v_a_1552_);
return v___x_1553_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___boxed(lean_object* v_m_1554_, lean_object* v_inst_1555_, lean_object* v_inst_1556_, lean_object* v_isNat_1557_, lean_object* v_a_1558_, lean_object* v_a_1559_){
_start:
{
uint8_t v_isNat_boxed_1560_; lean_object* v_res_1561_; 
v_isNat_boxed_1560_ = lean_unbox(v_isNat_1557_);
v_res_1561_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne(v_m_1554_, v_inst_1555_, v_inst_1556_, v_isNat_boxed_1560_, v_a_1558_, v_a_1559_);
lean_dec_ref(v_a_1558_);
return v_res_1561_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__0(lean_object* v_toPure_1562_, lean_object* v_val_1563_, lean_object* v_____x_1564_){
_start:
{
lean_object* v_fst_1565_; lean_object* v_snd_1566_; lean_object* v___x_1568_; uint8_t v_isShared_1569_; uint8_t v_isSharedCheck_1579_; 
v_fst_1565_ = lean_ctor_get(v_____x_1564_, 0);
v_snd_1566_ = lean_ctor_get(v_____x_1564_, 1);
v_isSharedCheck_1579_ = !lean_is_exclusive(v_____x_1564_);
if (v_isSharedCheck_1579_ == 0)
{
v___x_1568_ = v_____x_1564_;
v_isShared_1569_ = v_isSharedCheck_1579_;
goto v_resetjp_1567_;
}
else
{
lean_inc(v_snd_1566_);
lean_inc(v_fst_1565_);
lean_dec(v_____x_1564_);
v___x_1568_ = lean_box(0);
v_isShared_1569_ = v_isSharedCheck_1579_;
goto v_resetjp_1567_;
}
v_resetjp_1567_:
{
lean_object* v___y_1571_; uint8_t v___x_1576_; 
v___x_1576_ = lean_unbox(v_fst_1565_);
lean_dec(v_fst_1565_);
if (v___x_1576_ == 0)
{
lean_object* v___x_1577_; 
lean_dec(v_val_1563_);
v___x_1577_ = lean_box(0);
v___y_1571_ = v___x_1577_;
goto v___jp_1570_;
}
else
{
lean_object* v___x_1578_; 
v___x_1578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1578_, 0, v_val_1563_);
v___y_1571_ = v___x_1578_;
goto v___jp_1570_;
}
v___jp_1570_:
{
lean_object* v___x_1573_; 
if (v_isShared_1569_ == 0)
{
lean_ctor_set(v___x_1568_, 0, v___y_1571_);
v___x_1573_ = v___x_1568_;
goto v_reusejp_1572_;
}
else
{
lean_object* v_reuseFailAlloc_1575_; 
v_reuseFailAlloc_1575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1575_, 0, v___y_1571_);
lean_ctor_set(v_reuseFailAlloc_1575_, 1, v_snd_1566_);
v___x_1573_ = v_reuseFailAlloc_1575_;
goto v_reusejp_1572_;
}
v_reusejp_1572_:
{
lean_object* v___x_1574_; 
v___x_1574_ = lean_apply_2(v_toPure_1562_, lean_box(0), v___x_1573_);
return v___x_1574_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1(lean_object* v_a_1580_, lean_object* v_toPure_1581_, uint8_t v_a_1582_){
_start:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; 
v___x_1583_ = lean_box(v_a_1582_);
v___x_1584_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1584_, 0, v___x_1583_);
lean_ctor_set(v___x_1584_, 1, v_a_1580_);
v___x_1585_ = lean_apply_2(v_toPure_1581_, lean_box(0), v___x_1584_);
return v___x_1585_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1___boxed(lean_object* v_a_1586_, lean_object* v_toPure_1587_, lean_object* v_a_1588_){
_start:
{
uint8_t v_a_boxed_1589_; lean_object* v_res_1590_; 
v_a_boxed_1589_ = lean_unbox(v_a_1588_);
v_res_1590_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1(v_a_1586_, v_toPure_1587_, v_a_boxed_1589_);
return v_res_1590_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(lean_object* v_inst_1594_, lean_object* v_inst_1595_, lean_object* v_e_1596_, lean_object* v_a_1597_){
_start:
{
lean_object* v___y_1599_; lean_object* v___y_1613_; lean_object* v___x_1626_; uint8_t v___x_1627_; 
v___x_1626_ = l_Lean_Expr_cleanupAnnotations(v_e_1596_);
v___x_1627_ = l_Lean_Expr_isApp(v___x_1626_);
if (v___x_1627_ == 0)
{
lean_dec_ref(v___x_1626_);
lean_dec(v_inst_1595_);
v___y_1599_ = v_a_1597_;
goto v___jp_1598_;
}
else
{
lean_object* v___x_1628_; uint8_t v___x_1629_; 
v___x_1628_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1626_);
v___x_1629_ = l_Lean_Expr_isApp(v___x_1628_);
if (v___x_1629_ == 0)
{
lean_dec_ref(v___x_1628_);
lean_dec_ref(v___x_1626_);
lean_dec(v_inst_1595_);
v___y_1599_ = v_a_1597_;
goto v___jp_1598_;
}
else
{
lean_object* v___x_1630_; uint8_t v___x_1631_; 
v___x_1630_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1628_);
v___x_1631_ = l_Lean_Expr_isApp(v___x_1630_);
if (v___x_1631_ == 0)
{
lean_dec_ref(v___x_1630_);
lean_dec_ref(v___x_1628_);
lean_dec_ref(v___x_1626_);
lean_dec(v_inst_1595_);
v___y_1599_ = v_a_1597_;
goto v___jp_1598_;
}
else
{
lean_object* v___x_1632_; lean_object* v___x_1633_; uint8_t v___x_1634_; 
v___x_1632_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1630_);
v___x_1633_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22));
v___x_1634_ = l_Lean_Expr_isConstOf(v___x_1632_, v___x_1633_);
lean_dec_ref(v___x_1632_);
if (v___x_1634_ == 0)
{
lean_dec_ref(v___x_1630_);
lean_dec_ref(v___x_1628_);
lean_dec_ref(v___x_1626_);
lean_dec(v_inst_1595_);
v___y_1599_ = v_a_1597_;
goto v___jp_1598_;
}
else
{
lean_object* v_arg_1635_; 
v_arg_1635_ = lean_ctor_get(v___x_1628_, 1);
lean_inc_ref(v_arg_1635_);
lean_dec_ref(v___x_1628_);
if (lean_ptr_tag(v_arg_1635_) == 9)
{
lean_object* v_a_1636_; 
v_a_1636_ = lean_ctor_get(v_arg_1635_, 0);
lean_inc_ref(v_a_1636_);
lean_dec_ref_known(v_arg_1635_, 1);
if (lean_ptr_tag(v_a_1636_) == 0)
{
lean_object* v_val_1637_; lean_object* v_arg_1638_; lean_object* v_arg_1639_; lean_object* v___x_1640_; uint8_t v___x_1641_; 
v_val_1637_ = lean_ctor_get(v_a_1636_, 0);
lean_inc(v_val_1637_);
lean_dec_ref_known(v_a_1636_, 1);
v_arg_1638_ = lean_ctor_get(v___x_1626_, 1);
lean_inc_ref(v_arg_1638_);
lean_dec_ref(v___x_1626_);
v_arg_1639_ = lean_ctor_get(v___x_1630_, 1);
lean_inc_ref(v_arg_1639_);
lean_dec_ref(v___x_1630_);
v___x_1640_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_1641_ = l_Lean_Expr_isConstOf(v_arg_1639_, v___x_1640_);
if (v___x_1641_ == 0)
{
lean_object* v___x_1642_; uint8_t v___x_1643_; 
v___x_1642_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_1643_ = l_Lean_Expr_isConstOf(v_arg_1639_, v___x_1642_);
lean_dec_ref(v_arg_1639_);
if (v___x_1643_ == 0)
{
lean_object* v_toApplicative_1644_; lean_object* v___x_1646_; uint8_t v_isShared_1647_; uint8_t v_isSharedCheck_1654_; 
lean_dec_ref(v_arg_1638_);
lean_dec(v_val_1637_);
lean_dec(v_inst_1595_);
v_toApplicative_1644_ = lean_ctor_get(v_inst_1594_, 0);
v_isSharedCheck_1654_ = !lean_is_exclusive(v_inst_1594_);
if (v_isSharedCheck_1654_ == 0)
{
lean_object* v_unused_1655_; 
v_unused_1655_ = lean_ctor_get(v_inst_1594_, 1);
lean_dec(v_unused_1655_);
v___x_1646_ = v_inst_1594_;
v_isShared_1647_ = v_isSharedCheck_1654_;
goto v_resetjp_1645_;
}
else
{
lean_inc(v_toApplicative_1644_);
lean_dec(v_inst_1594_);
v___x_1646_ = lean_box(0);
v_isShared_1647_ = v_isSharedCheck_1654_;
goto v_resetjp_1645_;
}
v_resetjp_1645_:
{
lean_object* v_toPure_1648_; lean_object* v___x_1649_; lean_object* v___x_1651_; 
v_toPure_1648_ = lean_ctor_get(v_toApplicative_1644_, 1);
lean_inc(v_toPure_1648_);
lean_dec_ref(v_toApplicative_1644_);
v___x_1649_ = lean_box(0);
if (v_isShared_1647_ == 0)
{
lean_ctor_set(v___x_1646_, 1, v_a_1597_);
lean_ctor_set(v___x_1646_, 0, v___x_1649_);
v___x_1651_ = v___x_1646_;
goto v_reusejp_1650_;
}
else
{
lean_object* v_reuseFailAlloc_1653_; 
v_reuseFailAlloc_1653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1653_, 0, v___x_1649_);
lean_ctor_set(v_reuseFailAlloc_1653_, 1, v_a_1597_);
v___x_1651_ = v_reuseFailAlloc_1653_;
goto v_reusejp_1650_;
}
v_reusejp_1650_:
{
lean_object* v___x_1652_; 
v___x_1652_ = lean_apply_2(v_toPure_1648_, lean_box(0), v___x_1651_);
return v___x_1652_;
}
}
}
else
{
lean_object* v_toApplicative_1656_; lean_object* v_toBind_1657_; lean_object* v_toPure_1658_; lean_object* v___f_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___f_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; 
v_toApplicative_1656_ = lean_ctor_get(v_inst_1594_, 0);
lean_inc_ref(v_toApplicative_1656_);
v_toBind_1657_ = lean_ctor_get(v_inst_1594_, 1);
lean_inc_n(v_toBind_1657_, 2);
lean_dec_ref(v_inst_1594_);
v_toPure_1658_ = lean_ctor_get(v_toApplicative_1656_, 1);
lean_inc_n(v_toPure_1658_, 2);
lean_dec_ref(v_toApplicative_1656_);
v___f_1659_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1659_, 0, v_toPure_1658_);
lean_closure_set(v___f_1659_, 1, v_val_1637_);
v___x_1660_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstOfNatInt___boxed), 6, 1);
lean_closure_set(v___x_1660_, 0, v_arg_1638_);
v___x_1661_ = lean_apply_2(v_inst_1595_, lean_box(0), v___x_1660_);
v___f_1662_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1662_, 0, v_a_1597_);
lean_closure_set(v___f_1662_, 1, v_toPure_1658_);
v___x_1663_ = lean_apply_4(v_toBind_1657_, lean_box(0), lean_box(0), v___x_1661_, v___f_1662_);
v___x_1664_ = lean_apply_4(v_toBind_1657_, lean_box(0), lean_box(0), v___x_1663_, v___f_1659_);
return v___x_1664_;
}
}
else
{
lean_object* v_toApplicative_1665_; lean_object* v_toBind_1666_; lean_object* v_toPure_1667_; lean_object* v___f_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___f_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; 
lean_dec_ref(v_arg_1639_);
v_toApplicative_1665_ = lean_ctor_get(v_inst_1594_, 0);
lean_inc_ref(v_toApplicative_1665_);
v_toBind_1666_ = lean_ctor_get(v_inst_1594_, 1);
lean_inc_n(v_toBind_1666_, 2);
lean_dec_ref(v_inst_1594_);
v_toPure_1667_ = lean_ctor_get(v_toApplicative_1665_, 1);
lean_inc_n(v_toPure_1667_, 2);
lean_dec_ref(v_toApplicative_1665_);
v___f_1668_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__0), 3, 2);
lean_closure_set(v___f_1668_, 0, v_toPure_1667_);
lean_closure_set(v___f_1668_, 1, v_val_1637_);
v___x_1669_ = lean_alloc_closure((void*)(l_Lean_Meta_Structural_isInstOfNatNat___boxed), 6, 1);
lean_closure_set(v___x_1669_, 0, v_arg_1638_);
v___x_1670_ = lean_apply_2(v_inst_1595_, lean_box(0), v___x_1669_);
v___f_1671_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_1671_, 0, v_a_1597_);
lean_closure_set(v___f_1671_, 1, v_toPure_1667_);
v___x_1672_ = lean_apply_4(v_toBind_1666_, lean_box(0), lean_box(0), v___x_1670_, v___f_1671_);
v___x_1673_ = lean_apply_4(v_toBind_1666_, lean_box(0), lean_box(0), v___x_1672_, v___f_1668_);
return v___x_1673_;
}
}
else
{
lean_dec_ref(v_a_1636_);
lean_dec_ref(v___x_1630_);
lean_dec_ref(v___x_1626_);
lean_dec(v_inst_1595_);
v___y_1613_ = v_a_1597_;
goto v___jp_1612_;
}
}
else
{
lean_dec_ref(v_arg_1635_);
lean_dec_ref(v___x_1630_);
lean_dec_ref(v___x_1626_);
lean_dec(v_inst_1595_);
v___y_1613_ = v_a_1597_;
goto v___jp_1612_;
}
}
}
}
}
v___jp_1598_:
{
lean_object* v_toApplicative_1600_; lean_object* v___x_1602_; uint8_t v_isShared_1603_; uint8_t v_isSharedCheck_1610_; 
v_toApplicative_1600_ = lean_ctor_get(v_inst_1594_, 0);
v_isSharedCheck_1610_ = !lean_is_exclusive(v_inst_1594_);
if (v_isSharedCheck_1610_ == 0)
{
lean_object* v_unused_1611_; 
v_unused_1611_ = lean_ctor_get(v_inst_1594_, 1);
lean_dec(v_unused_1611_);
v___x_1602_ = v_inst_1594_;
v_isShared_1603_ = v_isSharedCheck_1610_;
goto v_resetjp_1601_;
}
else
{
lean_inc(v_toApplicative_1600_);
lean_dec(v_inst_1594_);
v___x_1602_ = lean_box(0);
v_isShared_1603_ = v_isSharedCheck_1610_;
goto v_resetjp_1601_;
}
v_resetjp_1601_:
{
lean_object* v_toPure_1604_; lean_object* v___x_1605_; lean_object* v___x_1607_; 
v_toPure_1604_ = lean_ctor_get(v_toApplicative_1600_, 1);
lean_inc(v_toPure_1604_);
lean_dec_ref(v_toApplicative_1600_);
v___x_1605_ = lean_box(0);
if (v_isShared_1603_ == 0)
{
lean_ctor_set(v___x_1602_, 1, v___y_1599_);
lean_ctor_set(v___x_1602_, 0, v___x_1605_);
v___x_1607_ = v___x_1602_;
goto v_reusejp_1606_;
}
else
{
lean_object* v_reuseFailAlloc_1609_; 
v_reuseFailAlloc_1609_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1609_, 0, v___x_1605_);
lean_ctor_set(v_reuseFailAlloc_1609_, 1, v___y_1599_);
v___x_1607_ = v_reuseFailAlloc_1609_;
goto v_reusejp_1606_;
}
v_reusejp_1606_:
{
lean_object* v___x_1608_; 
v___x_1608_ = lean_apply_2(v_toPure_1604_, lean_box(0), v___x_1607_);
return v___x_1608_;
}
}
}
v___jp_1612_:
{
lean_object* v_toApplicative_1614_; lean_object* v___x_1616_; uint8_t v_isShared_1617_; uint8_t v_isSharedCheck_1624_; 
v_toApplicative_1614_ = lean_ctor_get(v_inst_1594_, 0);
v_isSharedCheck_1624_ = !lean_is_exclusive(v_inst_1594_);
if (v_isSharedCheck_1624_ == 0)
{
lean_object* v_unused_1625_; 
v_unused_1625_ = lean_ctor_get(v_inst_1594_, 1);
lean_dec(v_unused_1625_);
v___x_1616_ = v_inst_1594_;
v_isShared_1617_ = v_isSharedCheck_1624_;
goto v_resetjp_1615_;
}
else
{
lean_inc(v_toApplicative_1614_);
lean_dec(v_inst_1594_);
v___x_1616_ = lean_box(0);
v_isShared_1617_ = v_isSharedCheck_1624_;
goto v_resetjp_1615_;
}
v_resetjp_1615_:
{
lean_object* v_toPure_1618_; lean_object* v___x_1619_; lean_object* v___x_1621_; 
v_toPure_1618_ = lean_ctor_get(v_toApplicative_1614_, 1);
lean_inc(v_toPure_1618_);
lean_dec_ref(v_toApplicative_1614_);
v___x_1619_ = lean_box(0);
if (v_isShared_1617_ == 0)
{
lean_ctor_set(v___x_1616_, 1, v___y_1613_);
lean_ctor_set(v___x_1616_, 0, v___x_1619_);
v___x_1621_ = v___x_1616_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1623_; 
v_reuseFailAlloc_1623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1623_, 0, v___x_1619_);
lean_ctor_set(v_reuseFailAlloc_1623_, 1, v___y_1613_);
v___x_1621_ = v_reuseFailAlloc_1623_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
lean_object* v___x_1622_; 
v___x_1622_ = lean_apply_2(v_toPure_1618_, lean_box(0), v___x_1621_);
return v___x_1622_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___boxed(lean_object* v_inst_1674_, lean_object* v_inst_1675_, lean_object* v_e_1676_, lean_object* v_a_1677_){
_start:
{
lean_object* v_res_1678_; 
v_res_1678_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(v_inst_1674_, v_inst_1675_, v_e_1676_, v_a_1677_);
lean_dec_ref(v_e_1676_);
return v_res_1678_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f(lean_object* v_m_1679_, lean_object* v_inst_1680_, lean_object* v_inst_1681_, lean_object* v_e_1682_, lean_object* v_a_1683_, lean_object* v_a_1684_){
_start:
{
lean_object* v___x_1685_; 
v___x_1685_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(v_inst_1680_, v_inst_1681_, v_e_1682_, v_a_1684_);
return v___x_1685_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___boxed(lean_object* v_m_1686_, lean_object* v_inst_1687_, lean_object* v_inst_1688_, lean_object* v_e_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_){
_start:
{
lean_object* v_res_1692_; 
v_res_1692_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f(v_m_1686_, v_inst_1687_, v_inst_1688_, v_e_1689_, v_a_1690_, v_a_1691_);
lean_dec_ref(v_a_1690_);
lean_dec_ref(v_e_1689_);
return v_res_1692_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(lean_object* v_e_1693_){
_start:
{
lean_object* v___x_1694_; lean_object* v___x_1695_; uint8_t v___x_1696_; 
v___x_1694_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31));
v___x_1695_ = lean_unsigned_to_nat(6u);
v___x_1696_ = l_Lean_Expr_isAppOfArity(v_e_1693_, v___x_1694_, v___x_1695_);
if (v___x_1696_ == 0)
{
lean_object* v___x_1697_; uint8_t v___x_1698_; 
v___x_1697_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6));
v___x_1698_ = l_Lean_Expr_isAppOfArity(v_e_1693_, v___x_1697_, v___x_1695_);
if (v___x_1698_ == 0)
{
lean_object* v___x_1699_; lean_object* v___x_1700_; uint8_t v___x_1701_; 
v___x_1699_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_1700_ = lean_unsigned_to_nat(3u);
v___x_1701_ = l_Lean_Expr_isAppOfArity(v_e_1693_, v___x_1699_, v___x_1700_);
if (v___x_1701_ == 0)
{
lean_object* v___x_1702_; uint8_t v___x_1703_; 
v___x_1702_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_1703_ = l_Lean_Expr_isAppOfArity(v_e_1693_, v___x_1702_, v___x_1695_);
if (v___x_1703_ == 0)
{
lean_object* v___x_1704_; uint8_t v___x_1705_; 
v___x_1704_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22));
v___x_1705_ = l_Lean_Expr_isAppOfArity(v_e_1693_, v___x_1704_, v___x_1700_);
if (v___x_1705_ == 0)
{
lean_object* v___x_1706_; lean_object* v___x_1707_; uint8_t v___x_1708_; 
v___x_1706_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43));
v___x_1707_ = lean_unsigned_to_nat(2u);
v___x_1708_ = l_Lean_Expr_isAppOfArity(v_e_1693_, v___x_1706_, v___x_1707_);
return v___x_1708_;
}
else
{
return v___x_1705_;
}
}
else
{
return v___x_1703_;
}
}
else
{
return v___x_1701_;
}
}
else
{
return v___x_1698_;
}
}
else
{
return v___x_1696_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted___boxed(lean_object* v_e_1709_){
_start:
{
uint8_t v_res_1710_; lean_object* v_r_1711_; 
v_res_1710_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(v_e_1709_);
lean_dec_ref(v_e_1709_);
v_r_1711_ = lean_box(v_res_1710_);
return v_r_1711_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg(lean_object* v_e_1712_, lean_object* v_fa_1713_, lean_object* v_f_1714_, lean_object* v_a_1715_, lean_object* v_b_1716_, lean_object* v_ra_1717_, lean_object* v_rb_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_){
_start:
{
lean_object* v___y_1726_; uint8_t v___y_1727_; 
lean_inc_ref(v_fa_1713_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_mkCongrArg___redArg(v_fa_1713_, v_f_1714_, v_a_1715_, v_ra_1717_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_);
v___y_1726_ = _res.v0;
v___y_1727_ = _res.v1;
}
if (v___y_1727_ == 0)
{
return l_Lean_Meta_Sym_Simp_mkCongr___redArg(v_e_1712_, v_fa_1713_, v_b_1716_, v___y_1726_, v_rb_1718_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_);
}
else
{
lean_dec_ref(v_rb_1718_);
lean_dec_ref(v_b_1716_);
lean_dec_ref(v_fa_1713_);
lean_dec_ref(v_e_1712_);
struct lean_results_1 _res = {v___y_1726_, v___y_1727_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg___boxed(lean_object* v_e_1730_, lean_object* v_fa_1731_, lean_object* v_f_1732_, lean_object* v_a_1733_, lean_object* v_b_1734_, lean_object* v_ra_1735_, lean_object* v_rb_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_, lean_object* v_a_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_){
_start:
{
lean_object* v_res_1744_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg(v_e_1730_, v_fa_1731_, v_f_1732_, v_a_1733_, v_b_1734_, v_ra_1735_, v_rb_1736_, v_a_1737_, v_a_1738_, v_a_1739_, v_a_1740_, v_a_1741_, v_a_1742_);
v_res_1744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1744_, 0, _res.v0);
}
lean_dec(v_a_1742_);
lean_dec_ref(v_a_1741_);
lean_dec(v_a_1740_);
lean_dec_ref(v_a_1739_);
lean_dec(v_a_1738_);
lean_dec_ref(v_a_1737_);
return v_res_1744_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin(lean_object* v_e_1745_, lean_object* v_fa_1746_, lean_object* v_f_1747_, lean_object* v_a_1748_, lean_object* v_b_1749_, lean_object* v_ra_1750_, lean_object* v_rb_1751_, lean_object* v_h_u2081_1752_, lean_object* v_h_u2082_1753_, lean_object* v_a_1754_, lean_object* v_a_1755_, lean_object* v_a_1756_, lean_object* v_a_1757_, lean_object* v_a_1758_, lean_object* v_a_1759_){
_start:
{
return l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___redArg(v_e_1745_, v_fa_1746_, v_f_1747_, v_a_1748_, v_b_1749_, v_ra_1750_, v_rb_1751_, v_a_1754_, v_a_1755_, v_a_1756_, v_a_1757_, v_a_1758_, v_a_1759_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed(lean_object* v_e_1763_, lean_object* v_fa_1764_, lean_object* v_f_1765_, lean_object* v_a_1766_, lean_object* v_b_1767_, lean_object* v_ra_1768_, lean_object* v_rb_1769_, lean_object* v_h_u2081_1770_, lean_object* v_h_u2082_1771_, lean_object* v_a_1772_, lean_object* v_a_1773_, lean_object* v_a_1774_, lean_object* v_a_1775_, lean_object* v_a_1776_, lean_object* v_a_1777_, lean_object* v_a_1778_){
_start:
{
lean_object* v_res_1779_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin(v_e_1763_, v_fa_1764_, v_f_1765_, v_a_1766_, v_b_1767_, v_ra_1768_, v_rb_1769_, v_h_u2081_1770_, v_h_u2082_1771_, v_a_1772_, v_a_1773_, v_a_1774_, v_a_1775_, v_a_1776_, v_a_1777_);
v_res_1779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1779_, 0, _res.v0);
}
lean_dec(v_a_1777_);
lean_dec_ref(v_a_1776_);
lean_dec(v_a_1775_);
lean_dec_ref(v_a_1774_);
lean_dec(v_a_1773_);
lean_dec_ref(v_a_1772_);
return v_res_1779_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly_go(lean_object* v_mod_1780_, lean_object* v_term_1781_, lean_object* v_a_1782_){
_start:
{
if (!lean_is_scalar(v_a_1782_))
{
lean_object* v_p_1786_; 
v_p_1786_ = lean_ctor_get(v_a_1782_, 2);
if (lean_obj_tag(v_p_1786_) == 0)
{
lean_object* v_k_1787_; lean_object* v_v_1788_; lean_object* v___x_1789_; 
lean_dec_ref(v_mod_1780_);
v_k_1787_ = lean_ctor_get(v_a_1782_, 0);
lean_inc(v_k_1787_);
v_v_1788_ = lean_ctor_get(v_a_1782_, 1);
lean_inc(v_v_1788_);
lean_dec_ref_known(v_a_1782_, 3);
v___x_1789_ = lean_apply_2(v_term_1781_, v_k_1787_, v_v_1788_);
return v___x_1789_;
}
else
{
lean_object* v_k_1790_; lean_object* v_v_1791_; lean_object* v___x_1792_; lean_object* v_fst_1793_; lean_object* v_snd_1794_; lean_object* v___x_1796_; uint8_t v_isShared_1797_; uint8_t v_isSharedCheck_1813_; 
lean_inc(v_p_1786_);
v_k_1790_ = lean_ctor_get(v_a_1782_, 0);
lean_inc(v_k_1790_);
v_v_1791_ = lean_ctor_get(v_a_1782_, 1);
lean_inc(v_v_1791_);
lean_dec_ref_known(v_a_1782_, 3);
lean_inc_ref(v_term_1781_);
v___x_1792_ = lean_apply_2(v_term_1781_, v_k_1790_, v_v_1791_);
v_fst_1793_ = lean_ctor_get(v___x_1792_, 0);
v_snd_1794_ = lean_ctor_get(v___x_1792_, 1);
v_isSharedCheck_1813_ = !lean_is_exclusive(v___x_1792_);
if (v_isSharedCheck_1813_ == 0)
{
v___x_1796_ = v___x_1792_;
v_isShared_1797_ = v_isSharedCheck_1813_;
goto v_resetjp_1795_;
}
else
{
lean_inc(v_snd_1794_);
lean_inc(v_fst_1793_);
lean_dec(v___x_1792_);
v___x_1796_ = lean_box(0);
v_isShared_1797_ = v_isSharedCheck_1813_;
goto v_resetjp_1795_;
}
v_resetjp_1795_:
{
lean_object* v___x_1798_; lean_object* v_fst_1799_; lean_object* v_snd_1800_; lean_object* v___x_1802_; uint8_t v_isShared_1803_; uint8_t v_isSharedCheck_1812_; 
lean_inc_ref(v_mod_1780_);
v___x_1798_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly_go(v_mod_1780_, v_term_1781_, v_p_1786_);
v_fst_1799_ = lean_ctor_get(v___x_1798_, 0);
v_snd_1800_ = lean_ctor_get(v___x_1798_, 1);
v_isSharedCheck_1812_ = !lean_is_exclusive(v___x_1798_);
if (v_isSharedCheck_1812_ == 0)
{
v___x_1802_ = v___x_1798_;
v_isShared_1803_ = v_isSharedCheck_1812_;
goto v_resetjp_1801_;
}
else
{
lean_inc(v_snd_1800_);
lean_inc(v_fst_1799_);
lean_dec(v___x_1798_);
v___x_1802_ = lean_box(0);
v_isShared_1803_ = v_isSharedCheck_1812_;
goto v_resetjp_1801_;
}
v_resetjp_1801_:
{
lean_object* v_addFn_1804_; lean_object* v___x_1806_; 
v_addFn_1804_ = lean_ctor_get(v_mod_1780_, 4);
lean_inc_ref(v_addFn_1804_);
lean_dec_ref(v_mod_1780_);
if (v_isShared_1797_ == 0)
{
lean_ctor_set_tag(v___x_1796_, 2);
lean_ctor_set(v___x_1796_, 1, v_fst_1799_);
v___x_1806_ = v___x_1796_;
goto v_reusejp_1805_;
}
else
{
lean_object* v_reuseFailAlloc_1811_; 
v_reuseFailAlloc_1811_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1811_, 0, v_fst_1793_);
lean_ctor_set(v_reuseFailAlloc_1811_, 1, v_fst_1799_);
v___x_1806_ = v_reuseFailAlloc_1811_;
goto v_reusejp_1805_;
}
v_reusejp_1805_:
{
lean_object* v___x_1807_; lean_object* v___x_1809_; 
v___x_1807_ = l_Lean_mkAppB(v_addFn_1804_, v_snd_1794_, v_snd_1800_);
if (v_isShared_1803_ == 0)
{
lean_ctor_set(v___x_1802_, 1, v___x_1807_);
lean_ctor_set(v___x_1802_, 0, v___x_1806_);
v___x_1809_ = v___x_1802_;
goto v_reusejp_1808_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v___x_1806_);
lean_ctor_set(v_reuseFailAlloc_1810_, 1, v___x_1807_);
v___x_1809_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1808_;
}
v_reusejp_1808_:
{
return v___x_1809_;
}
}
}
}
}
}
else
{
lean_object* v_zeroNum_1783_; lean_object* v___x_1784_; lean_object* v___x_1785_; 
lean_dec_ref(v_term_1781_);
v_zeroNum_1783_ = lean_ctor_get(v_mod_1780_, 6);
lean_inc_ref(v_zeroNum_1783_);
lean_dec_ref(v_mod_1780_);
v___x_1784_ = lean_box(0);
v___x_1785_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1785_, 0, v___x_1784_);
lean_ctor_set(v___x_1785_, 1, v_zeroNum_1783_);
return v___x_1785_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0(lean_object* v_mod_1814_, lean_object* v___x_1815_, lean_object* v_vars_1816_, lean_object* v_one_x3f_1817_, lean_object* v_k_1818_, lean_object* v_x_1819_){
_start:
{
lean_object* v_type_1820_; uint8_t v_integers_1821_; lean_object* v_natSMulFn_1822_; lean_object* v_intSMulFn_x3f_1823_; lean_object* v_a_1824_; lean_object* v___y_1826_; lean_object* v___y_1827_; lean_object* v___y_1828_; lean_object* v___y_1832_; lean_object* v___y_1854_; 
v_type_1820_ = lean_ctor_get(v_mod_1814_, 1);
lean_inc_ref(v_type_1820_);
v_integers_1821_ = lean_ctor_get_uint8(v_mod_1814_, sizeof(void*)*11);
v_natSMulFn_1822_ = lean_ctor_get(v_mod_1814_, 5);
lean_inc_ref(v_natSMulFn_1822_);
v_intSMulFn_x3f_1823_ = lean_ctor_get(v_mod_1814_, 10);
lean_inc(v_intSMulFn_x3f_1823_);
lean_dec_ref(v_mod_1814_);
v_a_1824_ = lean_array_get_borrowed(v___x_1815_, v_vars_1816_, v_x_1819_);
if (v_integers_1821_ == 0)
{
lean_object* v___x_1877_; lean_object* v___x_1878_; lean_object* v___x_1879_; 
v___x_1877_ = lean_nat_abs(v_k_1818_);
lean_inc(v_x_1819_);
v___x_1878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1878_, 0, v_x_1819_);
v___x_1879_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1879_, 0, v___x_1877_);
lean_ctor_set(v___x_1879_, 1, v___x_1878_);
v___y_1854_ = v___x_1879_;
goto v___jp_1853_;
}
else
{
lean_object* v___x_1880_; lean_object* v___x_1881_; 
lean_inc(v_x_1819_);
v___x_1880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1880_, 0, v_x_1819_);
lean_inc(v_k_1818_);
v___x_1881_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_1881_, 0, v_k_1818_);
lean_ctor_set(v___x_1881_, 1, v___x_1880_);
v___y_1854_ = v___x_1881_;
goto v___jp_1853_;
}
v___jp_1825_:
{
lean_object* v___x_1829_; lean_object* v___x_1830_; 
lean_inc(v_a_1824_);
v___x_1829_ = l_Lean_mkAppB(v___y_1827_, v___y_1828_, v_a_1824_);
v___x_1830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1830_, 0, v___y_1826_);
lean_ctor_set(v___x_1830_, 1, v___x_1829_);
return v___x_1830_;
}
v___jp_1831_:
{
lean_object* v___x_1833_; uint8_t v___x_1834_; 
v___x_1833_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg___lam__0___closed__0);
v___x_1834_ = lean_int_dec_eq(v_k_1818_, v___x_1833_);
if (v___x_1834_ == 0)
{
lean_dec(v_x_1819_);
if (!lean_is_scalar(v_intSMulFn_x3f_1823_))
{
lean_object* v_val_1839_; lean_object* v___x_1840_; uint8_t v___x_1841_; 
lean_dec_ref(v_natSMulFn_1822_);
v_val_1839_ = lean_ctor_get(v_intSMulFn_x3f_1823_, 0);
lean_inc(v_val_1839_);
lean_dec_ref_known(v_intSMulFn_x3f_1823_, 1);
v___x_1840_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0);
v___x_1841_ = lean_int_dec_le(v___x_1840_, v_k_1818_);
if (v___x_1841_ == 0)
{
lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; 
v___x_1842_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3);
v___x_1843_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6);
v___x_1844_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9);
v___x_1845_ = lean_int_neg(v_k_1818_);
lean_dec(v_k_1818_);
v___x_1846_ = l_Int_toNat(v___x_1845_);
lean_dec(v___x_1845_);
v___x_1847_ = l_Lean_instToExprInt_mkNat(v___x_1846_);
v___x_1848_ = l_Lean_mkApp3(v___x_1842_, v___x_1843_, v___x_1844_, v___x_1847_);
v___y_1826_ = v___y_1832_;
v___y_1827_ = v_val_1839_;
v___y_1828_ = v___x_1848_;
goto v___jp_1825_;
}
else
{
lean_object* v___x_1849_; lean_object* v___x_1850_; 
v___x_1849_ = l_Int_toNat(v_k_1818_);
lean_dec(v_k_1818_);
v___x_1850_ = l_Lean_instToExprInt_mkNat(v___x_1849_);
v___y_1826_ = v___y_1832_;
v___y_1827_ = v_val_1839_;
v___y_1828_ = v___x_1850_;
goto v___jp_1825_;
}
}
else
{
lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; 
v___x_1835_ = lean_nat_abs(v_k_1818_);
lean_dec(v_k_1818_);
v___x_1836_ = l_Lean_mkNatLit(v___x_1835_);
lean_inc(v_a_1824_);
v___x_1837_ = l_Lean_mkAppB(v_natSMulFn_1822_, v___x_1836_, v_a_1824_);
v___x_1838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1838_, 0, v___y_1832_);
lean_ctor_set(v___x_1838_, 1, v___x_1837_);
return v___x_1838_;
}
}
else
{
lean_object* v___x_1851_; lean_object* v___x_1852_; 
lean_dec(v___y_1832_);
lean_dec(v_intSMulFn_x3f_1823_);
lean_dec_ref(v_natSMulFn_1822_);
lean_dec(v_k_1818_);
v___x_1851_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1851_, 0, v_x_1819_);
lean_inc(v_a_1824_);
v___x_1852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1852_, 0, v___x_1851_);
lean_ctor_set(v___x_1852_, 1, v_a_1824_);
return v___x_1852_;
}
}
v___jp_1853_:
{
if (!lean_is_scalar(v_one_x3f_1817_))
{
lean_object* v_val_1855_; size_t v___x_1856_; size_t v___x_1857_; uint8_t v___x_1858_; 
v_val_1855_ = lean_ctor_get(v_one_x3f_1817_, 0);
v___x_1856_ = lean_ptr_addr(v_val_1855_);
v___x_1857_ = lean_ptr_addr(v_a_1824_);
v___x_1858_ = lean_usize_dec_eq(v___x_1856_, v___x_1857_);
if (v___x_1858_ == 0)
{
lean_dec_ref(v_type_1820_);
v___y_1832_ = v___y_1854_;
goto v___jp_1831_;
}
else
{
lean_object* v___x_1859_; uint8_t v___x_1860_; 
lean_dec(v_intSMulFn_x3f_1823_);
lean_dec_ref(v_natSMulFn_1822_);
lean_dec(v_x_1819_);
v___x_1859_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_1860_ = l_Lean_Expr_isConstOf(v_type_1820_, v___x_1859_);
lean_dec_ref(v_type_1820_);
if (v___x_1860_ == 0)
{
lean_object* v___x_1861_; uint8_t v___x_1862_; 
v___x_1861_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__0);
v___x_1862_ = lean_int_dec_le(v___x_1861_, v_k_1818_);
if (v___x_1862_ == 0)
{
lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___x_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; 
v___x_1863_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__3);
v___x_1864_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__6);
v___x_1865_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__9);
v___x_1866_ = lean_int_neg(v_k_1818_);
lean_dec(v_k_1818_);
v___x_1867_ = l_Int_toNat(v___x_1866_);
lean_dec(v___x_1866_);
v___x_1868_ = l_Lean_instToExprInt_mkNat(v___x_1867_);
v___x_1869_ = l_Lean_mkApp3(v___x_1863_, v___x_1864_, v___x_1865_, v___x_1868_);
v___x_1870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1870_, 0, v___y_1854_);
lean_ctor_set(v___x_1870_, 1, v___x_1869_);
return v___x_1870_;
}
else
{
lean_object* v___x_1871_; lean_object* v___x_1872_; lean_object* v___x_1873_; 
v___x_1871_ = l_Int_toNat(v_k_1818_);
lean_dec(v_k_1818_);
v___x_1872_ = l_Lean_instToExprInt_mkNat(v___x_1871_);
v___x_1873_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1873_, 0, v___y_1854_);
lean_ctor_set(v___x_1873_, 1, v___x_1872_);
return v___x_1873_;
}
}
else
{
lean_object* v___x_1874_; lean_object* v___x_1875_; lean_object* v___x_1876_; 
v___x_1874_ = lean_nat_abs(v_k_1818_);
lean_dec(v_k_1818_);
v___x_1875_ = l_Lean_mkNatLit(v___x_1874_);
v___x_1876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1876_, 0, v___y_1854_);
lean_ctor_set(v___x_1876_, 1, v___x_1875_);
return v___x_1876_;
}
}
}
else
{
lean_dec_ref(v_type_1820_);
v___y_1832_ = v___y_1854_;
goto v___jp_1831_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0___boxed(lean_object* v_mod_1882_, lean_object* v___x_1883_, lean_object* v_vars_1884_, lean_object* v_one_x3f_1885_, lean_object* v_k_1886_, lean_object* v_x_1887_){
_start:
{
lean_object* v_res_1888_; 
v_res_1888_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0(v_mod_1882_, v___x_1883_, v_vars_1884_, v_one_x3f_1885_, v_k_1886_, v_x_1887_);
lean_dec(v_one_x3f_1885_);
lean_dec_ref(v_vars_1884_);
lean_dec_ref(v___x_1883_);
return v_res_1888_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly(lean_object* v_mod_1889_, lean_object* v_vars_1890_, lean_object* v_one_x3f_1891_, lean_object* v_p_1892_){
_start:
{
lean_object* v___x_1893_; lean_object* v_term_1894_; lean_object* v___x_1895_; 
v___x_1893_ = l_Lean_instInhabitedExpr;
lean_inc_ref(v_mod_1889_);
v_term_1894_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly___lam__0___boxed), 6, 4);
lean_closure_set(v_term_1894_, 0, v_mod_1889_);
lean_closure_set(v_term_1894_, 1, v___x_1893_);
lean_closure_set(v_term_1894_, 2, v_vars_1890_);
lean_closure_set(v_term_1894_, 3, v_one_x3f_1891_);
v___x_1895_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly_go(v_mod_1889_, v_term_1894_, v_p_1892_);
return v___x_1895_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3(void){
_start:
{
lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; 
v___x_1904_ = lean_box(0);
v___x_1905_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__2));
v___x_1906_ = l_Lean_mkConst(v___x_1905_, v___x_1904_);
return v___x_1906_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6(void){
_start:
{
lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; 
v___x_1914_ = lean_box(0);
v___x_1915_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__5));
v___x_1916_ = l_Lean_mkConst(v___x_1915_, v___x_1914_);
return v___x_1916_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9(void){
_start:
{
lean_object* v___x_1924_; lean_object* v___x_1925_; lean_object* v___x_1926_; 
v___x_1924_ = lean_box(0);
v___x_1925_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__8));
v___x_1926_ = l_Lean_mkConst(v___x_1925_, v___x_1924_);
return v___x_1926_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12(void){
_start:
{
lean_object* v___x_1934_; lean_object* v___x_1935_; lean_object* v___x_1936_; 
v___x_1934_ = lean_box(0);
v___x_1935_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__11));
v___x_1936_ = l_Lean_mkConst(v___x_1935_, v___x_1934_);
return v___x_1936_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14(void){
_start:
{
lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; 
v___x_1943_ = lean_box(0);
v___x_1944_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__13));
v___x_1945_ = l_Lean_mkConst(v___x_1944_, v___x_1943_);
return v___x_1945_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17(void){
_start:
{
lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; 
v___x_1953_ = lean_box(0);
v___x_1954_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__16));
v___x_1955_ = l_Lean_mkConst(v___x_1954_, v___x_1953_);
return v___x_1955_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20(void){
_start:
{
lean_object* v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; 
v___x_1963_ = lean_box(0);
v___x_1964_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__19));
v___x_1965_ = l_Lean_mkConst(v___x_1964_, v___x_1963_);
return v___x_1965_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(lean_object* v_x_1966_){
_start:
{
switch(lean_obj_tag(v_x_1966_))
{
case 0:
{
lean_object* v___x_1967_; 
v___x_1967_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__3);
return v___x_1967_;
}
case 1:
{
lean_object* v_i_1968_; lean_object* v___x_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; 
v_i_1968_ = lean_ctor_get(v_x_1966_, 0);
lean_inc(v_i_1968_);
lean_dec_ref_known(v_x_1966_, 1);
v___x_1969_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__6);
v___x_1970_ = l_Lean_mkRawNatLit(v_i_1968_);
v___x_1971_ = l_Lean_Expr_app___override(v___x_1969_, v___x_1970_);
return v___x_1971_;
}
case 2:
{
lean_object* v_a_1972_; lean_object* v_b_1973_; lean_object* v___x_1974_; lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; 
v_a_1972_ = lean_ctor_get(v_x_1966_, 0);
lean_inc(v_a_1972_);
v_b_1973_ = lean_ctor_get(v_x_1966_, 1);
lean_inc(v_b_1973_);
lean_dec_ref_known(v_x_1966_, 2);
v___x_1974_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__9);
v___x_1975_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_1972_);
v___x_1976_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_b_1973_);
v___x_1977_ = l_Lean_mkAppB(v___x_1974_, v___x_1975_, v___x_1976_);
return v___x_1977_;
}
case 3:
{
lean_object* v_a_1978_; lean_object* v_b_1979_; lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; 
v_a_1978_ = lean_ctor_get(v_x_1966_, 0);
lean_inc(v_a_1978_);
v_b_1979_ = lean_ctor_get(v_x_1966_, 1);
lean_inc(v_b_1979_);
lean_dec_ref_known(v_x_1966_, 2);
v___x_1980_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__12);
v___x_1981_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_1978_);
v___x_1982_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_b_1979_);
v___x_1983_ = l_Lean_mkAppB(v___x_1980_, v___x_1981_, v___x_1982_);
return v___x_1983_;
}
case 4:
{
lean_object* v_a_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; lean_object* v___x_1987_; 
v_a_1984_ = lean_ctor_get(v_x_1966_, 0);
lean_inc(v_a_1984_);
lean_dec_ref_known(v_x_1966_, 1);
v___x_1985_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__14);
v___x_1986_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_1984_);
v___x_1987_ = l_Lean_Expr_app___override(v___x_1985_, v___x_1986_);
return v___x_1987_;
}
case 5:
{
lean_object* v_k_1988_; lean_object* v_a_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; 
v_k_1988_ = lean_ctor_get(v_x_1966_, 0);
lean_inc(v_k_1988_);
v_a_1989_ = lean_ctor_get(v_x_1966_, 1);
lean_inc(v_a_1989_);
lean_dec_ref_known(v_x_1966_, 2);
v___x_1990_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__17);
v___x_1991_ = l_Lean_mkRawNatLit(v_k_1988_);
v___x_1992_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_1989_);
v___x_1993_ = l_Lean_mkAppB(v___x_1990_, v___x_1991_, v___x_1992_);
return v___x_1993_;
}
case 6:
{
lean_object* v_k_1994_; lean_object* v_a_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; lean_object* v___x_1999_; 
v_k_1994_ = lean_ctor_get(v_x_1966_, 0);
lean_inc(v_k_1994_);
v_a_1995_ = lean_ctor_get(v_x_1966_, 1);
lean_inc(v_a_1995_);
lean_dec_ref_known(v_x_1966_, 2);
v___x_1996_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr___closed__20);
v___x_1997_ = l_Lean_Meta_Sym_Arith_mkIntLitK(v_k_1994_);
lean_dec(v_k_1994_);
v___x_1998_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_a_1995_);
v___x_1999_ = l_Lean_mkAppB(v___x_1996_, v___x_1997_, v___x_1998_);
return v___x_1999_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__0(lean_object* v___y_2000_){
_start:
{
lean_inc_ref(v___y_2000_);
return v___y_2000_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__0___boxed(lean_object* v___y_2001_){
_start:
{
lean_object* v_res_2002_; 
v_res_2002_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__0(v___y_2001_);
lean_dec_ref(v___y_2001_);
return v_res_2002_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1(lean_object* v_vars_2003_, lean_object* v_x_2004_){
_start:
{
lean_object* v___x_2005_; 
v___x_2005_ = lean_array_fget_borrowed(v_vars_2003_, v_x_2004_);
lean_inc(v___x_2005_);
return v___x_2005_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1___boxed(lean_object* v_vars_2006_, lean_object* v_x_2007_){
_start:
{
lean_object* v_res_2008_; 
v_res_2008_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1(v_vars_2006_, v_x_2007_);
lean_dec(v_x_2007_);
lean_dec_ref(v_vars_2006_);
return v_res_2008_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate(lean_object* v_mod_2025_, lean_object* v_vars_2026_, lean_object* v_lhs_2027_, lean_object* v_rhs_2028_, lean_object* v_lhsRe_2029_, lean_object* v_rhsRe_2030_, lean_object* v_a_2031_, lean_object* v_a_2032_, lean_object* v_a_2033_, lean_object* v_a_2034_){
_start:
{
lean_object* v___y_2037_; lean_object* v___y_2038_; lean_object* v_ctx_2057_; lean_object* v___x_2061_; lean_object* v___x_2062_; uint8_t v___x_2063_; 
v___x_2061_ = lean_unsigned_to_nat(0u);
v___x_2062_ = lean_array_get_size(v_vars_2026_);
v___x_2063_ = lean_nat_dec_lt(v___x_2061_, v___x_2062_);
if (v___x_2063_ == 0)
{
lean_object* v_type_2064_; lean_object* v_zeroNum_2065_; lean_object* v___f_2066_; lean_object* v___x_2067_; lean_object* v___y_2068_; uint8_t v___y_2069_; 
lean_dec_ref(v_vars_2026_);
v_type_2064_ = lean_ctor_get(v_mod_2025_, 1);
v_zeroNum_2065_ = lean_ctor_get(v_mod_2025_, 6);
v___f_2066_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__6));
lean_inc_ref(v_zeroNum_2065_);
v___x_2067_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2067_, 0, v_zeroNum_2065_);
lean_inc_ref(v_type_2064_);
{
struct lean_results_1 _res = l_Lean_RArray_toExpr___redArg(v_type_2064_, v___f_2066_, v___x_2067_, v_a_2031_, v_a_2032_, v_a_2033_, v_a_2034_);
v___y_2068_ = _res.v0;
v___y_2069_ = _res.v1;
}
if (v___y_2069_ == 0)
{
v_ctx_2057_ = v___y_2068_;
goto v___jp_2056_;
}
else
{
lean_dec(v_rhsRe_2030_);
lean_dec(v_lhsRe_2029_);
lean_dec_ref(v_rhs_2028_);
lean_dec_ref(v_lhs_2027_);
lean_dec_ref(v_mod_2025_);
struct lean_results_1 _res = {v___y_2068_, v___y_2069_};
return _res;
}
}
else
{
lean_object* v_type_2070_; lean_object* v___f_2071_; lean_object* v___f_2072_; lean_object* v___x_2073_; lean_object* v___y_2074_; uint8_t v___y_2075_; 
v_type_2070_ = lean_ctor_get(v_mod_2025_, 1);
v___f_2071_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___lam__1___boxed), 2, 1);
lean_closure_set(v___f_2071_, 0, v_vars_2026_);
v___f_2072_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__6));
v___x_2073_ = l_Lean_RArray_ofFn___redArg(v___x_2062_, v___f_2071_);
lean_inc_ref(v_type_2070_);
{
struct lean_results_1 _res = l_Lean_RArray_toExpr___redArg(v_type_2070_, v___f_2072_, v___x_2073_, v_a_2031_, v_a_2032_, v_a_2033_, v_a_2034_);
v___y_2074_ = _res.v0;
v___y_2075_ = _res.v1;
}
if (v___y_2075_ == 0)
{
v_ctx_2057_ = v___y_2074_;
goto v___jp_2056_;
}
else
{
lean_dec(v_rhsRe_2030_);
lean_dec(v_lhsRe_2029_);
lean_dec_ref(v_rhs_2028_);
lean_dec_ref(v_lhs_2027_);
lean_dec_ref(v_mod_2025_);
struct lean_results_1 _res = {v___y_2074_, v___y_2075_};
return _res;
}
}
v___jp_2036_:
{
lean_object* v_type_2039_; lean_object* v_u_2040_; lean_object* v_inst_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v_h_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; uint8_t v_tag_2055_; 
v_type_2039_ = lean_ctor_get(v_mod_2025_, 1);
lean_inc_ref_n(v_type_2039_, 2);
v_u_2040_ = lean_ctor_get(v_mod_2025_, 2);
lean_inc_n(v_u_2040_, 2);
v_inst_2041_ = lean_ctor_get(v_mod_2025_, 3);
lean_inc_ref(v_inst_2041_);
lean_dec_ref(v_mod_2025_);
v___x_2042_ = lean_box(0);
v___x_2043_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2043_, 0, v_u_2040_);
lean_ctor_set(v___x_2043_, 1, v___x_2042_);
lean_inc(v___y_2038_);
v___x_2044_ = l_Lean_mkConst(v___y_2038_, v___x_2043_);
v___x_2045_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_lhsRe_2029_);
v___x_2046_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_ofLinExpr(v_rhsRe_2030_);
v___x_2047_ = l_Lean_eagerReflBoolTrue;
v_h_2048_ = l_Lean_mkApp6(v___x_2044_, v_type_2039_, v_inst_2041_, v___y_2037_, v___x_2045_, v___x_2046_, v___x_2047_);
v___x_2049_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__1));
v___x_2050_ = l_Lean_Level_succ___override(v_u_2040_);
v___x_2051_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2051_, 0, v___x_2050_);
lean_ctor_set(v___x_2051_, 1, v___x_2042_);
v___x_2052_ = l_Lean_mkConst(v___x_2049_, v___x_2051_);
v___x_2053_ = l_Lean_mkApp3(v___x_2052_, v_type_2039_, v_lhs_2027_, v_rhs_2028_);
v___x_2054_ = l_Lean_Meta_mkExpectedPropHint(v_h_2048_, v___x_2053_);
v_tag_2055_ = 0;
struct lean_results_1 _res = {v___x_2054_, v_tag_2055_};
return _res;
}
v___jp_2056_:
{
uint8_t v_integers_2058_; 
v_integers_2058_ = lean_ctor_get_uint8(v_mod_2025_, sizeof(void*)*11);
if (v_integers_2058_ == 0)
{
lean_object* v___x_2059_; 
v___x_2059_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__3));
v___y_2037_ = v_ctx_2057_;
v___y_2038_ = v___x_2059_;
goto v___jp_2036_;
}
else
{
lean_object* v___x_2060_; 
v___x_2060_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__5));
v___y_2037_ = v_ctx_2057_;
v___y_2038_ = v___x_2060_;
goto v___jp_2036_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___boxed(lean_object* v_mod_2076_, lean_object* v_vars_2077_, lean_object* v_lhs_2078_, lean_object* v_rhs_2079_, lean_object* v_lhsRe_2080_, lean_object* v_rhsRe_2081_, lean_object* v_a_2082_, lean_object* v_a_2083_, lean_object* v_a_2084_, lean_object* v_a_2085_, lean_object* v_a_2086_){
_start:
{
lean_object* v_res_2087_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate(v_mod_2076_, v_vars_2077_, v_lhs_2078_, v_rhs_2079_, v_lhsRe_2080_, v_rhsRe_2081_, v_a_2082_, v_a_2083_, v_a_2084_, v_a_2085_);
v_res_2087_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2087_, 0, _res.v0);
}
lean_dec(v_a_2085_);
lean_dec_ref(v_a_2084_);
lean_dec(v_a_2083_);
lean_dec_ref(v_a_2082_);
return v_res_2087_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__0(lean_object* v_x1_2088_, lean_object* v_x2_2089_, lean_object* v_x3_2090_){
_start:
{
lean_object* v___x_2091_; 
v___x_2091_ = lean_array_push(v_x1_2088_, v_x2_2089_);
return v___x_2091_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1(lean_object* v___x_2092_, lean_object* v_vars_2093_, lean_object* v_i_2094_, lean_object* v_j_2095_){
_start:
{
lean_object* v___x_2096_; lean_object* v___x_2097_; uint8_t v___x_2098_; 
v___x_2096_ = lean_array_get_borrowed(v___x_2092_, v_vars_2093_, v_j_2095_);
v___x_2097_ = lean_array_get_borrowed(v___x_2092_, v_vars_2093_, v_i_2094_);
v___x_2098_ = lean_expr_lt(v___x_2096_, v___x_2097_);
return v___x_2098_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1___boxed(lean_object* v___x_2099_, lean_object* v_vars_2100_, lean_object* v_i_2101_, lean_object* v_j_2102_){
_start:
{
uint8_t v_res_2103_; lean_object* v_r_2104_; 
v_res_2103_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1(v___x_2099_, v_vars_2100_, v_i_2101_, v_j_2102_);
lean_dec(v_j_2102_);
lean_dec(v_i_2101_);
lean_dec_ref(v_vars_2100_);
lean_dec_ref(v___x_2099_);
v_r_2104_ = lean_box(v_res_2103_);
return v_r_2104_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2(lean_object* v___x_2105_, lean_object* v_vars_2106_, lean_object* v_x_2107_){
_start:
{
lean_object* v___x_2108_; 
v___x_2108_ = lean_array_get_borrowed(v___x_2105_, v_vars_2106_, v_x_2107_);
lean_inc(v___x_2108_);
return v___x_2108_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2___boxed(lean_object* v___x_2109_, lean_object* v_vars_2110_, lean_object* v_x_2111_){
_start:
{
lean_object* v_res_2112_; 
v_res_2112_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2(v___x_2109_, v_vars_2110_, v_x_2111_);
lean_dec(v_x_2111_);
lean_dec_ref(v_vars_2110_);
lean_dec_ref(v___x_2109_);
return v_res_2112_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__3(lean_object* v___x_2113_, lean_object* v___f_2114_, lean_object* v_acc_2115_, lean_object* v_l_2116_){
_start:
{
lean_object* v___x_2117_; 
v___x_2117_ = l_Std_DHashMap_Internal_AssocList_foldlM___redArg(v___x_2113_, v___f_2114_, v_acc_2115_, v_l_2116_);
return v___x_2117_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0(void){
_start:
{
lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; 
v___x_2118_ = lean_box(0);
v___x_2119_ = lean_unsigned_to_nat(16u);
v___x_2120_ = lean_mk_array(v___x_2119_, v___x_2118_);
return v___x_2120_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1(void){
_start:
{
lean_object* v___x_2121_; lean_object* v___x_2122_; lean_object* v___x_2123_; 
v___x_2121_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__0);
v___x_2122_ = lean_unsigned_to_nat(0u);
v___x_2123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2123_, 0, v___x_2122_);
lean_ctor_set(v___x_2123_, 1, v___x_2121_);
return v___x_2123_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4(lean_object* v_re_2143_, lean_object* v___x_2144_, lean_object* v_toPure_2145_, lean_object* v___f_2146_, lean_object* v_____x_2147_){
_start:
{
lean_object* v_fst_2148_; lean_object* v_snd_2149_; lean_object* v___x_2151_; uint8_t v_isShared_2152_; uint8_t v_isSharedCheck_2212_; 
v_fst_2148_ = lean_ctor_get(v_____x_2147_, 0);
v_snd_2149_ = lean_ctor_get(v_____x_2147_, 1);
v_isSharedCheck_2212_ = !lean_is_exclusive(v_____x_2147_);
if (v_isSharedCheck_2212_ == 0)
{
v___x_2151_ = v_____x_2147_;
v_isShared_2152_ = v_isSharedCheck_2212_;
goto v_resetjp_2150_;
}
else
{
lean_inc(v_snd_2149_);
lean_inc(v_fst_2148_);
lean_dec(v_____x_2147_);
v___x_2151_ = lean_box(0);
v_isShared_2152_ = v_isSharedCheck_2212_;
goto v_resetjp_2150_;
}
v_resetjp_2150_:
{
lean_object* v_vars_2153_; lean_object* v___x_2154_; lean_object* v___x_2155_; lean_object* v___x_2156_; lean_object* v_size_2157_; lean_object* v_buckets_2158_; lean_object* v___x_2160_; uint8_t v_isShared_2161_; uint8_t v_isSharedCheck_2211_; 
v_vars_2153_ = lean_ctor_get(v_fst_2148_, 0);
lean_inc_ref(v_vars_2153_);
lean_dec(v_fst_2148_);
v___x_2154_ = lean_unsigned_to_nat(0u);
v___x_2155_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__1);
v___x_2156_ = l_Lean_Grind_Linarith_Expr_collectVars(v_re_2143_, v___x_2155_);
v_size_2157_ = lean_ctor_get(v___x_2156_, 0);
v_buckets_2158_ = lean_ctor_get(v___x_2156_, 1);
v_isSharedCheck_2211_ = !lean_is_exclusive(v___x_2156_);
if (v_isSharedCheck_2211_ == 0)
{
v___x_2160_ = v___x_2156_;
v_isShared_2161_ = v_isSharedCheck_2211_;
goto v_resetjp_2159_;
}
else
{
lean_inc(v_buckets_2158_);
lean_inc(v_size_2157_);
lean_dec(v___x_2156_);
v___x_2160_ = lean_box(0);
v_isShared_2161_ = v_isSharedCheck_2211_;
goto v_resetjp_2159_;
}
v_resetjp_2159_:
{
lean_object* v___f_2162_; lean_object* v___f_2163_; lean_object* v___y_2165_; lean_object* v___y_2179_; lean_object* v___y_2180_; lean_object* v___y_2181_; lean_object* v___y_2182_; lean_object* v___y_2191_; lean_object* v___y_2192_; lean_object* v___y_2193_; lean_object* v___y_2194_; lean_object* v___y_2197_; lean_object* v___x_2203_; lean_object* v___x_2204_; lean_object* v___x_2205_; uint8_t v___x_2206_; 
lean_inc_ref(v_vars_2153_);
lean_inc_ref(v___x_2144_);
v___f_2162_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__1___boxed), 4, 2);
lean_closure_set(v___f_2162_, 0, v___x_2144_);
lean_closure_set(v___f_2162_, 1, v_vars_2153_);
v___f_2163_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_2163_, 0, v___x_2144_);
lean_closure_set(v___f_2163_, 1, v_vars_2153_);
v___x_2203_ = lean_mk_empty_array_with_capacity(v_size_2157_);
lean_dec(v_size_2157_);
v___x_2204_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__11));
v___x_2205_ = lean_array_get_size(v_buckets_2158_);
v___x_2206_ = lean_nat_dec_lt(v___x_2154_, v___x_2205_);
if (v___x_2206_ == 0)
{
lean_dec_ref(v_buckets_2158_);
lean_dec_ref(v___f_2146_);
v___y_2197_ = v___x_2203_;
goto v___jp_2196_;
}
else
{
lean_object* v___f_2207_; size_t v___x_2208_; size_t v___x_2209_; lean_object* v___x_2210_; 
v___f_2207_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__3), 4, 2);
lean_closure_set(v___f_2207_, 0, v___x_2204_);
lean_closure_set(v___f_2207_, 1, v___f_2146_);
v___x_2208_ = ((size_t)0ULL);
v___x_2209_ = lean_usize_of_nat(v___x_2205_);
v___x_2210_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_2204_, v___f_2207_, v_buckets_2158_, v___x_2208_, v___x_2209_, v___x_2203_);
v___y_2197_ = v___x_2210_;
goto v___jp_2196_;
}
v___jp_2164_:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; size_t v_sz_2168_; size_t v___x_2169_; lean_object* v___x_2170_; lean_object* v___x_2172_; 
v___x_2166_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4___closed__11));
v___x_2167_ = l_Lean_Meta_Grind_mkVarRename(v___y_2165_);
v_sz_2168_ = lean_array_size(v___y_2165_);
v___x_2169_ = ((size_t)0ULL);
v___x_2170_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_2166_, v___f_2163_, v_sz_2168_, v___x_2169_, v___y_2165_);
if (v_isShared_2152_ == 0)
{
lean_ctor_set(v___x_2151_, 1, v___x_2170_);
lean_ctor_set(v___x_2151_, 0, v___x_2167_);
v___x_2172_ = v___x_2151_;
goto v_reusejp_2171_;
}
else
{
lean_object* v_reuseFailAlloc_2177_; 
v_reuseFailAlloc_2177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2177_, 0, v___x_2167_);
lean_ctor_set(v_reuseFailAlloc_2177_, 1, v___x_2170_);
v___x_2172_ = v_reuseFailAlloc_2177_;
goto v_reusejp_2171_;
}
v_reusejp_2171_:
{
lean_object* v___x_2174_; 
if (v_isShared_2161_ == 0)
{
lean_ctor_set(v___x_2160_, 1, v_snd_2149_);
lean_ctor_set(v___x_2160_, 0, v___x_2172_);
v___x_2174_ = v___x_2160_;
goto v_reusejp_2173_;
}
else
{
lean_object* v_reuseFailAlloc_2176_; 
v_reuseFailAlloc_2176_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2176_, 0, v___x_2172_);
lean_ctor_set(v_reuseFailAlloc_2176_, 1, v_snd_2149_);
v___x_2174_ = v_reuseFailAlloc_2176_;
goto v_reusejp_2173_;
}
v_reusejp_2173_:
{
lean_object* v___x_2175_; 
v___x_2175_ = lean_apply_2(v_toPure_2145_, lean_box(0), v___x_2174_);
return v___x_2175_;
}
}
}
v___jp_2178_:
{
size_t v___x_2183_; lean_object* v___x_2184_; uint8_t v___x_2185_; 
v___x_2183_ = lean_usize_of_nat(v___y_2180_);
v___x_2184_ = lean_usize_to_nat(v___x_2183_);
v___x_2185_ = lean_nat_dec_eq(v___x_2184_, v___y_2180_);
lean_dec(v___x_2184_);
if (v___x_2185_ == 0)
{
lean_object* v___x_2186_; 
v___x_2186_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2162_, v___y_2180_, v___y_2179_, v___y_2181_, v___y_2182_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2182_);
lean_dec(v___y_2180_);
v___y_2165_ = v___x_2186_;
goto v___jp_2164_;
}
else
{
size_t v_lo_2187_; size_t v_hi_2188_; lean_object* v___x_2189_; 
v_lo_2187_ = lean_usize_of_nat(v___y_2181_);
lean_dec(v___y_2181_);
v_hi_2188_ = lean_usize_of_nat(v___y_2182_);
lean_dec(v___y_2182_);
v___x_2189_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort(lean_box(0), v___f_2162_, v___y_2180_, v___y_2179_, v_lo_2187_, v_hi_2188_, v_lo_2187_, v_lo_2187_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2180_);
v___y_2165_ = v___x_2189_;
goto v___jp_2164_;
}
}
v___jp_2190_:
{
uint8_t v___x_2195_; 
v___x_2195_ = lean_nat_dec_le(v___y_2194_, v___y_2191_);
if (v___x_2195_ == 0)
{
lean_dec(v___y_2191_);
lean_inc(v___y_2194_);
v___y_2179_ = v___y_2192_;
v___y_2180_ = v___y_2193_;
v___y_2181_ = v___y_2194_;
v___y_2182_ = v___y_2194_;
goto v___jp_2178_;
}
else
{
v___y_2179_ = v___y_2192_;
v___y_2180_ = v___y_2193_;
v___y_2181_ = v___y_2194_;
v___y_2182_ = v___y_2191_;
goto v___jp_2178_;
}
}
v___jp_2196_:
{
lean_object* v___x_2198_; uint8_t v___x_2199_; 
v___x_2198_ = lean_array_get_size(v___y_2197_);
v___x_2199_ = lean_nat_dec_eq(v___x_2198_, v___x_2154_);
if (v___x_2199_ == 0)
{
lean_object* v___x_2200_; lean_object* v___x_2201_; uint8_t v___x_2202_; 
v___x_2200_ = lean_unsigned_to_nat(1u);
v___x_2201_ = lean_nat_sub(v___x_2198_, v___x_2200_);
v___x_2202_ = lean_nat_dec_le(v___x_2154_, v___x_2201_);
if (v___x_2202_ == 0)
{
lean_inc(v___x_2201_);
v___y_2191_ = v___x_2201_;
v___y_2192_ = v___y_2197_;
v___y_2193_ = v___x_2198_;
v___y_2194_ = v___x_2201_;
goto v___jp_2190_;
}
else
{
v___y_2191_ = v___x_2201_;
v___y_2192_ = v___y_2197_;
v___y_2193_ = v___x_2198_;
v___y_2194_ = v___x_2154_;
goto v___jp_2190_;
}
}
else
{
lean_dec_ref(v___f_2162_);
v___y_2165_ = v___y_2197_;
goto v___jp_2164_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(lean_object* v_inst_2214_, lean_object* v_re_2215_, lean_object* v_a_2216_){
_start:
{
lean_object* v_toApplicative_2217_; lean_object* v_toBind_2218_; lean_object* v___x_2220_; uint8_t v_isShared_2221_; uint8_t v_isSharedCheck_2231_; 
v_toApplicative_2217_ = lean_ctor_get(v_inst_2214_, 0);
v_toBind_2218_ = lean_ctor_get(v_inst_2214_, 1);
v_isSharedCheck_2231_ = !lean_is_exclusive(v_inst_2214_);
if (v_isSharedCheck_2231_ == 0)
{
v___x_2220_ = v_inst_2214_;
v_isShared_2221_ = v_isSharedCheck_2231_;
goto v_resetjp_2219_;
}
else
{
lean_inc(v_toBind_2218_);
lean_inc(v_toApplicative_2217_);
lean_dec(v_inst_2214_);
v___x_2220_ = lean_box(0);
v_isShared_2221_ = v_isSharedCheck_2231_;
goto v_resetjp_2219_;
}
v_resetjp_2219_:
{
lean_object* v_toPure_2222_; lean_object* v___f_2223_; lean_object* v___x_2224_; lean_object* v___f_2225_; lean_object* v___x_2227_; 
v_toPure_2222_ = lean_ctor_get(v_toApplicative_2217_, 1);
lean_inc_n(v_toPure_2222_, 2);
lean_dec_ref(v_toApplicative_2217_);
v___f_2223_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___closed__0));
v___x_2224_ = l_Lean_instInhabitedExpr;
v___f_2225_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg___lam__4), 5, 4);
lean_closure_set(v___f_2225_, 0, v_re_2215_);
lean_closure_set(v___f_2225_, 1, v___x_2224_);
lean_closure_set(v___f_2225_, 2, v_toPure_2222_);
lean_closure_set(v___f_2225_, 3, v___f_2223_);
lean_inc_ref(v_a_2216_);
if (v_isShared_2221_ == 0)
{
lean_ctor_set(v___x_2220_, 1, v_a_2216_);
lean_ctor_set(v___x_2220_, 0, v_a_2216_);
v___x_2227_ = v___x_2220_;
goto v_reusejp_2226_;
}
else
{
lean_object* v_reuseFailAlloc_2230_; 
v_reuseFailAlloc_2230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2230_, 0, v_a_2216_);
lean_ctor_set(v_reuseFailAlloc_2230_, 1, v_a_2216_);
v___x_2227_ = v_reuseFailAlloc_2230_;
goto v_reusejp_2226_;
}
v_reusejp_2226_:
{
lean_object* v___x_2228_; lean_object* v___x_2229_; 
v___x_2228_ = lean_apply_2(v_toPure_2222_, lean_box(0), v___x_2227_);
v___x_2229_ = lean_apply_4(v_toBind_2218_, lean_box(0), lean_box(0), v___x_2228_, v___f_2225_);
return v___x_2229_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars(lean_object* v_m_2232_, lean_object* v_inst_2233_, lean_object* v_re_2234_, lean_object* v_a_2235_, lean_object* v_a_2236_){
_start:
{
lean_object* v___x_2237_; 
v___x_2237_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(v_inst_2233_, v_re_2234_, v_a_2236_);
return v___x_2237_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___boxed(lean_object* v_m_2238_, lean_object* v_inst_2239_, lean_object* v_re_2240_, lean_object* v_a_2241_, lean_object* v_a_2242_){
_start:
{
lean_object* v_res_2243_; 
v_res_2243_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars(v_m_2238_, v_inst_2239_, v_re_2240_, v_a_2241_, v_a_2242_);
lean_dec_ref(v_a_2241_);
return v_res_2243_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(lean_object* v_a_2244_, lean_object* v_x_2245_){
_start:
{
if (!lean_is_scalar(v_x_2245_))
{
lean_object* v_key_2247_; lean_object* v_value_2248_; lean_object* v_tail_2249_; uint8_t v___x_2250_; 
v_key_2247_ = lean_ctor_get(v_x_2245_, 0);
v_value_2248_ = lean_ctor_get(v_x_2245_, 1);
v_tail_2249_ = lean_ctor_get(v_x_2245_, 2);
v___x_2250_ = lean_nat_dec_eq(v_key_2247_, v_a_2244_);
if (v___x_2250_ == 0)
{
v_x_2245_ = v_tail_2249_;
goto _start;
}
else
{
lean_object* v___x_2252_; 
lean_inc(v_value_2248_);
v___x_2252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2252_, 0, v_value_2248_);
return v___x_2252_;
}
}
else
{
lean_object* v___x_2246_; 
v___x_2246_ = lean_box(0);
return v___x_2246_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg___boxed(lean_object* v_a_2253_, lean_object* v_x_2254_){
_start:
{
lean_object* v_res_2255_; 
v_res_2255_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(v_a_2253_, v_x_2254_);
lean_dec(v_x_2254_);
lean_dec(v_a_2253_);
return v_res_2255_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(lean_object* v_m_2256_, lean_object* v_a_2257_){
_start:
{
lean_object* v_buckets_2258_; lean_object* v___x_2259_; uint64_t v___x_2260_; uint64_t v___x_2261_; uint64_t v___x_2262_; uint64_t v_fold_2263_; uint64_t v___x_2264_; uint64_t v___x_2265_; uint64_t v___x_2266_; size_t v___x_2267_; size_t v___x_2268_; size_t v___x_2269_; size_t v___x_2270_; size_t v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; 
v_buckets_2258_ = lean_ctor_get(v_m_2256_, 1);
v___x_2259_ = lean_array_get_size(v_buckets_2258_);
v___x_2260_ = lean_uint64_of_nat(v_a_2257_);
v___x_2261_ = 32ULL;
v___x_2262_ = lean_uint64_shift_right(v___x_2260_, v___x_2261_);
v_fold_2263_ = lean_uint64_xor(v___x_2260_, v___x_2262_);
v___x_2264_ = 16ULL;
v___x_2265_ = lean_uint64_shift_right(v_fold_2263_, v___x_2264_);
v___x_2266_ = lean_uint64_xor(v_fold_2263_, v___x_2265_);
v___x_2267_ = lean_uint64_to_usize(v___x_2266_);
v___x_2268_ = lean_usize_of_nat(v___x_2259_);
v___x_2269_ = ((size_t)1ULL);
v___x_2270_ = lean_usize_sub(v___x_2268_, v___x_2269_);
v___x_2271_ = lean_usize_land(v___x_2267_, v___x_2270_);
v___x_2272_ = lean_array_uget_borrowed(v_buckets_2258_, v___x_2271_);
v___x_2273_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(v_a_2257_, v___x_2272_);
return v___x_2273_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg___boxed(lean_object* v_m_2274_, lean_object* v_a_2275_){
_start:
{
lean_object* v_res_2276_; 
v_res_2276_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(v_m_2274_, v_a_2275_);
lean_dec(v_a_2275_);
lean_dec_ref(v_m_2274_);
return v_res_2276_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms(lean_object* v_f_2277_, lean_object* v_a_2278_, lean_object* v_a_2279_){
_start:
{
if (!lean_is_scalar(v_a_2278_))
{
lean_object* v_k_2280_; lean_object* v_v_2281_; lean_object* v_p_2282_; lean_object* v___y_2284_; lean_object* v___x_2288_; 
v_k_2280_ = lean_ctor_get(v_a_2278_, 0);
v_v_2281_ = lean_ctor_get(v_a_2278_, 1);
v_p_2282_ = lean_ctor_get(v_a_2278_, 2);
v___x_2288_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(v_f_2277_, v_v_2281_);
if (!lean_is_scalar(v___x_2288_))
{
lean_object* v_val_2290_; 
v_val_2290_ = lean_ctor_get(v___x_2288_, 0);
lean_inc(v_val_2290_);
lean_dec_ref_known(v___x_2288_, 1);
v___y_2284_ = v_val_2290_;
goto v___jp_2283_;
}
else
{
lean_object* v___x_2289_; 
v___x_2289_ = lean_unsigned_to_nat(0u);
v___y_2284_ = v___x_2289_;
goto v___jp_2283_;
}
v___jp_2283_:
{
lean_object* v___x_2285_; lean_object* v___x_2286_; 
lean_inc(v_k_2280_);
v___x_2285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2285_, 0, v_k_2280_);
lean_ctor_set(v___x_2285_, 1, v___y_2284_);
v___x_2286_ = lean_array_push(v_a_2279_, v___x_2285_);
v_a_2278_ = v_p_2282_;
v_a_2279_ = v___x_2286_;
goto _start;
}
}
else
{
return v_a_2279_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms___boxed(lean_object* v_f_2291_, lean_object* v_a_2292_, lean_object* v_a_2293_){
_start:
{
lean_object* v_res_2294_; 
v_res_2294_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms(v_f_2291_, v_a_2292_, v_a_2293_);
lean_dec(v_a_2292_);
lean_dec_ref(v_f_2291_);
return v_res_2294_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0(lean_object* v_00_u03b2_2295_, lean_object* v_m_2296_, lean_object* v_a_2297_){
_start:
{
lean_object* v___x_2298_; 
v___x_2298_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___redArg(v_m_2296_, v_a_2297_);
return v___x_2298_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0___boxed(lean_object* v_00_u03b2_2299_, lean_object* v_m_2300_, lean_object* v_a_2301_){
_start:
{
lean_object* v_res_2302_; 
v_res_2302_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0(v_00_u03b2_2299_, v_m_2300_, v_a_2301_);
lean_dec(v_a_2301_);
lean_dec_ref(v_m_2300_);
return v_res_2302_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0(lean_object* v_00_u03b2_2303_, lean_object* v_a_2304_, lean_object* v_x_2305_){
_start:
{
lean_object* v___x_2306_; 
v___x_2306_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___redArg(v_a_2304_, v_x_2305_);
return v___x_2306_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0___boxed(lean_object* v_00_u03b2_2307_, lean_object* v_a_2308_, lean_object* v_x_2309_){
_start:
{
lean_object* v_res_2310_; 
v_res_2310_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms_spec__0_spec__0(v_00_u03b2_2307_, v_a_2308_, v_x_2309_);
lean_dec(v_x_2309_);
lean_dec(v_a_2308_);
return v_res_2310_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0(lean_object* v_a_2311_, lean_object* v_b_2312_){
_start:
{
lean_object* v_snd_2313_; lean_object* v_snd_2314_; uint8_t v___x_2315_; 
v_snd_2313_ = lean_ctor_get(v_a_2311_, 1);
v_snd_2314_ = lean_ctor_get(v_b_2312_, 1);
v___x_2315_ = lean_nat_dec_lt(v_snd_2313_, v_snd_2314_);
return v___x_2315_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0___boxed(lean_object* v_a_2316_, lean_object* v_b_2317_){
_start:
{
uint8_t v_res_2318_; lean_object* v_r_2319_; 
v_res_2318_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0(v_a_2316_, v_b_2317_);
lean_dec_ref(v_b_2317_);
lean_dec_ref(v_a_2316_);
v_r_2319_ = lean_box(v_res_2318_);
return v_r_2319_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0(lean_object* v_as_2320_, size_t v_i_2321_, size_t v_stop_2322_, lean_object* v_b_2323_){
_start:
{
uint8_t v___x_2324_; 
v___x_2324_ = lean_usize_dec_eq(v_i_2321_, v_stop_2322_);
if (v___x_2324_ == 0)
{
lean_object* v___x_2325_; lean_object* v_fst_2326_; lean_object* v_snd_2327_; lean_object* v___x_2328_; size_t v___x_2329_; size_t v___x_2330_; 
v___x_2325_ = lean_array_uget_borrowed(v_as_2320_, v_i_2321_);
v_fst_2326_ = lean_ctor_get(v___x_2325_, 0);
v_snd_2327_ = lean_ctor_get(v___x_2325_, 1);
lean_inc(v_snd_2327_);
lean_inc(v_fst_2326_);
v___x_2328_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2328_, 0, v_fst_2326_);
lean_ctor_set(v___x_2328_, 1, v_snd_2327_);
lean_ctor_set(v___x_2328_, 2, v_b_2323_);
v___x_2329_ = ((size_t)1ULL);
v___x_2330_ = lean_usize_add(v_i_2321_, v___x_2329_);
v_i_2321_ = v___x_2330_;
v_b_2323_ = v___x_2328_;
goto _start;
}
else
{
return v_b_2323_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0___boxed(lean_object* v_as_2332_, lean_object* v_i_2333_, lean_object* v_stop_2334_, lean_object* v_b_2335_){
_start:
{
size_t v_i_boxed_2336_; size_t v_stop_boxed_2337_; lean_object* v_res_2338_; 
v_i_boxed_2336_ = lean_unbox_usize(v_i_2333_);
lean_dec(v_i_2333_);
v_stop_boxed_2337_ = lean_unbox_usize(v_stop_2334_);
lean_dec(v_stop_2334_);
v_res_2338_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0(v_as_2332_, v_i_boxed_2336_, v_stop_boxed_2337_, v_b_2335_);
lean_dec_ref(v_as_2332_);
return v_res_2338_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(lean_object* v_as_2339_, size_t v_lo_2340_, size_t v_hi_2341_, size_t v_i_2342_, size_t v_k_2343_){
_start:
{
uint8_t v___x_2344_; 
v___x_2344_ = lean_usize_dec_lt(v_k_2343_, v_hi_2341_);
if (v___x_2344_ == 0)
{
uint8_t v___x_2345_; 
v___x_2345_ = lean_usize_dec_eq(v_lo_2340_, v_hi_2341_);
if (v___x_2345_ == 0)
{
lean_object* v_as_2346_; uint8_t v___x_2347_; 
v_as_2346_ = lean_array_uswap(v_as_2339_, v_i_2342_, v_hi_2341_);
v___x_2347_ = lean_usize_dec_le(v_hi_2341_, v_i_2342_);
if (v___x_2347_ == 0)
{
lean_object* v___x_2348_; size_t v___x_2349_; size_t v___x_2350_; 
v___x_2348_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v_as_2346_, v_lo_2340_, v_i_2342_, v_lo_2340_, v_lo_2340_);
v___x_2349_ = ((size_t)1ULL);
v___x_2350_ = lean_usize_add(v_i_2342_, v___x_2349_);
v_as_2339_ = v___x_2348_;
v_lo_2340_ = v___x_2350_;
v_i_2342_ = v___x_2350_;
v_k_2343_ = v___x_2350_;
goto _start;
}
else
{
return v_as_2346_;
}
}
else
{
return v_as_2339_;
}
}
else
{
lean_object* v___y_2353_; uint8_t v___x_2365_; 
v___x_2365_ = lean_usize_dec_eq(v_k_2343_, v_lo_2340_);
if (v___x_2365_ == 0)
{
v___y_2353_ = v_as_2339_;
goto v___jp_2352_;
}
else
{
size_t v___x_2366_; size_t v___x_2367_; size_t v___x_2368_; size_t v_mid_2369_; lean_object* v___y_2371_; lean_object* v___y_2377_; lean_object* v___x_2382_; lean_object* v___x_2383_; uint8_t v___x_2384_; 
v___x_2366_ = lean_usize_sub(v_hi_2341_, v_lo_2340_);
v___x_2367_ = ((size_t)1ULL);
v___x_2368_ = lean_usize_shift_right(v___x_2366_, v___x_2367_);
v_mid_2369_ = lean_usize_add(v_lo_2340_, v___x_2368_);
v___x_2382_ = lean_array_uget_borrowed(v_as_2339_, v_mid_2369_);
v___x_2383_ = lean_array_uget_borrowed(v_as_2339_, v_lo_2340_);
v___x_2384_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0(v___x_2382_, v___x_2383_);
if (v___x_2384_ == 0)
{
v___y_2377_ = v_as_2339_;
goto v___jp_2376_;
}
else
{
lean_object* v___x_2385_; 
v___x_2385_ = lean_array_uswap(v_as_2339_, v_lo_2340_, v_mid_2369_);
v___y_2377_ = v___x_2385_;
goto v___jp_2376_;
}
v___jp_2370_:
{
lean_object* v___x_2372_; lean_object* v___x_2373_; uint8_t v___x_2374_; 
v___x_2372_ = lean_array_uget_borrowed(v___y_2371_, v_mid_2369_);
v___x_2373_ = lean_array_uget_borrowed(v___y_2371_, v_hi_2341_);
v___x_2374_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0(v___x_2372_, v___x_2373_);
if (v___x_2374_ == 0)
{
v___y_2353_ = v___y_2371_;
goto v___jp_2352_;
}
else
{
lean_object* v___x_2375_; 
v___x_2375_ = lean_array_uswap(v___y_2371_, v_mid_2369_, v_hi_2341_);
v___y_2353_ = v___x_2375_;
goto v___jp_2352_;
}
}
v___jp_2376_:
{
lean_object* v___x_2378_; lean_object* v___x_2379_; uint8_t v___x_2380_; 
v___x_2378_ = lean_array_uget_borrowed(v___y_2377_, v_hi_2341_);
v___x_2379_ = lean_array_uget_borrowed(v___y_2377_, v_lo_2340_);
v___x_2380_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0(v___x_2378_, v___x_2379_);
if (v___x_2380_ == 0)
{
v___y_2371_ = v___y_2377_;
goto v___jp_2370_;
}
else
{
lean_object* v___x_2381_; 
v___x_2381_ = lean_array_uswap(v___y_2377_, v_lo_2340_, v_hi_2341_);
v___y_2371_ = v___x_2381_;
goto v___jp_2370_;
}
}
}
v___jp_2352_:
{
lean_object* v___x_2354_; lean_object* v___x_2355_; uint8_t v___x_2356_; 
v___x_2354_ = lean_array_uget_borrowed(v___y_2353_, v_k_2343_);
v___x_2355_ = lean_array_uget_borrowed(v___y_2353_, v_hi_2341_);
v___x_2356_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___lam__0(v___x_2354_, v___x_2355_);
if (v___x_2356_ == 0)
{
size_t v___x_2357_; size_t v___x_2358_; 
v___x_2357_ = ((size_t)1ULL);
v___x_2358_ = lean_usize_add(v_k_2343_, v___x_2357_);
v_as_2339_ = v___y_2353_;
v_k_2343_ = v___x_2358_;
goto _start;
}
else
{
lean_object* v___x_2360_; size_t v___x_2361_; size_t v___x_2362_; size_t v___x_2363_; 
v___x_2360_ = lean_array_uswap(v___y_2353_, v_i_2342_, v_k_2343_);
v___x_2361_ = ((size_t)1ULL);
v___x_2362_ = lean_usize_add(v_i_2342_, v___x_2361_);
v___x_2363_ = lean_usize_add(v_k_2343_, v___x_2361_);
v_as_2339_ = v___x_2360_;
v_i_2342_ = v___x_2362_;
v_k_2343_ = v___x_2363_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg___boxed(lean_object* v_as_2386_, lean_object* v_lo_2387_, lean_object* v_hi_2388_, lean_object* v_i_2389_, lean_object* v_k_2390_){
_start:
{
size_t v_lo_boxed_2391_; size_t v_hi_boxed_2392_; size_t v_i_boxed_2393_; size_t v_k_boxed_2394_; lean_object* v_res_2395_; 
v_lo_boxed_2391_ = lean_unbox_usize(v_lo_2387_);
lean_dec(v_lo_2387_);
v_hi_boxed_2392_ = lean_unbox_usize(v_hi_2388_);
lean_dec(v_hi_2388_);
v_i_boxed_2393_ = lean_unbox_usize(v_i_2389_);
lean_dec(v_i_2389_);
v_k_boxed_2394_ = lean_unbox_usize(v_k_2390_);
lean_dec(v_k_2390_);
v_res_2395_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v_as_2386_, v_lo_boxed_2391_, v_hi_boxed_2392_, v_i_boxed_2393_, v_k_boxed_2394_);
return v_res_2395_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(lean_object* v_p_2399_, lean_object* v_f_2400_){
_start:
{
lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___y_2404_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; uint8_t v___x_2413_; 
v___x_2401_ = lean_box(0);
v___x_2402_ = lean_unsigned_to_nat(0u);
v___x_2410_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___closed__0));
v___x_2411_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_terms(v_f_2400_, v_p_2399_, v___x_2410_);
v___x_2412_ = lean_array_get_size(v___x_2411_);
v___x_2413_ = lean_nat_dec_eq(v___x_2412_, v___x_2402_);
if (v___x_2413_ == 0)
{
lean_object* v___f_2414_; lean_object* v___y_2416_; lean_object* v___y_2417_; lean_object* v___x_2425_; lean_object* v___x_2426_; lean_object* v___y_2428_; uint8_t v___x_2430_; 
v___f_2414_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___closed__1));
v___x_2425_ = lean_unsigned_to_nat(1u);
v___x_2426_ = lean_nat_sub(v___x_2412_, v___x_2425_);
v___x_2430_ = lean_nat_dec_le(v___x_2402_, v___x_2426_);
if (v___x_2430_ == 0)
{
lean_inc(v___x_2426_);
v___y_2428_ = v___x_2426_;
goto v___jp_2427_;
}
else
{
v___y_2428_ = v___x_2402_;
goto v___jp_2427_;
}
v___jp_2415_:
{
size_t v___x_2418_; lean_object* v___x_2419_; uint8_t v___x_2420_; 
v___x_2418_ = lean_usize_of_nat(v___x_2412_);
v___x_2419_ = lean_usize_to_nat(v___x_2418_);
v___x_2420_ = lean_nat_dec_eq(v___x_2419_, v___x_2412_);
lean_dec(v___x_2419_);
if (v___x_2420_ == 0)
{
lean_object* v___x_2421_; 
v___x_2421_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_2414_, v___x_2412_, v___x_2411_, v___y_2416_, v___y_2417_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_2417_);
v___y_2404_ = v___x_2421_;
goto v___jp_2403_;
}
else
{
size_t v_lo_2422_; size_t v_hi_2423_; lean_object* v___x_2424_; 
v_lo_2422_ = lean_usize_of_nat(v___y_2416_);
lean_dec(v___y_2416_);
v_hi_2423_ = lean_usize_of_nat(v___y_2417_);
lean_dec(v___y_2417_);
v___x_2424_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v___x_2411_, v_lo_2422_, v_hi_2423_, v_lo_2422_, v_lo_2422_);
v___y_2404_ = v___x_2424_;
goto v___jp_2403_;
}
}
v___jp_2427_:
{
uint8_t v___x_2429_; 
v___x_2429_ = lean_nat_dec_le(v___y_2428_, v___x_2426_);
if (v___x_2429_ == 0)
{
lean_dec(v___x_2426_);
lean_inc(v___y_2428_);
v___y_2416_ = v___y_2428_;
v___y_2417_ = v___y_2428_;
goto v___jp_2415_;
}
else
{
v___y_2416_ = v___y_2428_;
v___y_2417_ = v___x_2426_;
goto v___jp_2415_;
}
}
}
else
{
v___y_2404_ = v___x_2411_;
goto v___jp_2403_;
}
v___jp_2403_:
{
lean_object* v___x_2405_; uint8_t v___x_2406_; 
v___x_2405_ = lean_array_get_size(v___y_2404_);
v___x_2406_ = lean_nat_dec_lt(v___x_2402_, v___x_2405_);
if (v___x_2406_ == 0)
{
lean_dec_ref(v___y_2404_);
return v___x_2401_;
}
else
{
size_t v___x_2407_; size_t v___x_2408_; lean_object* v___x_2409_; 
v___x_2407_ = ((size_t)0ULL);
v___x_2408_ = lean_usize_of_nat(v___x_2405_);
v___x_2409_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__0(v___y_2404_, v___x_2407_, v___x_2408_, v___x_2401_);
lean_dec_ref(v___y_2404_);
return v___x_2409_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly___boxed(lean_object* v_p_2431_, lean_object* v_f_2432_){
_start:
{
lean_object* v_res_2433_; 
v_res_2433_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_2431_, v_f_2432_);
lean_dec_ref(v_f_2432_);
lean_dec(v_p_2431_);
return v_res_2433_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1(lean_object* v_n_2434_, lean_object* v_as_2435_, size_t v_lo_2436_, size_t v_hi_2437_, size_t v_i_2438_, size_t v_k_2439_, lean_object* v_hli_2440_, lean_object* v_hik_2441_, lean_object* v_hkh_2442_, lean_object* v_hhn_2443_){
_start:
{
lean_object* v___x_2444_; 
v___x_2444_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___redArg(v_as_2435_, v_lo_2436_, v_hi_2437_, v_i_2438_, v_k_2439_);
return v___x_2444_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1___boxed(lean_object* v_n_2445_, lean_object* v_as_2446_, lean_object* v_lo_2447_, lean_object* v_hi_2448_, lean_object* v_i_2449_, lean_object* v_k_2450_, lean_object* v_hli_2451_, lean_object* v_hik_2452_, lean_object* v_hkh_2453_, lean_object* v_hhn_2454_){
_start:
{
size_t v_lo_boxed_2455_; size_t v_hi_boxed_2456_; size_t v_i_boxed_2457_; size_t v_k_boxed_2458_; lean_object* v_res_2459_; 
v_lo_boxed_2455_ = lean_unbox_usize(v_lo_2447_);
lean_dec(v_lo_2447_);
v_hi_boxed_2456_ = lean_unbox_usize(v_hi_2448_);
lean_dec(v_hi_2448_);
v_i_boxed_2457_ = lean_unbox_usize(v_i_2449_);
lean_dec(v_i_2449_);
v_k_boxed_2458_ = lean_unbox_usize(v_k_2450_);
lean_dec(v_k_2450_);
v_res_2459_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly_spec__1(v_n_2445_, v_as_2446_, v_lo_boxed_2455_, v_hi_boxed_2456_, v_i_boxed_2457_, v_k_boxed_2458_, v_hli_2451_, v_hik_2452_, v_hkh_2453_, v_hhn_2454_);
lean_dec(v_n_2445_);
return v_res_2459_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0(lean_object* v_fst_2460_, uint8_t v___x_2461_, uint8_t v___x_2462_, lean_object* v_toPure_2463_, lean_object* v_____x_2464_){
_start:
{
lean_object* v_fst_2465_; lean_object* v_snd_2466_; lean_object* v___x_2468_; uint8_t v_isShared_2469_; uint8_t v_isSharedCheck_2475_; 
v_fst_2465_ = lean_ctor_get(v_____x_2464_, 0);
v_snd_2466_ = lean_ctor_get(v_____x_2464_, 1);
v_isSharedCheck_2475_ = !lean_is_exclusive(v_____x_2464_);
if (v_isSharedCheck_2475_ == 0)
{
v___x_2468_ = v_____x_2464_;
v_isShared_2469_ = v_isSharedCheck_2475_;
goto v_resetjp_2467_;
}
else
{
lean_inc(v_snd_2466_);
lean_inc(v_fst_2465_);
lean_dec(v_____x_2464_);
v___x_2468_ = lean_box(0);
v_isShared_2469_ = v_isSharedCheck_2475_;
goto v_resetjp_2467_;
}
v_resetjp_2467_:
{
lean_object* v___x_2470_; lean_object* v___x_2472_; 
v___x_2470_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2470_, 0, v_fst_2460_);
lean_ctor_set(v___x_2470_, 1, v_fst_2465_);
lean_ctor_set_uint8(v___x_2470_, sizeof(void*)*2, v___x_2461_);
lean_ctor_set_uint8(v___x_2470_, sizeof(void*)*2 + 1, v___x_2462_);
if (v_isShared_2469_ == 0)
{
lean_ctor_set(v___x_2468_, 0, v___x_2470_);
v___x_2472_ = v___x_2468_;
goto v_reusejp_2471_;
}
else
{
lean_object* v_reuseFailAlloc_2474_; 
v_reuseFailAlloc_2474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2474_, 0, v___x_2470_);
lean_ctor_set(v_reuseFailAlloc_2474_, 1, v_snd_2466_);
v___x_2472_ = v_reuseFailAlloc_2474_;
goto v_reusejp_2471_;
}
v_reusejp_2471_:
{
lean_object* v___x_2473_; 
v___x_2473_ = lean_apply_2(v_toPure_2463_, lean_box(0), v___x_2472_);
return v___x_2473_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0___boxed(lean_object* v_fst_2476_, lean_object* v___x_2477_, lean_object* v___x_2478_, lean_object* v_toPure_2479_, lean_object* v_____x_2480_){
_start:
{
uint8_t v___x_2449__boxed_2481_; uint8_t v___x_2450__boxed_2482_; lean_object* v_res_2483_; 
v___x_2449__boxed_2481_ = lean_unbox(v___x_2477_);
v___x_2450__boxed_2482_ = lean_unbox(v___x_2478_);
v_res_2483_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0(v_fst_2476_, v___x_2449__boxed_2481_, v___x_2450__boxed_2482_, v_toPure_2479_, v_____x_2480_);
return v_res_2483_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2(lean_object* v_e_u2081_2484_, uint8_t v___x_2485_, lean_object* v_toPure_2486_, lean_object* v_re_2487_, lean_object* v_fst_2488_, lean_object* v_fst_2489_, lean_object* v_snd_2490_, lean_object* v_fst_2491_, lean_object* v_inst_2492_, lean_object* v_toBind_2493_, uint8_t v___x_2494_, lean_object* v_____x_2495_){
_start:
{
lean_object* v_fst_2496_; lean_object* v_snd_2497_; lean_object* v___x_2499_; uint8_t v_isShared_2500_; uint8_t v_isSharedCheck_2518_; 
v_fst_2496_ = lean_ctor_get(v_____x_2495_, 0);
v_snd_2497_ = lean_ctor_get(v_____x_2495_, 1);
v_isSharedCheck_2518_ = !lean_is_exclusive(v_____x_2495_);
if (v_isSharedCheck_2518_ == 0)
{
v___x_2499_ = v_____x_2495_;
v_isShared_2500_ = v_isSharedCheck_2518_;
goto v_resetjp_2498_;
}
else
{
lean_inc(v_snd_2497_);
lean_inc(v_fst_2496_);
lean_dec(v_____x_2495_);
v___x_2499_ = lean_box(0);
v_isShared_2500_ = v_isSharedCheck_2518_;
goto v_resetjp_2498_;
}
v_resetjp_2498_:
{
size_t v___x_2501_; size_t v___x_2502_; uint8_t v___x_2503_; 
v___x_2501_ = lean_ptr_addr(v_e_u2081_2484_);
v___x_2502_ = lean_ptr_addr(v_fst_2496_);
v___x_2503_ = lean_usize_dec_eq(v___x_2501_, v___x_2502_);
if (v___x_2503_ == 0)
{
lean_object* v___x_2504_; lean_object* v___x_2505_; lean_object* v___f_2506_; lean_object* v___x_2507_; lean_object* v___x_2508_; lean_object* v___x_2509_; lean_object* v___f_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; 
lean_del_object(v___x_2499_);
v___x_2504_ = lean_box(v___x_2485_);
v___x_2505_ = lean_box(v___x_2503_);
lean_inc(v_toPure_2486_);
lean_inc(v_fst_2496_);
v___f_2506_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2506_, 0, v_fst_2496_);
lean_closure_set(v___f_2506_, 1, v___x_2504_);
lean_closure_set(v___f_2506_, 2, v___x_2505_);
lean_closure_set(v___f_2506_, 3, v_toPure_2486_);
v___x_2507_ = l_Lean_Grind_Linarith_Expr_renameVars(v_re_2487_, v_fst_2488_);
v___x_2508_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___boxed), 11, 6);
lean_closure_set(v___x_2508_, 0, v_fst_2489_);
lean_closure_set(v___x_2508_, 1, v_snd_2490_);
lean_closure_set(v___x_2508_, 2, v_e_u2081_2484_);
lean_closure_set(v___x_2508_, 3, v_fst_2496_);
lean_closure_set(v___x_2508_, 4, v___x_2507_);
lean_closure_set(v___x_2508_, 5, v_fst_2491_);
v___x_2509_ = lean_apply_2(v_inst_2492_, lean_box(0), v___x_2508_);
v___f_2510_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2510_, 0, v_snd_2497_);
lean_closure_set(v___f_2510_, 1, v_toPure_2486_);
lean_inc(v_toBind_2493_);
v___x_2511_ = lean_apply_4(v_toBind_2493_, lean_box(0), lean_box(0), v___x_2509_, v___f_2510_);
v___x_2512_ = lean_apply_4(v_toBind_2493_, lean_box(0), lean_box(0), v___x_2511_, v___f_2506_);
return v___x_2512_;
}
else
{
lean_object* v___x_2513_; lean_object* v___x_2515_; 
lean_dec(v_fst_2496_);
lean_dec(v_toBind_2493_);
lean_dec(v_inst_2492_);
lean_dec(v_fst_2491_);
lean_dec_ref(v_snd_2490_);
lean_dec_ref(v_fst_2489_);
lean_dec(v_re_2487_);
lean_dec_ref(v_e_u2081_2484_);
v___x_2513_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2513_, 0, v___x_2485_);
lean_ctor_set_uint8(v___x_2513_, 1, v___x_2494_);
if (v_isShared_2500_ == 0)
{
lean_ctor_set(v___x_2499_, 0, v___x_2513_);
v___x_2515_ = v___x_2499_;
goto v_reusejp_2514_;
}
else
{
lean_object* v_reuseFailAlloc_2517_; 
v_reuseFailAlloc_2517_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2517_, 0, v___x_2513_);
lean_ctor_set(v_reuseFailAlloc_2517_, 1, v_snd_2497_);
v___x_2515_ = v_reuseFailAlloc_2517_;
goto v_reusejp_2514_;
}
v_reusejp_2514_:
{
lean_object* v___x_2516_; 
v___x_2516_ = lean_apply_2(v_toPure_2486_, lean_box(0), v___x_2515_);
return v___x_2516_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2___boxed(lean_object* v_e_u2081_2519_, lean_object* v___x_2520_, lean_object* v_toPure_2521_, lean_object* v_re_2522_, lean_object* v_fst_2523_, lean_object* v_fst_2524_, lean_object* v_snd_2525_, lean_object* v_fst_2526_, lean_object* v_inst_2527_, lean_object* v_toBind_2528_, lean_object* v___x_2529_, lean_object* v_____x_2530_){
_start:
{
uint8_t v___x_2482__boxed_2531_; uint8_t v___x_2488__boxed_2532_; lean_object* v_res_2533_; 
v___x_2482__boxed_2531_ = lean_unbox(v___x_2520_);
v___x_2488__boxed_2532_ = lean_unbox(v___x_2529_);
v_res_2533_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2(v_e_u2081_2519_, v___x_2482__boxed_2531_, v_toPure_2521_, v_re_2522_, v_fst_2523_, v_fst_2524_, v_snd_2525_, v_fst_2526_, v_inst_2527_, v_toBind_2528_, v___x_2488__boxed_2532_, v_____x_2530_);
lean_dec_ref(v_fst_2523_);
return v_res_2533_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3(lean_object* v_p_2534_, lean_object* v_fst_2535_, lean_object* v_fst_2536_, lean_object* v_snd_2537_, lean_object* v_e_u2081_2538_, uint8_t v___x_2539_, lean_object* v_toPure_2540_, lean_object* v_re_2541_, lean_object* v_inst_2542_, lean_object* v_toBind_2543_, uint8_t v___x_2544_, lean_object* v_inst_2545_, lean_object* v_____x_2546_){
_start:
{
lean_object* v_fst_2547_; lean_object* v_snd_2548_; lean_object* v_one_x3f_2549_; lean_object* v___x_2550_; lean_object* v___x_2551_; lean_object* v_fst_2552_; lean_object* v_snd_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___f_2556_; lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___f_2559_; lean_object* v___x_2560_; lean_object* v___x_2561_; 
v_fst_2547_ = lean_ctor_get(v_____x_2546_, 0);
lean_inc(v_fst_2547_);
v_snd_2548_ = lean_ctor_get(v_____x_2546_, 1);
lean_inc(v_snd_2548_);
lean_dec_ref(v_____x_2546_);
v_one_x3f_2549_ = lean_ctor_get(v_fst_2547_, 2);
lean_inc(v_one_x3f_2549_);
lean_dec(v_fst_2547_);
v___x_2550_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_2534_, v_fst_2535_);
lean_inc_ref(v_snd_2537_);
lean_inc_ref(v_fst_2536_);
v___x_2551_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_denoteLinPoly(v_fst_2536_, v_snd_2537_, v_one_x3f_2549_, v___x_2550_);
v_fst_2552_ = lean_ctor_get(v___x_2551_, 0);
lean_inc(v_fst_2552_);
v_snd_2553_ = lean_ctor_get(v___x_2551_, 1);
lean_inc(v_snd_2553_);
lean_dec_ref(v___x_2551_);
v___x_2554_ = lean_box(v___x_2539_);
v___x_2555_ = lean_box(v___x_2544_);
lean_inc_n(v_toBind_2543_, 2);
lean_inc(v_toPure_2540_);
v___f_2556_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__2___boxed), 12, 11);
lean_closure_set(v___f_2556_, 0, v_e_u2081_2538_);
lean_closure_set(v___f_2556_, 1, v___x_2554_);
lean_closure_set(v___f_2556_, 2, v_toPure_2540_);
lean_closure_set(v___f_2556_, 3, v_re_2541_);
lean_closure_set(v___f_2556_, 4, v_fst_2535_);
lean_closure_set(v___f_2556_, 5, v_fst_2536_);
lean_closure_set(v___f_2556_, 6, v_snd_2537_);
lean_closure_set(v___f_2556_, 7, v_fst_2552_);
lean_closure_set(v___f_2556_, 8, v_inst_2542_);
lean_closure_set(v___f_2556_, 9, v_toBind_2543_);
lean_closure_set(v___f_2556_, 10, v___x_2555_);
v___x_2557_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_shareCommon___boxed), 8, 1);
lean_closure_set(v___x_2557_, 0, v_snd_2553_);
v___x_2558_ = lean_apply_2(v_inst_2545_, lean_box(0), v___x_2557_);
v___f_2559_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_2559_, 0, v_snd_2548_);
lean_closure_set(v___f_2559_, 1, v_toPure_2540_);
v___x_2560_ = lean_apply_4(v_toBind_2543_, lean_box(0), lean_box(0), v___x_2558_, v___f_2559_);
v___x_2561_ = lean_apply_4(v_toBind_2543_, lean_box(0), lean_box(0), v___x_2560_, v___f_2556_);
return v___x_2561_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3___boxed(lean_object* v_p_2562_, lean_object* v_fst_2563_, lean_object* v_fst_2564_, lean_object* v_snd_2565_, lean_object* v_e_u2081_2566_, lean_object* v___x_2567_, lean_object* v_toPure_2568_, lean_object* v_re_2569_, lean_object* v_inst_2570_, lean_object* v_toBind_2571_, lean_object* v___x_2572_, lean_object* v_inst_2573_, lean_object* v_____x_2574_){
_start:
{
uint8_t v___x_2555__boxed_2575_; uint8_t v___x_2557__boxed_2576_; lean_object* v_res_2577_; 
v___x_2555__boxed_2575_ = lean_unbox(v___x_2567_);
v___x_2557__boxed_2576_ = lean_unbox(v___x_2572_);
v_res_2577_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3(v_p_2562_, v_fst_2563_, v_fst_2564_, v_snd_2565_, v_e_u2081_2566_, v___x_2555__boxed_2575_, v_toPure_2568_, v_re_2569_, v_inst_2570_, v_toBind_2571_, v___x_2557__boxed_2576_, v_inst_2573_, v_____x_2574_);
lean_dec(v_p_2562_);
return v_res_2577_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1(lean_object* v_p_2578_, lean_object* v_fst_2579_, lean_object* v_e_u2081_2580_, uint8_t v___x_2581_, lean_object* v_toPure_2582_, lean_object* v_re_2583_, lean_object* v_inst_2584_, lean_object* v_toBind_2585_, uint8_t v___x_2586_, lean_object* v_inst_2587_, lean_object* v_____x_2588_){
_start:
{
lean_object* v_fst_2589_; lean_object* v_snd_2590_; lean_object* v_fst_2591_; lean_object* v_snd_2592_; lean_object* v___x_2594_; uint8_t v_isShared_2595_; uint8_t v_isSharedCheck_2604_; 
v_fst_2589_ = lean_ctor_get(v_____x_2588_, 0);
lean_inc(v_fst_2589_);
v_snd_2590_ = lean_ctor_get(v_____x_2588_, 1);
lean_inc(v_snd_2590_);
lean_dec_ref(v_____x_2588_);
v_fst_2591_ = lean_ctor_get(v_fst_2589_, 0);
v_snd_2592_ = lean_ctor_get(v_fst_2589_, 1);
v_isSharedCheck_2604_ = !lean_is_exclusive(v_fst_2589_);
if (v_isSharedCheck_2604_ == 0)
{
v___x_2594_ = v_fst_2589_;
v_isShared_2595_ = v_isSharedCheck_2604_;
goto v_resetjp_2593_;
}
else
{
lean_inc(v_snd_2592_);
lean_inc(v_fst_2591_);
lean_dec(v_fst_2589_);
v___x_2594_ = lean_box(0);
v_isShared_2595_ = v_isSharedCheck_2604_;
goto v_resetjp_2593_;
}
v_resetjp_2593_:
{
lean_object* v___x_2596_; lean_object* v___x_2597_; lean_object* v___f_2598_; lean_object* v___x_2600_; 
v___x_2596_ = lean_box(v___x_2581_);
v___x_2597_ = lean_box(v___x_2586_);
lean_inc(v_toBind_2585_);
lean_inc(v_toPure_2582_);
v___f_2598_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__3___boxed), 13, 12);
lean_closure_set(v___f_2598_, 0, v_p_2578_);
lean_closure_set(v___f_2598_, 1, v_fst_2591_);
lean_closure_set(v___f_2598_, 2, v_fst_2579_);
lean_closure_set(v___f_2598_, 3, v_snd_2592_);
lean_closure_set(v___f_2598_, 4, v_e_u2081_2580_);
lean_closure_set(v___f_2598_, 5, v___x_2596_);
lean_closure_set(v___f_2598_, 6, v_toPure_2582_);
lean_closure_set(v___f_2598_, 7, v_re_2583_);
lean_closure_set(v___f_2598_, 8, v_inst_2584_);
lean_closure_set(v___f_2598_, 9, v_toBind_2585_);
lean_closure_set(v___f_2598_, 10, v___x_2597_);
lean_closure_set(v___f_2598_, 11, v_inst_2587_);
lean_inc(v_snd_2590_);
if (v_isShared_2595_ == 0)
{
lean_ctor_set(v___x_2594_, 1, v_snd_2590_);
lean_ctor_set(v___x_2594_, 0, v_snd_2590_);
v___x_2600_ = v___x_2594_;
goto v_reusejp_2599_;
}
else
{
lean_object* v_reuseFailAlloc_2603_; 
v_reuseFailAlloc_2603_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2603_, 0, v_snd_2590_);
lean_ctor_set(v_reuseFailAlloc_2603_, 1, v_snd_2590_);
v___x_2600_ = v_reuseFailAlloc_2603_;
goto v_reusejp_2599_;
}
v_reusejp_2599_:
{
lean_object* v___x_2601_; lean_object* v___x_2602_; 
v___x_2601_ = lean_apply_2(v_toPure_2582_, lean_box(0), v___x_2600_);
v___x_2602_ = lean_apply_4(v_toBind_2585_, lean_box(0), lean_box(0), v___x_2601_, v___f_2598_);
return v___x_2602_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1___boxed(lean_object* v_p_2605_, lean_object* v_fst_2606_, lean_object* v_e_u2081_2607_, lean_object* v___x_2608_, lean_object* v_toPure_2609_, lean_object* v_re_2610_, lean_object* v_inst_2611_, lean_object* v_toBind_2612_, lean_object* v___x_2613_, lean_object* v_inst_2614_, lean_object* v_____x_2615_){
_start:
{
uint8_t v___x_2605__boxed_2616_; uint8_t v___x_2607__boxed_2617_; lean_object* v_res_2618_; 
v___x_2605__boxed_2616_ = lean_unbox(v___x_2608_);
v___x_2607__boxed_2617_ = lean_unbox(v___x_2613_);
v_res_2618_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1(v_p_2605_, v_fst_2606_, v_e_u2081_2607_, v___x_2605__boxed_2616_, v_toPure_2609_, v_re_2610_, v_inst_2611_, v_toBind_2612_, v___x_2607__boxed_2617_, v_inst_2614_, v_____x_2615_);
return v_res_2618_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4(lean_object* v_p_2619_, lean_object* v_e_u2081_2620_, uint8_t v___x_2621_, lean_object* v_toPure_2622_, lean_object* v_re_2623_, lean_object* v_inst_2624_, lean_object* v_toBind_2625_, uint8_t v___x_2626_, lean_object* v_inst_2627_, lean_object* v_inst_2628_, lean_object* v_____x_2629_){
_start:
{
lean_object* v_fst_2630_; lean_object* v_snd_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___f_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; 
v_fst_2630_ = lean_ctor_get(v_____x_2629_, 0);
lean_inc(v_fst_2630_);
v_snd_2631_ = lean_ctor_get(v_____x_2629_, 1);
lean_inc(v_snd_2631_);
lean_dec_ref(v_____x_2629_);
v___x_2632_ = lean_box(v___x_2621_);
v___x_2633_ = lean_box(v___x_2626_);
lean_inc(v_toBind_2625_);
lean_inc(v_re_2623_);
v___f_2634_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__1___boxed), 11, 10);
lean_closure_set(v___f_2634_, 0, v_p_2619_);
lean_closure_set(v___f_2634_, 1, v_fst_2630_);
lean_closure_set(v___f_2634_, 2, v_e_u2081_2620_);
lean_closure_set(v___f_2634_, 3, v___x_2632_);
lean_closure_set(v___f_2634_, 4, v_toPure_2622_);
lean_closure_set(v___f_2634_, 5, v_re_2623_);
lean_closure_set(v___f_2634_, 6, v_inst_2624_);
lean_closure_set(v___f_2634_, 7, v_toBind_2625_);
lean_closure_set(v___f_2634_, 8, v___x_2633_);
lean_closure_set(v___f_2634_, 9, v_inst_2627_);
v___x_2635_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(v_inst_2628_, v_re_2623_, v_snd_2631_);
v___x_2636_ = lean_apply_4(v_toBind_2625_, lean_box(0), lean_box(0), v___x_2635_, v___f_2634_);
return v___x_2636_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4___boxed(lean_object* v_p_2637_, lean_object* v_e_u2081_2638_, lean_object* v___x_2639_, lean_object* v_toPure_2640_, lean_object* v_re_2641_, lean_object* v_inst_2642_, lean_object* v_toBind_2643_, lean_object* v___x_2644_, lean_object* v_inst_2645_, lean_object* v_inst_2646_, lean_object* v_____x_2647_){
_start:
{
uint8_t v___x_2654__boxed_2648_; uint8_t v___x_2656__boxed_2649_; lean_object* v_res_2650_; 
v___x_2654__boxed_2648_ = lean_unbox(v___x_2639_);
v___x_2656__boxed_2649_ = lean_unbox(v___x_2644_);
v_res_2650_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4(v_p_2637_, v_e_u2081_2638_, v___x_2654__boxed_2648_, v_toPure_2640_, v_re_2641_, v_inst_2642_, v_toBind_2643_, v___x_2656__boxed_2649_, v_inst_2645_, v_inst_2646_, v_____x_2647_);
return v_res_2650_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(lean_object* v_inst_2651_, lean_object* v_inst_2652_, lean_object* v_inst_2653_, lean_object* v_e_u2081_2654_, lean_object* v_n_2655_, lean_object* v_a_2656_, lean_object* v_a_2657_){
_start:
{
lean_object* v_re_2658_; 
v_re_2658_ = lean_ctor_get(v_n_2655_, 1);
if (lean_obj_tag(v_re_2658_) == 1)
{
lean_object* v_toApplicative_2659_; lean_object* v___x_2661_; uint8_t v_isShared_2662_; uint8_t v_isSharedCheck_2671_; 
lean_dec_ref(v_e_u2081_2654_);
lean_dec(v_inst_2653_);
lean_dec(v_inst_2652_);
v_toApplicative_2659_ = lean_ctor_get(v_inst_2651_, 0);
v_isSharedCheck_2671_ = !lean_is_exclusive(v_inst_2651_);
if (v_isSharedCheck_2671_ == 0)
{
lean_object* v_unused_2672_; 
v_unused_2672_ = lean_ctor_get(v_inst_2651_, 1);
lean_dec(v_unused_2672_);
v___x_2661_ = v_inst_2651_;
v_isShared_2662_ = v_isSharedCheck_2671_;
goto v_resetjp_2660_;
}
else
{
lean_inc(v_toApplicative_2659_);
lean_dec(v_inst_2651_);
v___x_2661_ = lean_box(0);
v_isShared_2662_ = v_isSharedCheck_2671_;
goto v_resetjp_2660_;
}
v_resetjp_2660_:
{
uint8_t v_kept_2663_; lean_object* v_toPure_2664_; uint8_t v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2668_; 
v_kept_2663_ = lean_ctor_get_uint8(v_n_2655_, sizeof(void*)*3);
lean_dec_ref(v_n_2655_);
v_toPure_2664_ = lean_ctor_get(v_toApplicative_2659_, 1);
lean_inc(v_toPure_2664_);
lean_dec_ref(v_toApplicative_2659_);
v___x_2665_ = 0;
v___x_2666_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_2666_, 0, v_kept_2663_);
lean_ctor_set_uint8(v___x_2666_, 1, v___x_2665_);
if (v_isShared_2662_ == 0)
{
lean_ctor_set(v___x_2661_, 1, v_a_2657_);
lean_ctor_set(v___x_2661_, 0, v___x_2666_);
v___x_2668_ = v___x_2661_;
goto v_reusejp_2667_;
}
else
{
lean_object* v_reuseFailAlloc_2670_; 
v_reuseFailAlloc_2670_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2670_, 0, v___x_2666_);
lean_ctor_set(v_reuseFailAlloc_2670_, 1, v_a_2657_);
v___x_2668_ = v_reuseFailAlloc_2670_;
goto v_reusejp_2667_;
}
v_reusejp_2667_:
{
lean_object* v___x_2669_; 
v___x_2669_ = lean_apply_2(v_toPure_2664_, lean_box(0), v___x_2668_);
return v___x_2669_;
}
}
}
else
{
lean_object* v_toApplicative_2673_; lean_object* v_p_2674_; lean_object* v_toBind_2675_; lean_object* v_toPure_2676_; uint8_t v___x_2677_; uint8_t v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___f_2681_; lean_object* v___x_2682_; lean_object* v___x_2683_; lean_object* v___x_2684_; 
lean_inc(v_re_2658_);
v_toApplicative_2673_ = lean_ctor_get(v_inst_2651_, 0);
v_p_2674_ = lean_ctor_get(v_n_2655_, 2);
lean_inc(v_p_2674_);
lean_dec_ref(v_n_2655_);
v_toBind_2675_ = lean_ctor_get(v_inst_2651_, 1);
lean_inc_n(v_toBind_2675_, 2);
v_toPure_2676_ = lean_ctor_get(v_toApplicative_2673_, 1);
lean_inc_n(v_toPure_2676_, 2);
v___x_2677_ = 0;
v___x_2678_ = 1;
v___x_2679_ = lean_box(v___x_2678_);
v___x_2680_ = lean_box(v___x_2677_);
v___f_2681_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___lam__4___boxed), 11, 10);
lean_closure_set(v___f_2681_, 0, v_p_2674_);
lean_closure_set(v___f_2681_, 1, v_e_u2081_2654_);
lean_closure_set(v___f_2681_, 2, v___x_2679_);
lean_closure_set(v___f_2681_, 3, v_toPure_2676_);
lean_closure_set(v___f_2681_, 4, v_re_2658_);
lean_closure_set(v___f_2681_, 5, v_inst_2653_);
lean_closure_set(v___f_2681_, 6, v_toBind_2675_);
lean_closure_set(v___f_2681_, 7, v___x_2680_);
lean_closure_set(v___f_2681_, 8, v_inst_2652_);
lean_closure_set(v___f_2681_, 9, v_inst_2651_);
lean_inc_ref(v_a_2656_);
v___x_2682_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2682_, 0, v_a_2656_);
lean_ctor_set(v___x_2682_, 1, v_a_2657_);
v___x_2683_ = lean_apply_2(v_toPure_2676_, lean_box(0), v___x_2682_);
v___x_2684_ = lean_apply_4(v_toBind_2675_, lean_box(0), lean_box(0), v___x_2683_, v___f_2681_);
return v___x_2684_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg___boxed(lean_object* v_inst_2685_, lean_object* v_inst_2686_, lean_object* v_inst_2687_, lean_object* v_e_u2081_2688_, lean_object* v_n_2689_, lean_object* v_a_2690_, lean_object* v_a_2691_){
_start:
{
lean_object* v_res_2692_; 
v_res_2692_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(v_inst_2685_, v_inst_2686_, v_inst_2687_, v_e_u2081_2688_, v_n_2689_, v_a_2690_, v_a_2691_);
lean_dec_ref(v_a_2690_);
return v_res_2692_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify(lean_object* v_m_2693_, lean_object* v_inst_2694_, lean_object* v_inst_2695_, lean_object* v_inst_2696_, lean_object* v_e_u2081_2697_, lean_object* v_n_2698_, lean_object* v_a_2699_, lean_object* v_a_2700_){
_start:
{
lean_object* v___x_2701_; 
v___x_2701_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(v_inst_2694_, v_inst_2695_, v_inst_2696_, v_e_u2081_2697_, v_n_2698_, v_a_2699_, v_a_2700_);
return v___x_2701_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___boxed(lean_object* v_m_2702_, lean_object* v_inst_2703_, lean_object* v_inst_2704_, lean_object* v_inst_2705_, lean_object* v_e_u2081_2706_, lean_object* v_n_2707_, lean_object* v_a_2708_, lean_object* v_a_2709_){
_start:
{
lean_object* v_res_2710_; 
v_res_2710_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify(v_m_2702_, v_inst_2703_, v_inst_2704_, v_inst_2705_, v_e_u2081_2706_, v_n_2707_, v_a_2708_, v_a_2709_);
lean_dec_ref(v_a_2708_);
return v_res_2710_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__0(lean_object* v_snd_2711_, lean_object* v_toPure_2712_, lean_object* v_a_2713_){
_start:
{
lean_object* v___x_2714_; lean_object* v___x_2715_; 
v___x_2714_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2714_, 0, v_a_2713_);
lean_ctor_set(v___x_2714_, 1, v_snd_2711_);
v___x_2715_ = lean_apply_2(v_toPure_2712_, lean_box(0), v___x_2714_);
return v___x_2715_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__1(lean_object* v_toApplicative_2716_, lean_object* v_e_2717_, lean_object* v_e_u2081_2718_, lean_object* v_r_2719_, lean_object* v_inst_2720_, lean_object* v_toBind_2721_, lean_object* v_____x_2722_){
_start:
{
lean_object* v_fst_2723_; lean_object* v_snd_2724_; lean_object* v_toPure_2725_; lean_object* v___x_2726_; lean_object* v___x_2727_; lean_object* v___f_2728_; lean_object* v___x_2729_; 
v_fst_2723_ = lean_ctor_get(v_____x_2722_, 0);
lean_inc(v_fst_2723_);
v_snd_2724_ = lean_ctor_get(v_____x_2722_, 1);
lean_inc(v_snd_2724_);
lean_dec_ref(v_____x_2722_);
v_toPure_2725_ = lean_ctor_get(v_toApplicative_2716_, 1);
lean_inc(v_toPure_2725_);
lean_dec_ref(v_toApplicative_2716_);
v___x_2726_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults___boxed), 11, 4);
lean_closure_set(v___x_2726_, 0, v_e_2717_);
lean_closure_set(v___x_2726_, 1, v_e_u2081_2718_);
lean_closure_set(v___x_2726_, 2, v_r_2719_);
lean_closure_set(v___x_2726_, 3, v_fst_2723_);
v___x_2727_ = lean_apply_2(v_inst_2720_, lean_box(0), v___x_2726_);
v___f_2728_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__0), 3, 2);
lean_closure_set(v___f_2728_, 0, v_snd_2724_);
lean_closure_set(v___f_2728_, 1, v_toPure_2725_);
v___x_2729_ = lean_apply_4(v_toBind_2721_, lean_box(0), lean_box(0), v___x_2727_, v___f_2728_);
return v___x_2729_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(lean_object* v_inst_2730_, lean_object* v_inst_2731_, lean_object* v_inst_2732_, lean_object* v_e_2733_, lean_object* v_n_2734_, lean_object* v_a_2735_, lean_object* v_a_2736_){
_start:
{
lean_object* v_r_2737_; lean_object* v_toApplicative_2738_; lean_object* v_toBind_2739_; lean_object* v_e_u2081_2740_; lean_object* v___f_2741_; lean_object* v___x_2742_; lean_object* v___x_2743_; 
v_r_2737_ = lean_ctor_get(v_n_2734_, 0);
v_toApplicative_2738_ = lean_ctor_get(v_inst_2730_, 0);
v_toBind_2739_ = lean_ctor_get(v_inst_2730_, 1);
lean_inc_n(v_toBind_2739_, 2);
v_e_u2081_2740_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_2733_, v_r_2737_);
lean_inc(v_inst_2731_);
lean_inc_ref(v_r_2737_);
lean_inc_ref(v_e_u2081_2740_);
lean_inc_ref(v_toApplicative_2738_);
v___f_2741_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___lam__1), 7, 6);
lean_closure_set(v___f_2741_, 0, v_toApplicative_2738_);
lean_closure_set(v___f_2741_, 1, v_e_2733_);
lean_closure_set(v___f_2741_, 2, v_e_u2081_2740_);
lean_closure_set(v___f_2741_, 3, v_r_2737_);
lean_closure_set(v___f_2741_, 4, v_inst_2731_);
lean_closure_set(v___f_2741_, 5, v_toBind_2739_);
v___x_2742_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_certify___redArg(v_inst_2730_, v_inst_2731_, v_inst_2732_, v_e_u2081_2740_, v_n_2734_, v_a_2735_, v_a_2736_);
v___x_2743_ = lean_apply_4(v_toBind_2739_, lean_box(0), lean_box(0), v___x_2742_, v___f_2741_);
return v___x_2743_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg___boxed(lean_object* v_inst_2744_, lean_object* v_inst_2745_, lean_object* v_inst_2746_, lean_object* v_e_2747_, lean_object* v_n_2748_, lean_object* v_a_2749_, lean_object* v_a_2750_){
_start:
{
lean_object* v_res_2751_; 
v_res_2751_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_2744_, v_inst_2745_, v_inst_2746_, v_e_2747_, v_n_2748_, v_a_2749_, v_a_2750_);
lean_dec_ref(v_a_2749_);
return v_res_2751_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode(lean_object* v_m_2752_, lean_object* v_inst_2753_, lean_object* v_inst_2754_, lean_object* v_inst_2755_, lean_object* v_e_2756_, lean_object* v_n_2757_, lean_object* v_a_2758_, lean_object* v_a_2759_){
_start:
{
lean_object* v___x_2760_; 
v___x_2760_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_2753_, v_inst_2754_, v_inst_2755_, v_e_2756_, v_n_2757_, v_a_2758_, v_a_2759_);
return v___x_2760_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___boxed(lean_object* v_m_2761_, lean_object* v_inst_2762_, lean_object* v_inst_2763_, lean_object* v_inst_2764_, lean_object* v_e_2765_, lean_object* v_n_2766_, lean_object* v_a_2767_, lean_object* v_a_2768_){
_start:
{
lean_object* v_res_2769_; 
v_res_2769_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode(v_m_2761_, v_inst_2762_, v_inst_2763_, v_inst_2764_, v_e_2765_, v_n_2766_, v_a_2767_, v_a_2768_);
lean_dec_ref(v_a_2767_);
return v_res_2769_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0(lean_object* v_re_2770_, lean_object* v_p_2771_, uint8_t v_kept_2772_, lean_object* v_toPure_2773_, lean_object* v_____x_2774_){
_start:
{
lean_object* v_fst_2775_; lean_object* v_snd_2776_; lean_object* v___x_2778_; uint8_t v_isShared_2779_; uint8_t v_isSharedCheck_2785_; 
v_fst_2775_ = lean_ctor_get(v_____x_2774_, 0);
v_snd_2776_ = lean_ctor_get(v_____x_2774_, 1);
v_isSharedCheck_2785_ = !lean_is_exclusive(v_____x_2774_);
if (v_isSharedCheck_2785_ == 0)
{
v___x_2778_ = v_____x_2774_;
v_isShared_2779_ = v_isSharedCheck_2785_;
goto v_resetjp_2777_;
}
else
{
lean_inc(v_snd_2776_);
lean_inc(v_fst_2775_);
lean_dec(v_____x_2774_);
v___x_2778_ = lean_box(0);
v_isShared_2779_ = v_isSharedCheck_2785_;
goto v_resetjp_2777_;
}
v_resetjp_2777_:
{
lean_object* v___x_2780_; lean_object* v___x_2782_; 
v___x_2780_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2780_, 0, v_fst_2775_);
lean_ctor_set(v___x_2780_, 1, v_re_2770_);
lean_ctor_set(v___x_2780_, 2, v_p_2771_);
lean_ctor_set_uint8(v___x_2780_, sizeof(void*)*3, v_kept_2772_);
if (v_isShared_2779_ == 0)
{
lean_ctor_set(v___x_2778_, 0, v___x_2780_);
v___x_2782_ = v___x_2778_;
goto v_reusejp_2781_;
}
else
{
lean_object* v_reuseFailAlloc_2784_; 
v_reuseFailAlloc_2784_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2784_, 0, v___x_2780_);
lean_ctor_set(v_reuseFailAlloc_2784_, 1, v_snd_2776_);
v___x_2782_ = v_reuseFailAlloc_2784_;
goto v_reusejp_2781_;
}
v_reusejp_2781_:
{
lean_object* v___x_2783_; 
v___x_2783_ = lean_apply_2(v_toPure_2773_, lean_box(0), v___x_2782_);
return v___x_2783_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0___boxed(lean_object* v_re_2786_, lean_object* v_p_2787_, lean_object* v_kept_2788_, lean_object* v_toPure_2789_, lean_object* v_____x_2790_){
_start:
{
uint8_t v_kept_boxed_2791_; lean_object* v_res_2792_; 
v_kept_boxed_2791_ = lean_unbox(v_kept_2788_);
v_res_2792_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0(v_re_2786_, v_p_2787_, v_kept_boxed_2791_, v_toPure_2789_, v_____x_2790_);
return v_res_2792_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__1(lean_object* v_a_2793_, lean_object* v_toPure_2794_, lean_object* v_a_2795_){
_start:
{
lean_object* v___x_2796_; lean_object* v___x_2797_; 
v___x_2796_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2796_, 0, v_a_2795_);
lean_ctor_set(v___x_2796_, 1, v_a_2793_);
v___x_2797_ = lean_apply_2(v_toPure_2794_, lean_box(0), v___x_2796_);
return v___x_2797_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(lean_object* v_inst_2798_, lean_object* v_inst_2799_, lean_object* v_e_2800_, lean_object* v_e_u2082_2801_, lean_object* v_r_u2081_2802_, lean_object* v_n_2803_, lean_object* v_a_2804_){
_start:
{
lean_object* v_toApplicative_2805_; lean_object* v_r_2806_; lean_object* v_re_2807_; lean_object* v_p_2808_; uint8_t v_kept_2809_; lean_object* v_toBind_2810_; lean_object* v_toPure_2811_; lean_object* v___x_2812_; lean_object* v___f_2813_; lean_object* v___x_2814_; lean_object* v___x_2815_; lean_object* v___f_2816_; lean_object* v___x_2817_; lean_object* v___x_2818_; 
v_toApplicative_2805_ = lean_ctor_get(v_inst_2798_, 0);
lean_inc_ref(v_toApplicative_2805_);
v_r_2806_ = lean_ctor_get(v_n_2803_, 0);
lean_inc_ref(v_r_2806_);
v_re_2807_ = lean_ctor_get(v_n_2803_, 1);
lean_inc(v_re_2807_);
v_p_2808_ = lean_ctor_get(v_n_2803_, 2);
lean_inc(v_p_2808_);
v_kept_2809_ = lean_ctor_get_uint8(v_n_2803_, sizeof(void*)*3);
lean_dec_ref(v_n_2803_);
v_toBind_2810_ = lean_ctor_get(v_inst_2798_, 1);
lean_inc_n(v_toBind_2810_, 2);
lean_dec_ref(v_inst_2798_);
v_toPure_2811_ = lean_ctor_get(v_toApplicative_2805_, 1);
lean_inc_n(v_toPure_2811_, 2);
lean_dec_ref(v_toApplicative_2805_);
v___x_2812_ = lean_box(v_kept_2809_);
v___f_2813_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__0___boxed), 5, 4);
lean_closure_set(v___f_2813_, 0, v_re_2807_);
lean_closure_set(v___f_2813_, 1, v_p_2808_);
lean_closure_set(v___f_2813_, 2, v___x_2812_);
lean_closure_set(v___f_2813_, 3, v_toPure_2811_);
v___x_2814_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainResults___boxed), 11, 4);
lean_closure_set(v___x_2814_, 0, v_e_2800_);
lean_closure_set(v___x_2814_, 1, v_e_u2082_2801_);
lean_closure_set(v___x_2814_, 2, v_r_u2081_2802_);
lean_closure_set(v___x_2814_, 3, v_r_2806_);
v___x_2815_ = lean_apply_2(v_inst_2799_, lean_box(0), v___x_2814_);
v___f_2816_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg___lam__1), 3, 2);
lean_closure_set(v___f_2816_, 0, v_a_2804_);
lean_closure_set(v___f_2816_, 1, v_toPure_2811_);
v___x_2817_ = lean_apply_4(v_toBind_2810_, lean_box(0), lean_box(0), v___x_2815_, v___f_2816_);
v___x_2818_ = lean_apply_4(v_toBind_2810_, lean_box(0), lean_box(0), v___x_2817_, v___f_2813_);
return v___x_2818_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode(lean_object* v_m_2819_, lean_object* v_inst_2820_, lean_object* v_inst_2821_, lean_object* v_e_2822_, lean_object* v_e_u2082_2823_, lean_object* v_r_u2081_2824_, lean_object* v_n_2825_, lean_object* v_a_2826_, lean_object* v_a_2827_){
_start:
{
lean_object* v___x_2828_; 
v___x_2828_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_2820_, v_inst_2821_, v_e_2822_, v_e_u2082_2823_, v_r_u2081_2824_, v_n_2825_, v_a_2827_);
return v___x_2828_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___boxed(lean_object* v_m_2829_, lean_object* v_inst_2830_, lean_object* v_inst_2831_, lean_object* v_e_2832_, lean_object* v_e_u2082_2833_, lean_object* v_r_u2081_2834_, lean_object* v_n_2835_, lean_object* v_a_2836_, lean_object* v_a_2837_){
_start:
{
lean_object* v_res_2838_; 
v_res_2838_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode(v_m_2829_, v_inst_2830_, v_inst_2831_, v_e_2832_, v_e_u2082_2833_, v_r_u2081_2834_, v_n_2835_, v_a_2836_, v_a_2837_);
lean_dec_ref(v_a_2836_);
return v_res_2838_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0(lean_object* v_k_2839_, lean_object* v_toPure_2840_, uint8_t v_integers_2841_, lean_object* v_____x_2842_){
_start:
{
lean_object* v_fst_2843_; lean_object* v_snd_2844_; lean_object* v___x_2846_; uint8_t v_isShared_2847_; uint8_t v_isSharedCheck_2865_; 
v_fst_2843_ = lean_ctor_get(v_____x_2842_, 0);
v_snd_2844_ = lean_ctor_get(v_____x_2842_, 1);
v_isSharedCheck_2865_ = !lean_is_exclusive(v_____x_2842_);
if (v_isSharedCheck_2865_ == 0)
{
v___x_2846_ = v_____x_2842_;
v_isShared_2847_ = v_isSharedCheck_2865_;
goto v_resetjp_2845_;
}
else
{
lean_inc(v_snd_2844_);
lean_inc(v_fst_2843_);
lean_dec(v_____x_2842_);
v___x_2846_ = lean_box(0);
v_isShared_2847_ = v_isSharedCheck_2865_;
goto v_resetjp_2845_;
}
v_resetjp_2845_:
{
lean_object* v___y_2849_; 
if (v_integers_2841_ == 0)
{
lean_object* v___x_2860_; lean_object* v___x_2861_; 
lean_inc(v_fst_2843_);
v___x_2860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2860_, 0, v_fst_2843_);
lean_inc(v_k_2839_);
v___x_2861_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2861_, 0, v_k_2839_);
lean_ctor_set(v___x_2861_, 1, v___x_2860_);
v___y_2849_ = v___x_2861_;
goto v___jp_2848_;
}
else
{
lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; 
lean_inc(v_k_2839_);
v___x_2862_ = lean_nat_to_int(v_k_2839_);
lean_inc(v_fst_2843_);
v___x_2863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2863_, 0, v_fst_2843_);
v___x_2864_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_2864_, 0, v___x_2862_);
lean_ctor_set(v___x_2864_, 1, v___x_2863_);
v___y_2849_ = v___x_2864_;
goto v___jp_2848_;
}
v___jp_2848_:
{
uint8_t v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2855_; lean_object* v___x_2857_; 
v___x_2850_ = 0;
v___x_2851_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__0));
v___x_2852_ = lean_nat_to_int(v_k_2839_);
v___x_2853_ = lean_box(0);
v___x_2854_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_2854_, 0, v___x_2852_);
lean_ctor_set(v___x_2854_, 1, v_fst_2843_);
lean_ctor_set(v___x_2854_, 2, v___x_2853_);
v___x_2855_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_2855_, 0, v___x_2851_);
lean_ctor_set(v___x_2855_, 1, v___y_2849_);
lean_ctor_set(v___x_2855_, 2, v___x_2854_);
lean_ctor_set_uint8(v___x_2855_, sizeof(void*)*3, v___x_2850_);
if (v_isShared_2847_ == 0)
{
lean_ctor_set(v___x_2846_, 0, v___x_2855_);
v___x_2857_ = v___x_2846_;
goto v_reusejp_2856_;
}
else
{
lean_object* v_reuseFailAlloc_2859_; 
v_reuseFailAlloc_2859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2859_, 0, v___x_2855_);
lean_ctor_set(v_reuseFailAlloc_2859_, 1, v_snd_2844_);
v___x_2857_ = v_reuseFailAlloc_2859_;
goto v_reusejp_2856_;
}
v_reusejp_2856_:
{
lean_object* v___x_2858_; 
v___x_2858_ = lean_apply_2(v_toPure_2840_, lean_box(0), v___x_2857_);
return v___x_2858_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0___boxed(lean_object* v_k_2866_, lean_object* v_toPure_2867_, lean_object* v_integers_2868_, lean_object* v_____x_2869_){
_start:
{
uint8_t v_integers_boxed_2870_; lean_object* v_res_2871_; 
v_integers_boxed_2870_ = lean_unbox(v_integers_2868_);
v_res_2871_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0(v_k_2866_, v_toPure_2867_, v_integers_boxed_2870_, v_____x_2869_);
return v_res_2871_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__1(lean_object* v_inst_2872_, lean_object* v_toBind_2873_, lean_object* v___f_2874_, lean_object* v_____x_2875_){
_start:
{
lean_object* v_fst_2876_; lean_object* v_snd_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; 
v_fst_2876_ = lean_ctor_get(v_____x_2875_, 0);
lean_inc(v_fst_2876_);
v_snd_2877_ = lean_ctor_get(v_____x_2875_, 1);
lean_inc(v_snd_2877_);
lean_dec_ref(v_____x_2875_);
v___x_2878_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkVar___redArg(v_inst_2872_, v_fst_2876_, v_snd_2877_);
v___x_2879_ = lean_apply_4(v_toBind_2873_, lean_box(0), lean_box(0), v___x_2878_, v___f_2874_);
return v___x_2879_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__2(lean_object* v_k_2880_, lean_object* v_toPure_2881_, lean_object* v_inst_2882_, lean_object* v_toBind_2883_, lean_object* v_inst_2884_, lean_object* v_____x_2885_){
_start:
{
lean_object* v_fst_2886_; lean_object* v_snd_2887_; lean_object* v_type_2888_; uint8_t v_integers_2889_; lean_object* v___x_2890_; lean_object* v___f_2891_; lean_object* v___f_2892_; lean_object* v___x_2893_; uint8_t v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; 
v_fst_2886_ = lean_ctor_get(v_____x_2885_, 0);
lean_inc(v_fst_2886_);
v_snd_2887_ = lean_ctor_get(v_____x_2885_, 1);
lean_inc(v_snd_2887_);
lean_dec_ref(v_____x_2885_);
v_type_2888_ = lean_ctor_get(v_fst_2886_, 1);
lean_inc_ref(v_type_2888_);
v_integers_2889_ = lean_ctor_get_uint8(v_fst_2886_, sizeof(void*)*11);
lean_dec(v_fst_2886_);
v___x_2890_ = lean_box(v_integers_2889_);
v___f_2891_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__0___boxed), 4, 3);
lean_closure_set(v___f_2891_, 0, v_k_2880_);
lean_closure_set(v___f_2891_, 1, v_toPure_2881_);
lean_closure_set(v___f_2891_, 2, v___x_2890_);
lean_inc(v_toBind_2883_);
lean_inc_ref(v_inst_2882_);
v___f_2892_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__1), 4, 3);
lean_closure_set(v___f_2892_, 0, v_inst_2882_);
lean_closure_set(v___f_2892_, 1, v_toBind_2883_);
lean_closure_set(v___f_2892_, 2, v___f_2891_);
v___x_2893_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_2894_ = l_Lean_Expr_isConstOf(v_type_2888_, v___x_2893_);
lean_dec_ref(v_type_2888_);
v___x_2895_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg(v_inst_2882_, v_inst_2884_, v___x_2894_, v_snd_2887_);
v___x_2896_ = lean_apply_4(v_toBind_2883_, lean_box(0), lean_box(0), v___x_2895_, v___f_2892_);
return v___x_2896_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(lean_object* v_inst_2897_, lean_object* v_inst_2898_, lean_object* v_k_2899_, lean_object* v_a_2900_, lean_object* v_a_2901_){
_start:
{
lean_object* v_toApplicative_2902_; lean_object* v_toBind_2903_; lean_object* v_toPure_2904_; lean_object* v___f_2905_; lean_object* v___x_2906_; lean_object* v___x_2907_; lean_object* v___x_2908_; 
v_toApplicative_2902_ = lean_ctor_get(v_inst_2897_, 0);
v_toBind_2903_ = lean_ctor_get(v_inst_2897_, 1);
lean_inc_n(v_toBind_2903_, 2);
v_toPure_2904_ = lean_ctor_get(v_toApplicative_2902_, 1);
lean_inc_n(v_toPure_2904_, 2);
v___f_2905_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___lam__2), 6, 5);
lean_closure_set(v___f_2905_, 0, v_k_2899_);
lean_closure_set(v___f_2905_, 1, v_toPure_2904_);
lean_closure_set(v___f_2905_, 2, v_inst_2897_);
lean_closure_set(v___f_2905_, 3, v_toBind_2903_);
lean_closure_set(v___f_2905_, 4, v_inst_2898_);
lean_inc_ref(v_a_2900_);
v___x_2906_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2906_, 0, v_a_2900_);
lean_ctor_set(v___x_2906_, 1, v_a_2901_);
v___x_2907_ = lean_apply_2(v_toPure_2904_, lean_box(0), v___x_2906_);
v___x_2908_ = lean_apply_4(v_toBind_2903_, lean_box(0), lean_box(0), v___x_2907_, v___f_2905_);
return v___x_2908_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg___boxed(lean_object* v_inst_2909_, lean_object* v_inst_2910_, lean_object* v_k_2911_, lean_object* v_a_2912_, lean_object* v_a_2913_){
_start:
{
lean_object* v_res_2914_; 
v_res_2914_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(v_inst_2909_, v_inst_2910_, v_k_2911_, v_a_2912_, v_a_2913_);
lean_dec_ref(v_a_2912_);
return v_res_2914_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode(lean_object* v_m_2915_, lean_object* v_inst_2916_, lean_object* v_inst_2917_, lean_object* v_k_2918_, lean_object* v_a_2919_, lean_object* v_a_2920_){
_start:
{
lean_object* v___x_2921_; 
v___x_2921_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(v_inst_2916_, v_inst_2917_, v_k_2918_, v_a_2919_, v_a_2920_);
return v___x_2921_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___boxed(lean_object* v_m_2922_, lean_object* v_inst_2923_, lean_object* v_inst_2924_, lean_object* v_k_2925_, lean_object* v_a_2926_, lean_object* v_a_2927_){
_start:
{
lean_object* v_res_2928_; 
v_res_2928_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode(v_m_2922_, v_inst_2923_, v_inst_2924_, v_k_2925_, v_a_2926_, v_a_2927_);
lean_dec_ref(v_a_2926_);
return v_res_2928_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__0(lean_object* v_inst_2929_, lean_object* v_inst_2930_, lean_object* v_e_2931_, lean_object* v___x_2932_, lean_object* v_r_2933_, lean_object* v_____x_2934_){
_start:
{
lean_object* v_fst_2935_; lean_object* v_snd_2936_; lean_object* v___x_2937_; 
v_fst_2935_ = lean_ctor_get(v_____x_2934_, 0);
lean_inc(v_fst_2935_);
v_snd_2936_ = lean_ctor_get(v_____x_2934_, 1);
lean_inc(v_snd_2936_);
lean_dec_ref(v_____x_2934_);
v___x_2937_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_2929_, v_inst_2930_, v_e_2931_, v___x_2932_, v_r_2933_, v_fst_2935_, v_snd_2936_);
return v___x_2937_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__11(lean_object* v_a_2938_, lean_object* v_b_2939_){
_start:
{
lean_object* v___x_2940_; 
v___x_2940_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2940_, 0, v_a_2938_);
lean_ctor_set(v___x_2940_, 1, v_b_2939_);
return v___x_2940_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__8(lean_object* v_pa_2941_, lean_object* v_pb_2942_){
_start:
{
lean_object* v___x_2943_; lean_object* v___x_2944_; lean_object* v___x_2945_; 
v___x_2943_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10);
v___x_2944_ = l_Lean_Grind_Linarith_Poly_mul(v_pb_2942_, v___x_2943_);
v___x_2945_ = l_Lean_Grind_Linarith_Poly_combine(v_pa_2941_, v___x_2944_);
return v___x_2945_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__5(lean_object* v_k_2946_, lean_object* v_re_2947_){
_start:
{
lean_object* v___x_2948_; lean_object* v___x_2949_; 
v___x_2948_ = l_Int_toNat(v_k_2946_);
v___x_2949_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_2949_, 0, v___x_2948_);
lean_ctor_set(v___x_2949_, 1, v_re_2947_);
return v___x_2949_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__5___boxed(lean_object* v_k_2950_, lean_object* v_re_2951_){
_start:
{
lean_object* v_res_2952_; 
v_res_2952_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__5(v_k_2950_, v_re_2951_);
lean_dec(v_k_2950_);
return v_res_2952_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10(lean_object* v_e_2953_, lean_object* v_inst_2954_, lean_object* v_____x_2955_){
_start:
{
lean_object* v_fst_2956_; lean_object* v_snd_2957_; lean_object* v___x_2958_; uint8_t v___x_2959_; lean_object* v___x_2960_; 
v_fst_2956_ = lean_ctor_get(v_____x_2955_, 0);
lean_inc(v_fst_2956_);
v_snd_2957_ = lean_ctor_get(v_____x_2955_, 1);
lean_inc(v_snd_2957_);
lean_dec_ref(v_____x_2955_);
v___x_2958_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_2953_, v_fst_2956_);
v___x_2959_ = 1;
v___x_2960_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_2954_, v___x_2958_, v_fst_2956_, v___x_2959_, v_snd_2957_);
return v___x_2960_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10___boxed(lean_object* v_e_2961_, lean_object* v_inst_2962_, lean_object* v_____x_2963_){
_start:
{
lean_object* v_res_2964_; 
v_res_2964_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10(v_e_2961_, v_inst_2962_, v_____x_2963_);
lean_dec_ref(v_e_2961_);
return v_res_2964_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__3(lean_object* v___y_2965_, lean_object* v_toPure_2966_, lean_object* v_a_2967_){
_start:
{
lean_object* v___x_2968_; lean_object* v___x_2969_; 
v___x_2968_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2968_, 0, v_a_2967_);
lean_ctor_set(v___x_2968_, 1, v___y_2965_);
v___x_2969_ = lean_apply_2(v_toPure_2966_, lean_box(0), v___x_2968_);
return v___x_2969_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4(lean_object* v_e_2970_, lean_object* v_inst_2971_, lean_object* v_toPure_2972_, lean_object* v_toBind_2973_, lean_object* v___f_2974_, lean_object* v_fa_2975_, lean_object* v_f_2976_, lean_object* v_a_2977_, lean_object* v_b_2978_, lean_object* v_ra_2979_, lean_object* v_rb_2980_, lean_object* v_h_u2081_2981_, lean_object* v_h_u2082_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_){
_start:
{
lean_object* v___x_2985_; lean_object* v___x_2986_; lean_object* v___f_2987_; lean_object* v___x_2988_; lean_object* v___x_2989_; 
v___x_2985_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed), 16, 9);
lean_closure_set(v___x_2985_, 0, v_e_2970_);
lean_closure_set(v___x_2985_, 1, v_fa_2975_);
lean_closure_set(v___x_2985_, 2, v_f_2976_);
lean_closure_set(v___x_2985_, 3, v_a_2977_);
lean_closure_set(v___x_2985_, 4, v_b_2978_);
lean_closure_set(v___x_2985_, 5, v_ra_2979_);
lean_closure_set(v___x_2985_, 6, v_rb_2980_);
lean_closure_set(v___x_2985_, 7, lean_box(0));
lean_closure_set(v___x_2985_, 8, lean_box(0));
v___x_2986_ = lean_apply_2(v_inst_2971_, lean_box(0), v___x_2985_);
v___f_2987_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__3), 3, 2);
lean_closure_set(v___f_2987_, 0, v___y_2984_);
lean_closure_set(v___f_2987_, 1, v_toPure_2972_);
lean_inc(v_toBind_2973_);
v___x_2988_ = lean_apply_4(v_toBind_2973_, lean_box(0), lean_box(0), v___x_2986_, v___f_2987_);
v___x_2989_ = lean_apply_4(v_toBind_2973_, lean_box(0), lean_box(0), v___x_2988_, v___f_2974_);
return v___x_2989_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4___boxed(lean_object* v_e_2990_, lean_object* v_inst_2991_, lean_object* v_toPure_2992_, lean_object* v_toBind_2993_, lean_object* v___f_2994_, lean_object* v_fa_2995_, lean_object* v_f_2996_, lean_object* v_a_2997_, lean_object* v_b_2998_, lean_object* v_ra_2999_, lean_object* v_rb_3000_, lean_object* v_h_u2081_3001_, lean_object* v_h_u2082_3002_, lean_object* v___y_3003_, lean_object* v___y_3004_){
_start:
{
lean_object* v_res_3005_; 
v_res_3005_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4(v_e_2990_, v_inst_2991_, v_toPure_2992_, v_toBind_2993_, v___f_2994_, v_fa_2995_, v_f_2996_, v_a_2997_, v_b_2998_, v_ra_2999_, v_rb_3000_, v_h_u2081_3001_, v_h_u2082_3002_, v___y_3003_, v___y_3004_);
lean_dec_ref(v___y_3003_);
return v_res_3005_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__9(lean_object* v_a_3006_, lean_object* v_b_3007_){
_start:
{
lean_object* v___x_3008_; 
v___x_3008_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_3008_, 0, v_a_3006_);
lean_ctor_set(v___x_3008_, 1, v_b_3007_);
return v___x_3008_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25(lean_object* v_toPure_3009_, lean_object* v_toBind_3010_, lean_object* v___x_3011_, lean_object* v___y_3012_, lean_object* v___y_3013_){
_start:
{
lean_object* v___f_3014_; lean_object* v___x_3015_; 
v___f_3014_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__3), 3, 2);
lean_closure_set(v___f_3014_, 0, v___y_3013_);
lean_closure_set(v___f_3014_, 1, v_toPure_3009_);
v___x_3015_ = lean_apply_4(v_toBind_3010_, lean_box(0), lean_box(0), v___x_3011_, v___f_3014_);
return v___x_3015_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25___boxed(lean_object* v_toPure_3016_, lean_object* v_toBind_3017_, lean_object* v___x_3018_, lean_object* v___y_3019_, lean_object* v___y_3020_){
_start:
{
lean_object* v_res_3021_; 
v_res_3021_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25(v_toPure_3016_, v_toBind_3017_, v___x_3018_, v___y_3019_, v___y_3020_);
lean_dec_ref(v___y_3019_);
return v_res_3021_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17(lean_object* v_snd_3022_, lean_object* v_toPure_3023_, lean_object* v_a_3024_){
_start:
{
lean_object* v___x_3025_; lean_object* v___x_3026_; 
v___x_3025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3025_, 0, v_a_3024_);
lean_ctor_set(v___x_3025_, 1, v_snd_3022_);
v___x_3026_ = lean_apply_2(v_toPure_3023_, lean_box(0), v___x_3025_);
return v___x_3026_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__38(lean_object* v_e_3027_, lean_object* v_fn_3028_, lean_object* v_arg_3029_, lean_object* v_inst_3030_, lean_object* v_toPure_3031_, lean_object* v_toBind_3032_, lean_object* v___f_3033_, lean_object* v_____x_3034_){
_start:
{
lean_object* v_fst_3035_; lean_object* v_snd_3036_; lean_object* v___x_3037_; lean_object* v___x_3038_; lean_object* v___f_3039_; lean_object* v___x_3040_; lean_object* v___x_3041_; 
v_fst_3035_ = lean_ctor_get(v_____x_3034_, 0);
lean_inc(v_fst_3035_);
v_snd_3036_ = lean_ctor_get(v_____x_3034_, 1);
lean_inc(v_snd_3036_);
lean_dec_ref(v_____x_3034_);
v___x_3037_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkCongrArg___boxed), 12, 5);
lean_closure_set(v___x_3037_, 0, v_e_3027_);
lean_closure_set(v___x_3037_, 1, v_fn_3028_);
lean_closure_set(v___x_3037_, 2, v_arg_3029_);
lean_closure_set(v___x_3037_, 3, v_fst_3035_);
lean_closure_set(v___x_3037_, 4, lean_box(0));
v___x_3038_ = lean_apply_2(v_inst_3030_, lean_box(0), v___x_3037_);
v___f_3039_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3039_, 0, v_snd_3036_);
lean_closure_set(v___f_3039_, 1, v_toPure_3031_);
lean_inc(v_toBind_3032_);
v___x_3040_ = lean_apply_4(v_toBind_3032_, lean_box(0), lean_box(0), v___x_3038_, v___f_3039_);
v___x_3041_ = lean_apply_4(v_toBind_3032_, lean_box(0), lean_box(0), v___x_3040_, v___f_3033_);
return v___x_3041_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13(lean_object* v_snd_3042_, lean_object* v_toPure_3043_, lean_object* v_a_3044_){
_start:
{
lean_object* v___x_3045_; lean_object* v___x_3046_; 
v___x_3045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3045_, 0, v_a_3044_);
lean_ctor_set(v___x_3045_, 1, v_snd_3042_);
v___x_3046_ = lean_apply_2(v_toPure_3043_, lean_box(0), v___x_3045_);
return v___x_3046_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44(lean_object* v_inst_3047_, lean_object* v_inst_3048_, lean_object* v_a_3049_, uint8_t v___x_3050_, lean_object* v_toPure_3051_, lean_object* v_e_3052_, lean_object* v_toBind_3053_, lean_object* v___f_3054_, lean_object* v_____x_3055_){
_start:
{
lean_object* v_fst_3056_; 
v_fst_3056_ = lean_ctor_get(v_____x_3055_, 0);
if (lean_obj_tag(v_fst_3056_) == 1)
{
lean_object* v_snd_3057_; lean_object* v___x_3059_; uint8_t v_isShared_3060_; uint8_t v_isSharedCheck_3073_; 
lean_inc_ref(v_fst_3056_);
lean_dec(v___f_3054_);
lean_dec(v_toBind_3053_);
lean_dec_ref(v_e_3052_);
v_snd_3057_ = lean_ctor_get(v_____x_3055_, 1);
v_isSharedCheck_3073_ = !lean_is_exclusive(v_____x_3055_);
if (v_isSharedCheck_3073_ == 0)
{
lean_object* v_unused_3074_; 
v_unused_3074_ = lean_ctor_get(v_____x_3055_, 0);
lean_dec(v_unused_3074_);
v___x_3059_ = v_____x_3055_;
v_isShared_3060_ = v_isSharedCheck_3073_;
goto v_resetjp_3058_;
}
else
{
lean_inc(v_snd_3057_);
lean_dec(v_____x_3055_);
v___x_3059_ = lean_box(0);
v_isShared_3060_ = v_isSharedCheck_3073_;
goto v_resetjp_3058_;
}
v_resetjp_3058_:
{
lean_object* v_val_3061_; lean_object* v___x_3062_; uint8_t v___x_3063_; 
v_val_3061_ = lean_ctor_get(v_fst_3056_, 0);
lean_inc(v_val_3061_);
lean_dec_ref_known(v_fst_3056_, 1);
v___x_3062_ = lean_unsigned_to_nat(0u);
v___x_3063_ = lean_nat_dec_eq(v_val_3061_, v___x_3062_);
if (v___x_3063_ == 0)
{
lean_object* v___x_3064_; 
lean_del_object(v___x_3059_);
lean_dec(v_toPure_3051_);
v___x_3064_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_numeralNode___redArg(v_inst_3047_, v_inst_3048_, v_val_3061_, v_a_3049_, v_snd_3057_);
return v___x_3064_;
}
else
{
lean_object* v___x_3065_; lean_object* v___x_3066_; lean_object* v___x_3067_; lean_object* v___x_3068_; lean_object* v___x_3070_; 
lean_dec(v_val_3061_);
lean_dec(v_inst_3048_);
lean_dec_ref(v_inst_3047_);
v___x_3065_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3065_, 0, v___x_3050_);
lean_ctor_set_uint8(v___x_3065_, 1, v___x_3050_);
v___x_3066_ = lean_box(0);
v___x_3067_ = lean_box(0);
v___x_3068_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3068_, 0, v___x_3065_);
lean_ctor_set(v___x_3068_, 1, v___x_3066_);
lean_ctor_set(v___x_3068_, 2, v___x_3067_);
lean_ctor_set_uint8(v___x_3068_, sizeof(void*)*3, v___x_3050_);
if (v_isShared_3060_ == 0)
{
lean_ctor_set(v___x_3059_, 0, v___x_3068_);
v___x_3070_ = v___x_3059_;
goto v_reusejp_3069_;
}
else
{
lean_object* v_reuseFailAlloc_3072_; 
v_reuseFailAlloc_3072_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3072_, 0, v___x_3068_);
lean_ctor_set(v_reuseFailAlloc_3072_, 1, v_snd_3057_);
v___x_3070_ = v_reuseFailAlloc_3072_;
goto v_reusejp_3069_;
}
v_reusejp_3069_:
{
lean_object* v___x_3071_; 
v___x_3071_ = lean_apply_2(v_toPure_3051_, lean_box(0), v___x_3070_);
return v___x_3071_;
}
}
}
}
else
{
lean_object* v_snd_3075_; lean_object* v___x_3076_; lean_object* v___x_3077_; lean_object* v___f_3078_; lean_object* v___x_3079_; lean_object* v___x_3080_; 
lean_dec_ref(v_inst_3047_);
v_snd_3075_ = lean_ctor_get(v_____x_3055_, 1);
lean_inc(v_snd_3075_);
lean_dec_ref(v_____x_3055_);
v___x_3076_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_3076_, 0, v_e_3052_);
v___x_3077_ = lean_apply_2(v_inst_3048_, lean_box(0), v___x_3076_);
v___f_3078_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_3078_, 0, v_snd_3075_);
lean_closure_set(v___f_3078_, 1, v_toPure_3051_);
lean_inc(v_toBind_3053_);
v___x_3079_ = lean_apply_4(v_toBind_3053_, lean_box(0), lean_box(0), v___x_3077_, v___f_3078_);
v___x_3080_ = lean_apply_4(v_toBind_3053_, lean_box(0), lean_box(0), v___x_3079_, v___f_3054_);
return v___x_3080_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44___boxed(lean_object* v_inst_3081_, lean_object* v_inst_3082_, lean_object* v_a_3083_, lean_object* v___x_3084_, lean_object* v_toPure_3085_, lean_object* v_e_3086_, lean_object* v_toBind_3087_, lean_object* v___f_3088_, lean_object* v_____x_3089_){
_start:
{
uint8_t v___x_18966__boxed_3090_; lean_object* v_res_3091_; 
v___x_18966__boxed_3090_ = lean_unbox(v___x_3084_);
v_res_3091_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44(v_inst_3081_, v_inst_3082_, v_a_3083_, v___x_18966__boxed_3090_, v_toPure_3085_, v_e_3086_, v_toBind_3087_, v___f_3088_, v_____x_3089_);
lean_dec_ref(v_a_3083_);
return v_res_3091_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0(void){
_start:
{
lean_object* v___x_3092_; lean_object* v___f_3093_; 
v___x_3092_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___f_3093_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_3093_, 0, v___x_3092_);
return v___f_3093_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41(lean_object* v___f_3096_, lean_object* v_a_3097_, lean_object* v_toBind_3098_, lean_object* v___f_3099_, lean_object* v_arg_3100_, lean_object* v_fst_3101_, uint8_t v___x_3102_, lean_object* v_toPure_3103_, lean_object* v_____x_3104_){
_start:
{
lean_object* v_fst_3105_; lean_object* v_snd_3106_; lean_object* v___x_3108_; uint8_t v_isShared_3109_; uint8_t v_isSharedCheck_3129_; 
v_fst_3105_ = lean_ctor_get(v_____x_3104_, 0);
v_snd_3106_ = lean_ctor_get(v_____x_3104_, 1);
v_isSharedCheck_3129_ = !lean_is_exclusive(v_____x_3104_);
if (v_isSharedCheck_3129_ == 0)
{
v___x_3108_ = v_____x_3104_;
v_isShared_3109_ = v_isSharedCheck_3129_;
goto v_resetjp_3107_;
}
else
{
lean_inc(v_snd_3106_);
lean_inc(v_fst_3105_);
lean_dec(v_____x_3104_);
v___x_3108_ = lean_box(0);
v_isShared_3109_ = v_isSharedCheck_3129_;
goto v_resetjp_3107_;
}
v_resetjp_3107_:
{
lean_object* v___f_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; uint8_t v___x_3116_; 
v___f_3113_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__0);
v___x_3114_ = l_Lean_Expr_rawNatLit_x3f(v_arg_3100_);
v___x_3115_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___closed__1));
v___x_3116_ = l_instBEqOption_beq___redArg(v___f_3113_, v___x_3114_, v___x_3115_);
if (v___x_3116_ == 0)
{
lean_del_object(v___x_3108_);
lean_dec(v_fst_3105_);
lean_dec(v_toPure_3103_);
goto v___jp_3110_;
}
else
{
lean_object* v_zeroNum_3117_; size_t v___x_3118_; size_t v___x_3119_; uint8_t v___x_3120_; 
v_zeroNum_3117_ = lean_ctor_get(v_fst_3101_, 6);
v___x_3118_ = lean_ptr_addr(v_zeroNum_3117_);
v___x_3119_ = lean_ptr_addr(v_fst_3105_);
lean_dec(v_fst_3105_);
v___x_3120_ = lean_usize_dec_eq(v___x_3118_, v___x_3119_);
if (v___x_3120_ == 0)
{
lean_del_object(v___x_3108_);
lean_dec(v_toPure_3103_);
goto v___jp_3110_;
}
else
{
lean_object* v___x_3121_; lean_object* v___x_3122_; lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3126_; 
lean_dec(v___f_3099_);
lean_dec(v_toBind_3098_);
lean_dec(v___f_3096_);
v___x_3121_ = lean_alloc_ctor(0, 0, 2);
lean_ctor_set_uint8(v___x_3121_, 0, v___x_3102_);
lean_ctor_set_uint8(v___x_3121_, 1, v___x_3102_);
v___x_3122_ = lean_box(0);
v___x_3123_ = lean_box(0);
v___x_3124_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3124_, 0, v___x_3121_);
lean_ctor_set(v___x_3124_, 1, v___x_3122_);
lean_ctor_set(v___x_3124_, 2, v___x_3123_);
lean_ctor_set_uint8(v___x_3124_, sizeof(void*)*3, v___x_3102_);
if (v_isShared_3109_ == 0)
{
lean_ctor_set(v___x_3108_, 0, v___x_3124_);
v___x_3126_ = v___x_3108_;
goto v_reusejp_3125_;
}
else
{
lean_object* v_reuseFailAlloc_3128_; 
v_reuseFailAlloc_3128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3128_, 0, v___x_3124_);
lean_ctor_set(v_reuseFailAlloc_3128_, 1, v_snd_3106_);
v___x_3126_ = v_reuseFailAlloc_3128_;
goto v_reusejp_3125_;
}
v_reusejp_3125_:
{
lean_object* v___x_3127_; 
v___x_3127_ = lean_apply_2(v_toPure_3103_, lean_box(0), v___x_3126_);
return v___x_3127_;
}
}
}
v___jp_3110_:
{
lean_object* v___x_3111_; lean_object* v___x_3112_; 
lean_inc_ref(v_a_3097_);
v___x_3111_ = lean_apply_2(v___f_3096_, v_a_3097_, v_snd_3106_);
v___x_3112_ = lean_apply_4(v_toBind_3098_, lean_box(0), lean_box(0), v___x_3111_, v___f_3099_);
return v___x_3112_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___boxed(lean_object* v___f_3130_, lean_object* v_a_3131_, lean_object* v_toBind_3132_, lean_object* v___f_3133_, lean_object* v_arg_3134_, lean_object* v_fst_3135_, lean_object* v___x_3136_, lean_object* v_toPure_3137_, lean_object* v_____x_3138_){
_start:
{
uint8_t v___x_19041__boxed_3139_; lean_object* v_res_3140_; 
v___x_19041__boxed_3139_ = lean_unbox(v___x_3136_);
v_res_3140_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41(v___f_3130_, v_a_3131_, v_toBind_3132_, v___f_3133_, v_arg_3134_, v_fst_3135_, v___x_19041__boxed_3139_, v_toPure_3137_, v_____x_3138_);
lean_dec_ref(v_fst_3135_);
lean_dec_ref(v_a_3131_);
return v_res_3140_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36(lean_object* v_inst_3141_, lean_object* v_e_3142_, uint8_t v___x_3143_, lean_object* v_____x_3144_){
_start:
{
lean_object* v_fst_3145_; lean_object* v_snd_3146_; lean_object* v___x_3147_; 
v_fst_3145_ = lean_ctor_get(v_____x_3144_, 0);
lean_inc(v_fst_3145_);
v_snd_3146_ = lean_ctor_get(v_____x_3144_, 1);
lean_inc(v_snd_3146_);
lean_dec_ref(v_____x_3144_);
v___x_3147_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3141_, v_e_3142_, v_fst_3145_, v___x_3143_, v_snd_3146_);
return v___x_3147_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36___boxed(lean_object* v_inst_3148_, lean_object* v_e_3149_, lean_object* v___x_3150_, lean_object* v_____x_3151_){
_start:
{
uint8_t v___x_19108__boxed_3152_; lean_object* v_res_3153_; 
v___x_19108__boxed_3152_ = lean_unbox(v___x_3150_);
v_res_3153_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36(v_inst_3148_, v_e_3149_, v___x_19108__boxed_3152_, v_____x_3151_);
return v_res_3153_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35(lean_object* v___f_3154_, lean_object* v___y_3155_, lean_object* v_____x_3156_){
_start:
{
lean_object* v_fst_3157_; lean_object* v_snd_3158_; lean_object* v___x_3159_; 
v_fst_3157_ = lean_ctor_get(v_____x_3156_, 0);
lean_inc(v_fst_3157_);
v_snd_3158_ = lean_ctor_get(v_____x_3156_, 1);
lean_inc(v_snd_3158_);
lean_dec_ref(v_____x_3156_);
lean_inc_ref(v___y_3155_);
v___x_3159_ = lean_apply_3(v___f_3154_, v_fst_3157_, v___y_3155_, v_snd_3158_);
return v___x_3159_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35___boxed(lean_object* v___f_3160_, lean_object* v___y_3161_, lean_object* v_____x_3162_){
_start:
{
lean_object* v_res_3163_; 
v_res_3163_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35(v___f_3160_, v___y_3161_, v_____x_3162_);
lean_dec_ref(v___y_3161_);
return v_res_3163_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37(lean_object* v_fst_3164_, uint8_t v___x_3165_, lean_object* v_toPure_3166_, lean_object* v_____x_3167_){
_start:
{
lean_object* v_fst_3168_; lean_object* v_snd_3169_; lean_object* v___x_3171_; uint8_t v_isShared_3172_; uint8_t v_isSharedCheck_3190_; 
v_fst_3168_ = lean_ctor_get(v_____x_3167_, 0);
v_snd_3169_ = lean_ctor_get(v_____x_3167_, 1);
v_isSharedCheck_3190_ = !lean_is_exclusive(v_____x_3167_);
if (v_isSharedCheck_3190_ == 0)
{
v___x_3171_ = v_____x_3167_;
v_isShared_3172_ = v_isSharedCheck_3190_;
goto v_resetjp_3170_;
}
else
{
lean_inc(v_snd_3169_);
lean_inc(v_fst_3168_);
lean_dec(v_____x_3167_);
v___x_3171_ = lean_box(0);
v_isShared_3172_ = v_isSharedCheck_3190_;
goto v_resetjp_3170_;
}
v_resetjp_3170_:
{
lean_object* v_re_3173_; lean_object* v_p_3174_; lean_object* v___x_3176_; uint8_t v_isShared_3177_; uint8_t v_isSharedCheck_3188_; 
v_re_3173_ = lean_ctor_get(v_fst_3164_, 1);
v_p_3174_ = lean_ctor_get(v_fst_3164_, 2);
v_isSharedCheck_3188_ = !lean_is_exclusive(v_fst_3164_);
if (v_isSharedCheck_3188_ == 0)
{
lean_object* v_unused_3189_; 
v_unused_3189_ = lean_ctor_get(v_fst_3164_, 0);
lean_dec(v_unused_3189_);
v___x_3176_ = v_fst_3164_;
v_isShared_3177_ = v_isSharedCheck_3188_;
goto v_resetjp_3175_;
}
else
{
lean_inc(v_p_3174_);
lean_inc(v_re_3173_);
lean_dec(v_fst_3164_);
v___x_3176_ = lean_box(0);
v_isShared_3177_ = v_isSharedCheck_3188_;
goto v_resetjp_3175_;
}
v_resetjp_3175_:
{
lean_object* v___x_3178_; lean_object* v___x_3179_; lean_object* v___x_3180_; lean_object* v___x_3182_; 
v___x_3178_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_3178_, 0, v_re_3173_);
v___x_3179_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__10);
v___x_3180_ = l_Lean_Grind_Linarith_Poly_mul(v_p_3174_, v___x_3179_);
if (v_isShared_3177_ == 0)
{
lean_ctor_set(v___x_3176_, 2, v___x_3180_);
lean_ctor_set(v___x_3176_, 1, v___x_3178_);
lean_ctor_set(v___x_3176_, 0, v_fst_3168_);
v___x_3182_ = v___x_3176_;
goto v_reusejp_3181_;
}
else
{
lean_object* v_reuseFailAlloc_3187_; 
v_reuseFailAlloc_3187_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3187_, 0, v_fst_3168_);
lean_ctor_set(v_reuseFailAlloc_3187_, 1, v___x_3178_);
lean_ctor_set(v_reuseFailAlloc_3187_, 2, v___x_3180_);
v___x_3182_ = v_reuseFailAlloc_3187_;
goto v_reusejp_3181_;
}
v_reusejp_3181_:
{
lean_object* v___x_3184_; 
lean_ctor_set_uint8(v___x_3182_, sizeof(void*)*3, v___x_3165_);
if (v_isShared_3172_ == 0)
{
lean_ctor_set(v___x_3171_, 0, v___x_3182_);
v___x_3184_ = v___x_3171_;
goto v_reusejp_3183_;
}
else
{
lean_object* v_reuseFailAlloc_3186_; 
v_reuseFailAlloc_3186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3186_, 0, v___x_3182_);
lean_ctor_set(v_reuseFailAlloc_3186_, 1, v_snd_3169_);
v___x_3184_ = v_reuseFailAlloc_3186_;
goto v_reusejp_3183_;
}
v_reusejp_3183_:
{
lean_object* v___x_3185_; 
v___x_3185_ = lean_apply_2(v_toPure_3166_, lean_box(0), v___x_3184_);
return v___x_3185_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37___boxed(lean_object* v_fst_3191_, lean_object* v___x_3192_, lean_object* v_toPure_3193_, lean_object* v_____x_3194_){
_start:
{
uint8_t v___x_19142__boxed_3195_; lean_object* v_res_3196_; 
v___x_19142__boxed_3195_ = lean_unbox(v___x_3192_);
v_res_3196_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37(v_fst_3191_, v___x_19142__boxed_3195_, v_toPure_3193_, v_____x_3194_);
return v_res_3196_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__26(lean_object* v_snd_3197_, lean_object* v_toPure_3198_, lean_object* v_a_3199_){
_start:
{
lean_object* v___x_3200_; lean_object* v___x_3201_; 
v___x_3200_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3200_, 0, v_a_3199_);
lean_ctor_set(v___x_3200_, 1, v_snd_3197_);
v___x_3201_ = lean_apply_2(v_toPure_3198_, lean_box(0), v___x_3200_);
return v___x_3201_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__42(lean_object* v_toPure_3202_, lean_object* v_toBind_3203_, lean_object* v___x_3204_, lean_object* v___f_3205_, lean_object* v_fst_3206_, lean_object* v_e_3207_, lean_object* v_fn_3208_, lean_object* v_arg_3209_, lean_object* v_inst_3210_, lean_object* v___f_3211_, lean_object* v_____x_3212_){
_start:
{
lean_object* v_fst_3213_; uint8_t v___x_3214_; 
v_fst_3213_ = lean_ctor_get(v_____x_3212_, 0);
v___x_3214_ = lean_unbox(v_fst_3213_);
if (v___x_3214_ == 0)
{
lean_object* v_snd_3215_; lean_object* v___f_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; 
lean_dec(v___f_3211_);
lean_dec(v_inst_3210_);
lean_dec_ref(v_arg_3209_);
lean_dec_ref(v_fn_3208_);
lean_dec_ref(v_e_3207_);
lean_dec_ref(v_fst_3206_);
v_snd_3215_ = lean_ctor_get(v_____x_3212_, 1);
lean_inc(v_snd_3215_);
lean_dec_ref(v_____x_3212_);
v___f_3216_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__26), 3, 2);
lean_closure_set(v___f_3216_, 0, v_snd_3215_);
lean_closure_set(v___f_3216_, 1, v_toPure_3202_);
lean_inc(v_toBind_3203_);
v___x_3217_ = lean_apply_4(v_toBind_3203_, lean_box(0), lean_box(0), v___x_3204_, v___f_3216_);
v___x_3218_ = lean_apply_4(v_toBind_3203_, lean_box(0), lean_box(0), v___x_3217_, v___f_3205_);
return v___x_3218_;
}
else
{
lean_object* v_snd_3219_; lean_object* v_r_3220_; lean_object* v___x_3221_; lean_object* v___x_3222_; lean_object* v___f_3223_; lean_object* v___x_3224_; lean_object* v___x_3225_; 
lean_dec(v___f_3205_);
lean_dec(v___x_3204_);
v_snd_3219_ = lean_ctor_get(v_____x_3212_, 1);
lean_inc(v_snd_3219_);
lean_dec_ref(v_____x_3212_);
v_r_3220_ = lean_ctor_get(v_fst_3206_, 0);
lean_inc_ref(v_r_3220_);
lean_dec_ref(v_fst_3206_);
v___x_3221_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkCongrArg___boxed), 12, 5);
lean_closure_set(v___x_3221_, 0, v_e_3207_);
lean_closure_set(v___x_3221_, 1, v_fn_3208_);
lean_closure_set(v___x_3221_, 2, v_arg_3209_);
lean_closure_set(v___x_3221_, 3, v_r_3220_);
lean_closure_set(v___x_3221_, 4, lean_box(0));
v___x_3222_ = lean_apply_2(v_inst_3210_, lean_box(0), v___x_3221_);
v___f_3223_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3223_, 0, v_snd_3219_);
lean_closure_set(v___f_3223_, 1, v_toPure_3202_);
lean_inc(v_toBind_3203_);
v___x_3224_ = lean_apply_4(v_toBind_3203_, lean_box(0), lean_box(0), v___x_3222_, v___f_3223_);
v___x_3225_ = lean_apply_4(v_toBind_3203_, lean_box(0), lean_box(0), v___x_3224_, v___f_3211_);
return v___x_3225_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39(lean_object* v_inst_3226_, lean_object* v_inst_3227_, lean_object* v_inst_3228_, lean_object* v_arg_3229_, lean_object* v_fst_3230_, lean_object* v_a_3231_, lean_object* v_toBind_3232_, lean_object* v___f_3233_, lean_object* v_____x_3234_){
_start:
{
lean_object* v_snd_3235_; lean_object* v___x_3236_; lean_object* v___x_3237_; 
v_snd_3235_ = lean_ctor_get(v_____x_3234_, 1);
lean_inc(v_snd_3235_);
lean_dec_ref(v_____x_3234_);
v___x_3236_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3226_, v_inst_3227_, v_inst_3228_, v_arg_3229_, v_fst_3230_, v_a_3231_, v_snd_3235_);
v___x_3237_ = lean_apply_4(v_toBind_3232_, lean_box(0), lean_box(0), v___x_3236_, v___f_3233_);
return v___x_3237_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39___boxed(lean_object* v_inst_3238_, lean_object* v_inst_3239_, lean_object* v_inst_3240_, lean_object* v_arg_3241_, lean_object* v_fst_3242_, lean_object* v_a_3243_, lean_object* v_toBind_3244_, lean_object* v___f_3245_, lean_object* v_____x_3246_){
_start:
{
lean_object* v_res_3247_; 
v_res_3247_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39(v_inst_3238_, v_inst_3239_, v_inst_3240_, v_arg_3241_, v_fst_3242_, v_a_3243_, v_toBind_3244_, v___f_3245_, v_____x_3246_);
lean_dec_ref(v_a_3243_);
return v_res_3247_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40(uint8_t v___x_3248_, lean_object* v_toPure_3249_, lean_object* v_inst_3250_, lean_object* v_inst_3251_, lean_object* v_inst_3252_, lean_object* v_arg_3253_, lean_object* v_a_3254_, lean_object* v_toBind_3255_, lean_object* v___f_3256_, lean_object* v___x_3257_, lean_object* v_e_3258_, lean_object* v_fn_3259_, lean_object* v_val_3260_, lean_object* v_____x_3261_){
_start:
{
lean_object* v_fst_3262_; lean_object* v_snd_3263_; lean_object* v___x_3264_; lean_object* v___f_3265_; lean_object* v___f_3266_; lean_object* v___f_3267_; lean_object* v___x_3268_; lean_object* v___x_3269_; 
v_fst_3262_ = lean_ctor_get(v_____x_3261_, 0);
lean_inc_n(v_fst_3262_, 3);
v_snd_3263_ = lean_ctor_get(v_____x_3261_, 1);
lean_inc(v_snd_3263_);
lean_dec_ref(v_____x_3261_);
v___x_3264_ = lean_box(v___x_3248_);
lean_inc(v_toPure_3249_);
v___f_3265_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__37___boxed), 4, 3);
lean_closure_set(v___f_3265_, 0, v_fst_3262_);
lean_closure_set(v___f_3265_, 1, v___x_3264_);
lean_closure_set(v___f_3265_, 2, v_toPure_3249_);
lean_inc_n(v_toBind_3255_, 2);
lean_inc_ref(v_a_3254_);
lean_inc_ref(v_arg_3253_);
lean_inc_n(v_inst_3251_, 2);
lean_inc_ref(v_inst_3250_);
v___f_3266_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__39___boxed), 9, 8);
lean_closure_set(v___f_3266_, 0, v_inst_3250_);
lean_closure_set(v___f_3266_, 1, v_inst_3251_);
lean_closure_set(v___f_3266_, 2, v_inst_3252_);
lean_closure_set(v___f_3266_, 3, v_arg_3253_);
lean_closure_set(v___f_3266_, 4, v_fst_3262_);
lean_closure_set(v___f_3266_, 5, v_a_3254_);
lean_closure_set(v___f_3266_, 6, v_toBind_3255_);
lean_closure_set(v___f_3266_, 7, v___f_3256_);
lean_inc_ref(v_fn_3259_);
v___f_3267_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__42), 11, 10);
lean_closure_set(v___f_3267_, 0, v_toPure_3249_);
lean_closure_set(v___f_3267_, 1, v_toBind_3255_);
lean_closure_set(v___f_3267_, 2, v___x_3257_);
lean_closure_set(v___f_3267_, 3, v___f_3266_);
lean_closure_set(v___f_3267_, 4, v_fst_3262_);
lean_closure_set(v___f_3267_, 5, v_e_3258_);
lean_closure_set(v___f_3267_, 6, v_fn_3259_);
lean_closure_set(v___f_3267_, 7, v_arg_3253_);
lean_closure_set(v___f_3267_, 8, v_inst_3251_);
lean_closure_set(v___f_3267_, 9, v___f_3265_);
v___x_3268_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_3250_, v_inst_3251_, v_val_3260_, v_fn_3259_, v_snd_3263_);
v___x_3269_ = lean_apply_4(v_toBind_3255_, lean_box(0), lean_box(0), v___x_3268_, v___f_3267_);
return v___x_3269_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40___boxed(lean_object* v___x_3270_, lean_object* v_toPure_3271_, lean_object* v_inst_3272_, lean_object* v_inst_3273_, lean_object* v_inst_3274_, lean_object* v_arg_3275_, lean_object* v_a_3276_, lean_object* v_toBind_3277_, lean_object* v___f_3278_, lean_object* v___x_3279_, lean_object* v_e_3280_, lean_object* v_fn_3281_, lean_object* v_val_3282_, lean_object* v_____x_3283_){
_start:
{
uint8_t v___x_19268__boxed_3284_; lean_object* v_res_3285_; 
v___x_19268__boxed_3284_ = lean_unbox(v___x_3270_);
v_res_3285_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40(v___x_19268__boxed_3284_, v_toPure_3271_, v_inst_3272_, v_inst_3273_, v_inst_3274_, v_arg_3275_, v_a_3276_, v_toBind_3277_, v___f_3278_, v___x_3279_, v_e_3280_, v_fn_3281_, v_val_3282_, v_____x_3283_);
lean_dec_ref(v_a_3276_);
return v_res_3285_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__12(lean_object* v_expr_3286_, lean_object* v_inst_3287_, lean_object* v_inst_3288_, lean_object* v_e_3289_, lean_object* v_fst_3290_, lean_object* v_____x_3291_){
_start:
{
lean_object* v_fst_3292_; lean_object* v_snd_3293_; uint8_t v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; 
v_fst_3292_ = lean_ctor_get(v_____x_3291_, 0);
lean_inc(v_fst_3292_);
v_snd_3293_ = lean_ctor_get(v_____x_3291_, 1);
lean_inc(v_snd_3293_);
lean_dec_ref(v_____x_3291_);
v___x_3294_ = 0;
lean_inc_ref(v_expr_3286_);
v___x_3295_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_3295_, 0, v_expr_3286_);
lean_ctor_set(v___x_3295_, 1, v_fst_3292_);
lean_ctor_set_uint8(v___x_3295_, sizeof(void*)*2, v___x_3294_);
lean_ctor_set_uint8(v___x_3295_, sizeof(void*)*2 + 1, v___x_3294_);
v___x_3296_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_3287_, v_inst_3288_, v_e_3289_, v_expr_3286_, v___x_3295_, v_fst_3290_, v_snd_3293_);
return v___x_3296_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__14(lean_object* v_expr_3297_, lean_object* v_inst_3298_, lean_object* v_inst_3299_, lean_object* v_e_3300_, lean_object* v_toPure_3301_, lean_object* v_toBind_3302_, lean_object* v_____x_3303_){
_start:
{
lean_object* v_fst_3304_; lean_object* v_snd_3305_; lean_object* v___f_3306_; lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v___f_3309_; lean_object* v___x_3310_; lean_object* v___x_3311_; 
v_fst_3304_ = lean_ctor_get(v_____x_3303_, 0);
lean_inc(v_fst_3304_);
v_snd_3305_ = lean_ctor_get(v_____x_3303_, 1);
lean_inc(v_snd_3305_);
lean_dec_ref(v_____x_3303_);
lean_inc(v_inst_3299_);
lean_inc_ref(v_expr_3297_);
v___f_3306_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__12), 6, 5);
lean_closure_set(v___f_3306_, 0, v_expr_3297_);
lean_closure_set(v___f_3306_, 1, v_inst_3298_);
lean_closure_set(v___f_3306_, 2, v_inst_3299_);
lean_closure_set(v___f_3306_, 3, v_e_3300_);
lean_closure_set(v___f_3306_, 4, v_fst_3304_);
v___x_3307_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_mkEqRefl___boxed), 8, 1);
lean_closure_set(v___x_3307_, 0, v_expr_3297_);
v___x_3308_ = lean_apply_2(v_inst_3299_, lean_box(0), v___x_3307_);
v___f_3309_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_3309_, 0, v_snd_3305_);
lean_closure_set(v___f_3309_, 1, v_toPure_3301_);
lean_inc(v_toBind_3302_);
v___x_3310_ = lean_apply_4(v_toBind_3302_, lean_box(0), lean_box(0), v___x_3308_, v___f_3309_);
v___x_3311_ = lean_apply_4(v_toBind_3302_, lean_box(0), lean_box(0), v___x_3310_, v___f_3306_);
return v___x_3311_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15(lean_object* v___f_3312_, lean_object* v_fn_3313_, lean_object* v_fn_3314_, lean_object* v_arg_3315_, lean_object* v_arg_3316_, lean_object* v_fst_3317_, lean_object* v___y_3318_, lean_object* v_____x_3319_){
_start:
{
lean_object* v_fst_3320_; lean_object* v_snd_3321_; lean_object* v___x_3322_; 
v_fst_3320_ = lean_ctor_get(v_____x_3319_, 0);
lean_inc(v_fst_3320_);
v_snd_3321_ = lean_ctor_get(v_____x_3319_, 1);
lean_inc(v_snd_3321_);
lean_dec_ref(v_____x_3319_);
lean_inc_ref(v___y_3318_);
v___x_3322_ = lean_apply_10(v___f_3312_, v_fn_3313_, v_fn_3314_, v_arg_3315_, v_arg_3316_, v_fst_3317_, v_fst_3320_, lean_box(0), lean_box(0), v___y_3318_, v_snd_3321_);
return v___x_3322_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15___boxed(lean_object* v___f_3323_, lean_object* v_fn_3324_, lean_object* v_fn_3325_, lean_object* v_arg_3326_, lean_object* v_arg_3327_, lean_object* v_fst_3328_, lean_object* v___y_3329_, lean_object* v_____x_3330_){
_start:
{
lean_object* v_res_3331_; 
v_res_3331_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15(v___f_3323_, v_fn_3324_, v_fn_3325_, v_arg_3326_, v_arg_3327_, v_fst_3328_, v___y_3329_, v_____x_3330_);
lean_dec_ref(v___y_3329_);
return v_res_3331_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27(lean_object* v___f_3332_, lean_object* v_fn_3333_, lean_object* v_fn_3334_, lean_object* v_arg_3335_, lean_object* v_arg_3336_, lean_object* v___y_3337_, lean_object* v_inst_3338_, lean_object* v_inst_3339_, lean_object* v_inst_3340_, lean_object* v_fst_3341_, lean_object* v_toBind_3342_, lean_object* v_____x_3343_){
_start:
{
lean_object* v_fst_3344_; lean_object* v_snd_3345_; lean_object* v___f_3346_; lean_object* v___x_3347_; lean_object* v___x_3348_; 
v_fst_3344_ = lean_ctor_get(v_____x_3343_, 0);
lean_inc(v_fst_3344_);
v_snd_3345_ = lean_ctor_get(v_____x_3343_, 1);
lean_inc(v_snd_3345_);
lean_dec_ref(v_____x_3343_);
lean_inc_ref(v___y_3337_);
lean_inc_ref(v_arg_3336_);
v___f_3346_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15___boxed), 8, 7);
lean_closure_set(v___f_3346_, 0, v___f_3332_);
lean_closure_set(v___f_3346_, 1, v_fn_3333_);
lean_closure_set(v___f_3346_, 2, v_fn_3334_);
lean_closure_set(v___f_3346_, 3, v_arg_3335_);
lean_closure_set(v___f_3346_, 4, v_arg_3336_);
lean_closure_set(v___f_3346_, 5, v_fst_3344_);
lean_closure_set(v___f_3346_, 6, v___y_3337_);
v___x_3347_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3338_, v_inst_3339_, v_inst_3340_, v_arg_3336_, v_fst_3341_, v___y_3337_, v_snd_3345_);
v___x_3348_ = lean_apply_4(v_toBind_3342_, lean_box(0), lean_box(0), v___x_3347_, v___f_3346_);
return v___x_3348_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27___boxed(lean_object* v___f_3349_, lean_object* v_fn_3350_, lean_object* v_fn_3351_, lean_object* v_arg_3352_, lean_object* v_arg_3353_, lean_object* v___y_3354_, lean_object* v_inst_3355_, lean_object* v_inst_3356_, lean_object* v_inst_3357_, lean_object* v_fst_3358_, lean_object* v_toBind_3359_, lean_object* v_____x_3360_){
_start:
{
lean_object* v_res_3361_; 
v_res_3361_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27(v___f_3349_, v_fn_3350_, v_fn_3351_, v_arg_3352_, v_arg_3353_, v___y_3354_, v_inst_3355_, v_inst_3356_, v_inst_3357_, v_fst_3358_, v_toBind_3359_, v_____x_3360_);
lean_dec_ref(v___y_3354_);
return v_res_3361_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__28(lean_object* v___x_3362_, lean_object* v___x_3363_, lean_object* v_toPure_3364_, lean_object* v_____x_3365_){
_start:
{
lean_object* v_fst_3366_; lean_object* v_snd_3367_; lean_object* v___x_3369_; uint8_t v_isShared_3370_; uint8_t v_isSharedCheck_3377_; 
v_fst_3366_ = lean_ctor_get(v_____x_3365_, 0);
v_snd_3367_ = lean_ctor_get(v_____x_3365_, 1);
v_isSharedCheck_3377_ = !lean_is_exclusive(v_____x_3365_);
if (v_isSharedCheck_3377_ == 0)
{
v___x_3369_ = v_____x_3365_;
v_isShared_3370_ = v_isSharedCheck_3377_;
goto v_resetjp_3368_;
}
else
{
lean_inc(v_snd_3367_);
lean_inc(v_fst_3366_);
lean_dec(v_____x_3365_);
v___x_3369_ = lean_box(0);
v_isShared_3370_ = v_isSharedCheck_3377_;
goto v_resetjp_3368_;
}
v_resetjp_3368_:
{
uint8_t v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3374_; 
v___x_3371_ = 0;
v___x_3372_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3372_, 0, v_fst_3366_);
lean_ctor_set(v___x_3372_, 1, v___x_3362_);
lean_ctor_set(v___x_3372_, 2, v___x_3363_);
lean_ctor_set_uint8(v___x_3372_, sizeof(void*)*3, v___x_3371_);
if (v_isShared_3370_ == 0)
{
lean_ctor_set(v___x_3369_, 0, v___x_3372_);
v___x_3374_ = v___x_3369_;
goto v_reusejp_3373_;
}
else
{
lean_object* v_reuseFailAlloc_3376_; 
v_reuseFailAlloc_3376_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3376_, 0, v___x_3372_);
lean_ctor_set(v_reuseFailAlloc_3376_, 1, v_snd_3367_);
v___x_3374_ = v_reuseFailAlloc_3376_;
goto v_reusejp_3373_;
}
v_reusejp_3373_:
{
lean_object* v___x_3375_; 
v___x_3375_ = lean_apply_2(v_toPure_3364_, lean_box(0), v___x_3374_);
return v___x_3375_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31(lean_object* v___x_3378_, lean_object* v_inst_3379_, lean_object* v_inst_3380_, lean_object* v_inst_3381_, lean_object* v_arg_3382_, lean_object* v_fst_3383_, lean_object* v___y_3384_, lean_object* v_toBind_3385_, lean_object* v___f_3386_, lean_object* v_e_3387_, lean_object* v_fn_3388_, lean_object* v_fn_3389_, lean_object* v_arg_3390_, lean_object* v_r_3391_, lean_object* v_r_3392_, lean_object* v_toPure_3393_, lean_object* v___f_3394_, lean_object* v_____x_3395_){
_start:
{
lean_object* v_fst_3396_; lean_object* v_snd_3397_; lean_object* v_maxTerms_3398_; lean_object* v___x_3399_; uint8_t v___x_3400_; 
v_fst_3396_ = lean_ctor_get(v_____x_3395_, 0);
lean_inc(v_fst_3396_);
v_snd_3397_ = lean_ctor_get(v_____x_3395_, 1);
lean_inc(v_snd_3397_);
lean_dec_ref(v_____x_3395_);
v_maxTerms_3398_ = lean_ctor_get(v_fst_3396_, 3);
lean_inc(v_maxTerms_3398_);
lean_dec(v_fst_3396_);
v___x_3399_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_polyLength(v___x_3378_);
v___x_3400_ = lean_nat_dec_le(v___x_3399_, v_maxTerms_3398_);
lean_dec(v_maxTerms_3398_);
lean_dec(v___x_3399_);
if (v___x_3400_ == 0)
{
lean_object* v___x_3401_; lean_object* v___x_3402_; 
lean_dec(v___f_3394_);
lean_dec(v_toPure_3393_);
lean_dec_ref(v_r_3392_);
lean_dec_ref(v_r_3391_);
lean_dec_ref(v_arg_3390_);
lean_dec_ref(v_fn_3389_);
lean_dec_ref(v_fn_3388_);
lean_dec_ref(v_e_3387_);
v___x_3401_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3379_, v_inst_3380_, v_inst_3381_, v_arg_3382_, v_fst_3383_, v___y_3384_, v_snd_3397_);
v___x_3402_ = lean_apply_4(v_toBind_3385_, lean_box(0), lean_box(0), v___x_3401_, v___f_3386_);
return v___x_3402_;
}
else
{
lean_object* v___x_3403_; lean_object* v___x_3404_; lean_object* v___f_3405_; lean_object* v___x_3406_; lean_object* v___x_3407_; 
lean_dec(v___f_3386_);
lean_dec_ref(v_fst_3383_);
lean_dec(v_inst_3381_);
lean_dec_ref(v_inst_3379_);
v___x_3403_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed), 16, 9);
lean_closure_set(v___x_3403_, 0, v_e_3387_);
lean_closure_set(v___x_3403_, 1, v_fn_3388_);
lean_closure_set(v___x_3403_, 2, v_fn_3389_);
lean_closure_set(v___x_3403_, 3, v_arg_3382_);
lean_closure_set(v___x_3403_, 4, v_arg_3390_);
lean_closure_set(v___x_3403_, 5, v_r_3391_);
lean_closure_set(v___x_3403_, 6, v_r_3392_);
lean_closure_set(v___x_3403_, 7, lean_box(0));
lean_closure_set(v___x_3403_, 8, lean_box(0));
v___x_3404_ = lean_apply_2(v_inst_3380_, lean_box(0), v___x_3403_);
v___f_3405_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3405_, 0, v_snd_3397_);
lean_closure_set(v___f_3405_, 1, v_toPure_3393_);
lean_inc(v_toBind_3385_);
v___x_3406_ = lean_apply_4(v_toBind_3385_, lean_box(0), lean_box(0), v___x_3404_, v___f_3405_);
v___x_3407_ = lean_apply_4(v_toBind_3385_, lean_box(0), lean_box(0), v___x_3406_, v___f_3394_);
return v___x_3407_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31___boxed(lean_object** _args){
lean_object* v___x_3408_ = _args[0];
lean_object* v_inst_3409_ = _args[1];
lean_object* v_inst_3410_ = _args[2];
lean_object* v_inst_3411_ = _args[3];
lean_object* v_arg_3412_ = _args[4];
lean_object* v_fst_3413_ = _args[5];
lean_object* v___y_3414_ = _args[6];
lean_object* v_toBind_3415_ = _args[7];
lean_object* v___f_3416_ = _args[8];
lean_object* v_e_3417_ = _args[9];
lean_object* v_fn_3418_ = _args[10];
lean_object* v_fn_3419_ = _args[11];
lean_object* v_arg_3420_ = _args[12];
lean_object* v_r_3421_ = _args[13];
lean_object* v_r_3422_ = _args[14];
lean_object* v_toPure_3423_ = _args[15];
lean_object* v___f_3424_ = _args[16];
lean_object* v_____x_3425_ = _args[17];
_start:
{
lean_object* v_res_3426_; 
v_res_3426_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31(v___x_3408_, v_inst_3409_, v_inst_3410_, v_inst_3411_, v_arg_3412_, v_fst_3413_, v___y_3414_, v_toBind_3415_, v___f_3416_, v_e_3417_, v_fn_3418_, v_fn_3419_, v_arg_3420_, v_r_3421_, v_r_3422_, v_toPure_3423_, v___f_3424_, v_____x_3425_);
lean_dec_ref(v___y_3414_);
lean_dec(v___x_3408_);
return v_res_3426_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30(lean_object* v_toPure_3427_, lean_object* v_toBind_3428_, lean_object* v___x_3429_, lean_object* v___f_3430_, lean_object* v_fst_3431_, lean_object* v_fst_3432_, lean_object* v_mk_3433_, lean_object* v_op_3434_, lean_object* v_inst_3435_, lean_object* v_inst_3436_, lean_object* v_inst_3437_, lean_object* v_arg_3438_, lean_object* v___y_3439_, lean_object* v___f_3440_, lean_object* v_e_3441_, lean_object* v_fn_3442_, lean_object* v_fn_3443_, lean_object* v_arg_3444_, lean_object* v_____x_3445_){
_start:
{
lean_object* v_fst_3446_; uint8_t v___x_3447_; 
v_fst_3446_ = lean_ctor_get(v_____x_3445_, 0);
v___x_3447_ = lean_unbox(v_fst_3446_);
if (v___x_3447_ == 0)
{
lean_object* v_snd_3448_; lean_object* v___f_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; 
lean_dec_ref(v_arg_3444_);
lean_dec_ref(v_fn_3443_);
lean_dec_ref(v_fn_3442_);
lean_dec_ref(v_e_3441_);
lean_dec(v___f_3440_);
lean_dec_ref(v_arg_3438_);
lean_dec(v_inst_3437_);
lean_dec(v_inst_3436_);
lean_dec_ref(v_inst_3435_);
lean_dec_ref(v_op_3434_);
lean_dec_ref(v_mk_3433_);
lean_dec_ref(v_fst_3432_);
lean_dec_ref(v_fst_3431_);
v_snd_3448_ = lean_ctor_get(v_____x_3445_, 1);
lean_inc(v_snd_3448_);
lean_dec_ref(v_____x_3445_);
v___f_3449_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__26), 3, 2);
lean_closure_set(v___f_3449_, 0, v_snd_3448_);
lean_closure_set(v___f_3449_, 1, v_toPure_3427_);
lean_inc(v_toBind_3428_);
v___x_3450_ = lean_apply_4(v_toBind_3428_, lean_box(0), lean_box(0), v___x_3429_, v___f_3449_);
v___x_3451_ = lean_apply_4(v_toBind_3428_, lean_box(0), lean_box(0), v___x_3450_, v___f_3430_);
return v___x_3451_;
}
else
{
lean_object* v_snd_3452_; lean_object* v___x_3454_; uint8_t v_isShared_3455_; uint8_t v_isSharedCheck_3471_; 
lean_dec(v___f_3430_);
lean_dec(v___x_3429_);
v_snd_3452_ = lean_ctor_get(v_____x_3445_, 1);
v_isSharedCheck_3471_ = !lean_is_exclusive(v_____x_3445_);
if (v_isSharedCheck_3471_ == 0)
{
lean_object* v_unused_3472_; 
v_unused_3472_ = lean_ctor_get(v_____x_3445_, 0);
lean_dec(v_unused_3472_);
v___x_3454_ = v_____x_3445_;
v_isShared_3455_ = v_isSharedCheck_3471_;
goto v_resetjp_3453_;
}
else
{
lean_inc(v_snd_3452_);
lean_dec(v_____x_3445_);
v___x_3454_ = lean_box(0);
v_isShared_3455_ = v_isSharedCheck_3471_;
goto v_resetjp_3453_;
}
v_resetjp_3453_:
{
lean_object* v_r_3456_; lean_object* v_re_3457_; lean_object* v_p_3458_; lean_object* v_r_3459_; lean_object* v_re_3460_; lean_object* v_p_3461_; lean_object* v___x_3462_; lean_object* v___x_3463_; lean_object* v___f_3464_; lean_object* v___f_3465_; lean_object* v___x_3467_; 
v_r_3456_ = lean_ctor_get(v_fst_3431_, 0);
lean_inc_ref(v_r_3456_);
v_re_3457_ = lean_ctor_get(v_fst_3431_, 1);
v_p_3458_ = lean_ctor_get(v_fst_3431_, 2);
v_r_3459_ = lean_ctor_get(v_fst_3432_, 0);
lean_inc_ref(v_r_3459_);
v_re_3460_ = lean_ctor_get(v_fst_3432_, 1);
lean_inc(v_re_3460_);
v_p_3461_ = lean_ctor_get(v_fst_3432_, 2);
lean_inc(v_p_3461_);
lean_dec_ref(v_fst_3432_);
lean_inc(v_re_3457_);
v___x_3462_ = lean_apply_2(v_mk_3433_, v_re_3457_, v_re_3460_);
lean_inc(v_p_3458_);
v___x_3463_ = lean_apply_2(v_op_3434_, v_p_3458_, v_p_3461_);
lean_inc_n(v_toPure_3427_, 2);
lean_inc(v___x_3463_);
v___f_3464_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__28), 4, 3);
lean_closure_set(v___f_3464_, 0, v___x_3462_);
lean_closure_set(v___f_3464_, 1, v___x_3463_);
lean_closure_set(v___f_3464_, 2, v_toPure_3427_);
lean_inc(v_toBind_3428_);
lean_inc_ref(v___y_3439_);
v___f_3465_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__31___boxed), 18, 17);
lean_closure_set(v___f_3465_, 0, v___x_3463_);
lean_closure_set(v___f_3465_, 1, v_inst_3435_);
lean_closure_set(v___f_3465_, 2, v_inst_3436_);
lean_closure_set(v___f_3465_, 3, v_inst_3437_);
lean_closure_set(v___f_3465_, 4, v_arg_3438_);
lean_closure_set(v___f_3465_, 5, v_fst_3431_);
lean_closure_set(v___f_3465_, 6, v___y_3439_);
lean_closure_set(v___f_3465_, 7, v_toBind_3428_);
lean_closure_set(v___f_3465_, 8, v___f_3440_);
lean_closure_set(v___f_3465_, 9, v_e_3441_);
lean_closure_set(v___f_3465_, 10, v_fn_3442_);
lean_closure_set(v___f_3465_, 11, v_fn_3443_);
lean_closure_set(v___f_3465_, 12, v_arg_3444_);
lean_closure_set(v___f_3465_, 13, v_r_3456_);
lean_closure_set(v___f_3465_, 14, v_r_3459_);
lean_closure_set(v___f_3465_, 15, v_toPure_3427_);
lean_closure_set(v___f_3465_, 16, v___f_3464_);
lean_inc(v_snd_3452_);
if (v_isShared_3455_ == 0)
{
lean_ctor_set(v___x_3454_, 0, v_snd_3452_);
v___x_3467_ = v___x_3454_;
goto v_reusejp_3466_;
}
else
{
lean_object* v_reuseFailAlloc_3470_; 
v_reuseFailAlloc_3470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3470_, 0, v_snd_3452_);
lean_ctor_set(v_reuseFailAlloc_3470_, 1, v_snd_3452_);
v___x_3467_ = v_reuseFailAlloc_3470_;
goto v_reusejp_3466_;
}
v_reusejp_3466_:
{
lean_object* v___x_3468_; lean_object* v___x_3469_; 
v___x_3468_ = lean_apply_2(v_toPure_3427_, lean_box(0), v___x_3467_);
v___x_3469_ = lean_apply_4(v_toBind_3428_, lean_box(0), lean_box(0), v___x_3468_, v___f_3465_);
return v___x_3469_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30___boxed(lean_object** _args){
lean_object* v_toPure_3473_ = _args[0];
lean_object* v_toBind_3474_ = _args[1];
lean_object* v___x_3475_ = _args[2];
lean_object* v___f_3476_ = _args[3];
lean_object* v_fst_3477_ = _args[4];
lean_object* v_fst_3478_ = _args[5];
lean_object* v_mk_3479_ = _args[6];
lean_object* v_op_3480_ = _args[7];
lean_object* v_inst_3481_ = _args[8];
lean_object* v_inst_3482_ = _args[9];
lean_object* v_inst_3483_ = _args[10];
lean_object* v_arg_3484_ = _args[11];
lean_object* v___y_3485_ = _args[12];
lean_object* v___f_3486_ = _args[13];
lean_object* v_e_3487_ = _args[14];
lean_object* v_fn_3488_ = _args[15];
lean_object* v_fn_3489_ = _args[16];
lean_object* v_arg_3490_ = _args[17];
lean_object* v_____x_3491_ = _args[18];
_start:
{
lean_object* v_res_3492_; 
v_res_3492_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30(v_toPure_3473_, v_toBind_3474_, v___x_3475_, v___f_3476_, v_fst_3477_, v_fst_3478_, v_mk_3479_, v_op_3480_, v_inst_3481_, v_inst_3482_, v_inst_3483_, v_arg_3484_, v___y_3485_, v___f_3486_, v_e_3487_, v_fn_3488_, v_fn_3489_, v_arg_3490_, v_____x_3491_);
lean_dec_ref(v___y_3485_);
return v_res_3492_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29(lean_object* v_inst_3493_, lean_object* v_inst_3494_, lean_object* v_inst_3495_, lean_object* v_arg_3496_, lean_object* v_fst_3497_, lean_object* v___y_3498_, lean_object* v_toBind_3499_, lean_object* v___f_3500_, lean_object* v_____x_3501_){
_start:
{
lean_object* v_snd_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; 
v_snd_3502_ = lean_ctor_get(v_____x_3501_, 1);
lean_inc(v_snd_3502_);
lean_dec_ref(v_____x_3501_);
v___x_3503_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3493_, v_inst_3494_, v_inst_3495_, v_arg_3496_, v_fst_3497_, v___y_3498_, v_snd_3502_);
v___x_3504_ = lean_apply_4(v_toBind_3499_, lean_box(0), lean_box(0), v___x_3503_, v___f_3500_);
return v___x_3504_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29___boxed(lean_object* v_inst_3505_, lean_object* v_inst_3506_, lean_object* v_inst_3507_, lean_object* v_arg_3508_, lean_object* v_fst_3509_, lean_object* v___y_3510_, lean_object* v_toBind_3511_, lean_object* v___f_3512_, lean_object* v_____x_3513_){
_start:
{
lean_object* v_res_3514_; 
v_res_3514_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29(v_inst_3505_, v_inst_3506_, v_inst_3507_, v_arg_3508_, v_fst_3509_, v___y_3510_, v_toBind_3511_, v___f_3512_, v_____x_3513_);
lean_dec_ref(v___y_3510_);
return v_res_3514_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32(lean_object* v___f_3515_, lean_object* v_fn_3516_, lean_object* v_fn_3517_, lean_object* v_arg_3518_, lean_object* v_arg_3519_, lean_object* v___y_3520_, lean_object* v_inst_3521_, lean_object* v_inst_3522_, lean_object* v_inst_3523_, lean_object* v_toBind_3524_, lean_object* v_fst_3525_, lean_object* v_toPure_3526_, lean_object* v___x_3527_, lean_object* v_mk_3528_, lean_object* v_op_3529_, lean_object* v_e_3530_, lean_object* v_fn_3531_, lean_object* v_____x_3532_){
_start:
{
lean_object* v_fst_3533_; lean_object* v_snd_3534_; lean_object* v___f_3535_; lean_object* v___f_3536_; lean_object* v___f_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; 
v_fst_3533_ = lean_ctor_get(v_____x_3532_, 0);
lean_inc_n(v_fst_3533_, 2);
v_snd_3534_ = lean_ctor_get(v_____x_3532_, 1);
lean_inc(v_snd_3534_);
lean_dec_ref(v_____x_3532_);
lean_inc_n(v_toBind_3524_, 3);
lean_inc_n(v_inst_3523_, 2);
lean_inc_n(v_inst_3522_, 3);
lean_inc_ref_n(v_inst_3521_, 3);
lean_inc_ref_n(v___y_3520_, 3);
lean_inc_ref(v_arg_3519_);
lean_inc_ref_n(v_arg_3518_, 2);
lean_inc_ref_n(v_fn_3517_, 2);
lean_inc_ref(v_fn_3516_);
v___f_3535_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__27___boxed), 12, 11);
lean_closure_set(v___f_3535_, 0, v___f_3515_);
lean_closure_set(v___f_3535_, 1, v_fn_3516_);
lean_closure_set(v___f_3535_, 2, v_fn_3517_);
lean_closure_set(v___f_3535_, 3, v_arg_3518_);
lean_closure_set(v___f_3535_, 4, v_arg_3519_);
lean_closure_set(v___f_3535_, 5, v___y_3520_);
lean_closure_set(v___f_3535_, 6, v_inst_3521_);
lean_closure_set(v___f_3535_, 7, v_inst_3522_);
lean_closure_set(v___f_3535_, 8, v_inst_3523_);
lean_closure_set(v___f_3535_, 9, v_fst_3533_);
lean_closure_set(v___f_3535_, 10, v_toBind_3524_);
lean_inc_ref(v___f_3535_);
lean_inc_ref(v_fst_3525_);
v___f_3536_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__29___boxed), 9, 8);
lean_closure_set(v___f_3536_, 0, v_inst_3521_);
lean_closure_set(v___f_3536_, 1, v_inst_3522_);
lean_closure_set(v___f_3536_, 2, v_inst_3523_);
lean_closure_set(v___f_3536_, 3, v_arg_3518_);
lean_closure_set(v___f_3536_, 4, v_fst_3525_);
lean_closure_set(v___f_3536_, 5, v___y_3520_);
lean_closure_set(v___f_3536_, 6, v_toBind_3524_);
lean_closure_set(v___f_3536_, 7, v___f_3535_);
v___f_3537_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__30___boxed), 19, 18);
lean_closure_set(v___f_3537_, 0, v_toPure_3526_);
lean_closure_set(v___f_3537_, 1, v_toBind_3524_);
lean_closure_set(v___f_3537_, 2, v___x_3527_);
lean_closure_set(v___f_3537_, 3, v___f_3536_);
lean_closure_set(v___f_3537_, 4, v_fst_3525_);
lean_closure_set(v___f_3537_, 5, v_fst_3533_);
lean_closure_set(v___f_3537_, 6, v_mk_3528_);
lean_closure_set(v___f_3537_, 7, v_op_3529_);
lean_closure_set(v___f_3537_, 8, v_inst_3521_);
lean_closure_set(v___f_3537_, 9, v_inst_3522_);
lean_closure_set(v___f_3537_, 10, v_inst_3523_);
lean_closure_set(v___f_3537_, 11, v_arg_3518_);
lean_closure_set(v___f_3537_, 12, v___y_3520_);
lean_closure_set(v___f_3537_, 13, v___f_3535_);
lean_closure_set(v___f_3537_, 14, v_e_3530_);
lean_closure_set(v___f_3537_, 15, v_fn_3516_);
lean_closure_set(v___f_3537_, 16, v_fn_3517_);
lean_closure_set(v___f_3537_, 17, v_arg_3519_);
v___x_3538_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_3521_, v_inst_3522_, v_fn_3531_, v_fn_3517_, v_snd_3534_);
v___x_3539_ = lean_apply_4(v_toBind_3524_, lean_box(0), lean_box(0), v___x_3538_, v___f_3537_);
return v___x_3539_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32___boxed(lean_object** _args){
lean_object* v___f_3540_ = _args[0];
lean_object* v_fn_3541_ = _args[1];
lean_object* v_fn_3542_ = _args[2];
lean_object* v_arg_3543_ = _args[3];
lean_object* v_arg_3544_ = _args[4];
lean_object* v___y_3545_ = _args[5];
lean_object* v_inst_3546_ = _args[6];
lean_object* v_inst_3547_ = _args[7];
lean_object* v_inst_3548_ = _args[8];
lean_object* v_toBind_3549_ = _args[9];
lean_object* v_fst_3550_ = _args[10];
lean_object* v_toPure_3551_ = _args[11];
lean_object* v___x_3552_ = _args[12];
lean_object* v_mk_3553_ = _args[13];
lean_object* v_op_3554_ = _args[14];
lean_object* v_e_3555_ = _args[15];
lean_object* v_fn_3556_ = _args[16];
lean_object* v_____x_3557_ = _args[17];
_start:
{
lean_object* v_res_3558_; 
v_res_3558_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32(v___f_3540_, v_fn_3541_, v_fn_3542_, v_arg_3543_, v_arg_3544_, v___y_3545_, v_inst_3546_, v_inst_3547_, v_inst_3548_, v_toBind_3549_, v_fst_3550_, v_toPure_3551_, v___x_3552_, v_mk_3553_, v_op_3554_, v_e_3555_, v_fn_3556_, v_____x_3557_);
lean_dec_ref(v___y_3545_);
return v_res_3558_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__20(lean_object* v_inst_3559_, lean_object* v_inst_3560_, lean_object* v_e_3561_, lean_object* v___x_3562_, lean_object* v_fst_3563_, lean_object* v_____x_3564_){
_start:
{
lean_object* v_fst_3565_; lean_object* v_snd_3566_; lean_object* v___x_3567_; 
v_fst_3565_ = lean_ctor_get(v_____x_3564_, 0);
lean_inc(v_fst_3565_);
v_snd_3566_ = lean_ctor_get(v_____x_3564_, 1);
lean_inc(v_snd_3566_);
lean_dec_ref(v_____x_3564_);
v___x_3567_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_chainNode___redArg(v_inst_3559_, v_inst_3560_, v_e_3561_, v___x_3562_, v_fst_3563_, v_fst_3565_, v_snd_3566_);
return v___x_3567_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__16(lean_object* v_mk_3568_, lean_object* v_val_3569_, lean_object* v_re_3570_, lean_object* v_p_3571_, lean_object* v_toPure_3572_, lean_object* v_____x_3573_){
_start:
{
lean_object* v_fst_3574_; lean_object* v_snd_3575_; lean_object* v___x_3577_; uint8_t v_isShared_3578_; uint8_t v_isSharedCheck_3587_; 
v_fst_3574_ = lean_ctor_get(v_____x_3573_, 0);
v_snd_3575_ = lean_ctor_get(v_____x_3573_, 1);
v_isSharedCheck_3587_ = !lean_is_exclusive(v_____x_3573_);
if (v_isSharedCheck_3587_ == 0)
{
v___x_3577_ = v_____x_3573_;
v_isShared_3578_ = v_isSharedCheck_3587_;
goto v_resetjp_3576_;
}
else
{
lean_inc(v_snd_3575_);
lean_inc(v_fst_3574_);
lean_dec(v_____x_3573_);
v___x_3577_ = lean_box(0);
v_isShared_3578_ = v_isSharedCheck_3587_;
goto v_resetjp_3576_;
}
v_resetjp_3576_:
{
lean_object* v___x_3579_; lean_object* v___x_3580_; uint8_t v___x_3581_; lean_object* v___x_3582_; lean_object* v___x_3584_; 
lean_inc(v_val_3569_);
v___x_3579_ = lean_apply_2(v_mk_3568_, v_val_3569_, v_re_3570_);
v___x_3580_ = l_Lean_Grind_Linarith_Poly_mul(v_p_3571_, v_val_3569_);
lean_dec(v_val_3569_);
v___x_3581_ = 0;
v___x_3582_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_3582_, 0, v_fst_3574_);
lean_ctor_set(v___x_3582_, 1, v___x_3579_);
lean_ctor_set(v___x_3582_, 2, v___x_3580_);
lean_ctor_set_uint8(v___x_3582_, sizeof(void*)*3, v___x_3581_);
if (v_isShared_3578_ == 0)
{
lean_ctor_set(v___x_3577_, 0, v___x_3582_);
v___x_3584_ = v___x_3577_;
goto v_reusejp_3583_;
}
else
{
lean_object* v_reuseFailAlloc_3586_; 
v_reuseFailAlloc_3586_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3586_, 0, v___x_3582_);
lean_ctor_set(v_reuseFailAlloc_3586_, 1, v_snd_3575_);
v___x_3584_ = v_reuseFailAlloc_3586_;
goto v_reusejp_3583_;
}
v_reusejp_3583_:
{
lean_object* v___x_3585_; 
v___x_3585_ = lean_apply_2(v_toPure_3572_, lean_box(0), v___x_3584_);
return v___x_3585_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18(lean_object* v_arg_3588_, lean_object* v_fst_3589_, lean_object* v_lit_x3f_3590_, lean_object* v_mk_3591_, lean_object* v_toPure_3592_, lean_object* v_e_3593_, lean_object* v_fn_3594_, lean_object* v_fn_3595_, lean_object* v_arg_3596_, lean_object* v_inst_3597_, lean_object* v_toBind_3598_, lean_object* v_inst_3599_, lean_object* v_inst_3600_, lean_object* v___y_3601_, lean_object* v___f_3602_, lean_object* v_____x_3603_){
_start:
{
lean_object* v_fst_3604_; lean_object* v_snd_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; 
v_fst_3604_ = lean_ctor_get(v_____x_3603_, 0);
lean_inc(v_fst_3604_);
v_snd_3605_ = lean_ctor_get(v_____x_3603_, 1);
lean_inc(v_snd_3605_);
lean_dec_ref(v_____x_3603_);
v___x_3606_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_arg_3588_, v_fst_3589_);
v___x_3607_ = lean_apply_1(v_lit_x3f_3590_, v___x_3606_);
if (lean_obj_tag(v___x_3607_) == 1)
{
lean_object* v_val_3608_; lean_object* v_r_3609_; lean_object* v_re_3610_; lean_object* v_p_3611_; lean_object* v___f_3612_; lean_object* v___x_3613_; lean_object* v___x_3614_; lean_object* v___f_3615_; lean_object* v___x_3616_; lean_object* v___x_3617_; 
lean_dec(v___f_3602_);
lean_dec(v_inst_3600_);
lean_dec_ref(v_inst_3599_);
v_val_3608_ = lean_ctor_get(v___x_3607_, 0);
lean_inc(v_val_3608_);
lean_dec_ref_known(v___x_3607_, 1);
v_r_3609_ = lean_ctor_get(v_fst_3604_, 0);
lean_inc_ref(v_r_3609_);
v_re_3610_ = lean_ctor_get(v_fst_3604_, 1);
lean_inc(v_re_3610_);
v_p_3611_ = lean_ctor_get(v_fst_3604_, 2);
lean_inc(v_p_3611_);
lean_dec(v_fst_3604_);
lean_inc(v_toPure_3592_);
v___f_3612_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__16), 6, 5);
lean_closure_set(v___f_3612_, 0, v_mk_3591_);
lean_closure_set(v___f_3612_, 1, v_val_3608_);
lean_closure_set(v___f_3612_, 2, v_re_3610_);
lean_closure_set(v___f_3612_, 3, v_p_3611_);
lean_closure_set(v___f_3612_, 4, v_toPure_3592_);
v___x_3613_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_congrBin___boxed), 16, 9);
lean_closure_set(v___x_3613_, 0, v_e_3593_);
lean_closure_set(v___x_3613_, 1, v_fn_3594_);
lean_closure_set(v___x_3613_, 2, v_fn_3595_);
lean_closure_set(v___x_3613_, 3, v_arg_3588_);
lean_closure_set(v___x_3613_, 4, v_arg_3596_);
lean_closure_set(v___x_3613_, 5, v_fst_3589_);
lean_closure_set(v___x_3613_, 6, v_r_3609_);
lean_closure_set(v___x_3613_, 7, lean_box(0));
lean_closure_set(v___x_3613_, 8, lean_box(0));
v___x_3614_ = lean_apply_2(v_inst_3597_, lean_box(0), v___x_3613_);
v___f_3615_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3615_, 0, v_snd_3605_);
lean_closure_set(v___f_3615_, 1, v_toPure_3592_);
lean_inc(v_toBind_3598_);
v___x_3616_ = lean_apply_4(v_toBind_3598_, lean_box(0), lean_box(0), v___x_3614_, v___f_3615_);
v___x_3617_ = lean_apply_4(v_toBind_3598_, lean_box(0), lean_box(0), v___x_3616_, v___f_3612_);
return v___x_3617_;
}
else
{
lean_object* v___x_3618_; lean_object* v___x_3619_; 
lean_dec(v___x_3607_);
lean_dec_ref(v_fn_3595_);
lean_dec_ref(v_fn_3594_);
lean_dec_ref(v_e_3593_);
lean_dec(v_toPure_3592_);
lean_dec_ref(v_mk_3591_);
lean_dec_ref(v_fst_3589_);
lean_dec_ref(v_arg_3588_);
v___x_3618_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_3599_, v_inst_3597_, v_inst_3600_, v_arg_3596_, v_fst_3604_, v___y_3601_, v_snd_3605_);
v___x_3619_ = lean_apply_4(v_toBind_3598_, lean_box(0), lean_box(0), v___x_3618_, v___f_3602_);
return v___x_3619_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18___boxed(lean_object* v_arg_3620_, lean_object* v_fst_3621_, lean_object* v_lit_x3f_3622_, lean_object* v_mk_3623_, lean_object* v_toPure_3624_, lean_object* v_e_3625_, lean_object* v_fn_3626_, lean_object* v_fn_3627_, lean_object* v_arg_3628_, lean_object* v_inst_3629_, lean_object* v_toBind_3630_, lean_object* v_inst_3631_, lean_object* v_inst_3632_, lean_object* v___y_3633_, lean_object* v___f_3634_, lean_object* v_____x_3635_){
_start:
{
lean_object* v_res_3636_; 
v_res_3636_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18(v_arg_3620_, v_fst_3621_, v_lit_x3f_3622_, v_mk_3623_, v_toPure_3624_, v_e_3625_, v_fn_3626_, v_fn_3627_, v_arg_3628_, v_inst_3629_, v_toBind_3630_, v_inst_3631_, v_inst_3632_, v___y_3633_, v___f_3634_, v_____x_3635_);
lean_dec_ref(v___y_3633_);
return v_res_3636_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23(lean_object* v_fst_3637_, lean_object* v___f_3638_, lean_object* v_a_3639_, lean_object* v_toBind_3640_, lean_object* v___f_3641_, lean_object* v_toPure_3642_, lean_object* v_____x_3643_){
_start:
{
lean_object* v_fst_3644_; lean_object* v_snd_3645_; lean_object* v___x_3647_; uint8_t v_isShared_3648_; uint8_t v_isSharedCheck_3660_; 
v_fst_3644_ = lean_ctor_get(v_____x_3643_, 0);
v_snd_3645_ = lean_ctor_get(v_____x_3643_, 1);
v_isSharedCheck_3660_ = !lean_is_exclusive(v_____x_3643_);
if (v_isSharedCheck_3660_ == 0)
{
v___x_3647_ = v_____x_3643_;
v_isShared_3648_ = v_isSharedCheck_3660_;
goto v_resetjp_3646_;
}
else
{
lean_inc(v_snd_3645_);
lean_inc(v_fst_3644_);
lean_dec(v_____x_3643_);
v___x_3647_ = lean_box(0);
v_isShared_3648_ = v_isSharedCheck_3660_;
goto v_resetjp_3646_;
}
v_resetjp_3646_:
{
lean_object* v_zeroFn_3649_; size_t v___x_3650_; size_t v___x_3651_; uint8_t v___x_3652_; 
v_zeroFn_3649_ = lean_ctor_get(v_fst_3637_, 7);
v___x_3650_ = lean_ptr_addr(v_zeroFn_3649_);
v___x_3651_ = lean_ptr_addr(v_fst_3644_);
lean_dec(v_fst_3644_);
v___x_3652_ = lean_usize_dec_eq(v___x_3650_, v___x_3651_);
if (v___x_3652_ == 0)
{
lean_object* v___x_3653_; lean_object* v___x_3654_; 
lean_del_object(v___x_3647_);
lean_dec(v_toPure_3642_);
lean_inc_ref(v_a_3639_);
v___x_3653_ = lean_apply_2(v___f_3638_, v_a_3639_, v_snd_3645_);
v___x_3654_ = lean_apply_4(v_toBind_3640_, lean_box(0), lean_box(0), v___x_3653_, v___f_3641_);
return v___x_3654_;
}
else
{
lean_object* v___x_3655_; lean_object* v___x_3657_; 
lean_dec(v___f_3641_);
lean_dec(v_toBind_3640_);
lean_dec(v___f_3638_);
v___x_3655_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__1));
if (v_isShared_3648_ == 0)
{
lean_ctor_set(v___x_3647_, 0, v___x_3655_);
v___x_3657_ = v___x_3647_;
goto v_reusejp_3656_;
}
else
{
lean_object* v_reuseFailAlloc_3659_; 
v_reuseFailAlloc_3659_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3659_, 0, v___x_3655_);
lean_ctor_set(v_reuseFailAlloc_3659_, 1, v_snd_3645_);
v___x_3657_ = v_reuseFailAlloc_3659_;
goto v_reusejp_3656_;
}
v_reusejp_3656_:
{
lean_object* v___x_3658_; 
v___x_3658_ = lean_apply_2(v_toPure_3642_, lean_box(0), v___x_3657_);
return v___x_3658_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23___boxed(lean_object* v_fst_3661_, lean_object* v___f_3662_, lean_object* v_a_3663_, lean_object* v_toBind_3664_, lean_object* v___f_3665_, lean_object* v_toPure_3666_, lean_object* v_____x_3667_){
_start:
{
lean_object* v_res_3668_; 
v_res_3668_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23(v_fst_3661_, v___f_3662_, v_a_3663_, v_toBind_3664_, v___f_3665_, v_toPure_3666_, v_____x_3667_);
lean_dec_ref(v_a_3663_);
lean_dec_ref(v_fst_3661_);
return v_res_3668_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__7(lean_object* v_k_3669_, lean_object* v_a_3670_){
_start:
{
lean_object* v___x_3671_; 
v___x_3671_ = lean_alloc_ctor(6, 2, 0);
lean_ctor_set(v___x_3671_, 0, v_k_3669_);
lean_ctor_set(v___x_3671_, 1, v_a_3670_);
return v___x_3671_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2(lean_object* v___f_3672_, lean_object* v_a_3673_, lean_object* v_____x_3674_){
_start:
{
lean_object* v_fst_3675_; lean_object* v_snd_3676_; lean_object* v___x_3677_; 
v_fst_3675_ = lean_ctor_get(v_____x_3674_, 0);
lean_inc(v_fst_3675_);
v_snd_3676_ = lean_ctor_get(v_____x_3674_, 1);
lean_inc(v_snd_3676_);
lean_dec_ref(v_____x_3674_);
lean_inc_ref(v_a_3673_);
v___x_3677_ = lean_apply_3(v___f_3672_, v_fst_3675_, v_a_3673_, v_snd_3676_);
return v___x_3677_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2___boxed(lean_object* v___f_3678_, lean_object* v_a_3679_, lean_object* v_____x_3680_){
_start:
{
lean_object* v_res_3681_; 
v_res_3681_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2(v___f_3678_, v_a_3679_, v_____x_3680_);
lean_dec_ref(v_a_3679_);
return v_res_3681_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__6(lean_object* v_k_3682_){
_start:
{
lean_object* v___x_3683_; 
v___x_3683_ = l_Lean_Meta_Sym_getNatValue_x3f(v_k_3682_);
if (!lean_is_scalar(v___x_3683_))
{
lean_object* v_val_3685_; lean_object* v___x_3687_; uint8_t v_isShared_3688_; uint8_t v_isSharedCheck_3693_; 
v_val_3685_ = lean_ctor_get(v___x_3683_, 0);
v_isSharedCheck_3693_ = !lean_is_exclusive(v___x_3683_);
if (v_isSharedCheck_3693_ == 0)
{
v___x_3687_ = v___x_3683_;
v_isShared_3688_ = v_isSharedCheck_3693_;
goto v_resetjp_3686_;
}
else
{
lean_inc(v_val_3685_);
lean_dec(v___x_3683_);
v___x_3687_ = lean_box(0);
v_isShared_3688_ = v_isSharedCheck_3693_;
goto v_resetjp_3686_;
}
v_resetjp_3686_:
{
lean_object* v___x_3689_; lean_object* v___x_3691_; 
v___x_3689_ = lean_nat_to_int(v_val_3685_);
if (v_isShared_3688_ == 0)
{
lean_ctor_set(v___x_3687_, 0, v___x_3689_);
v___x_3691_ = v___x_3687_;
goto v_reusejp_3690_;
}
else
{
lean_object* v_reuseFailAlloc_3692_; 
v_reuseFailAlloc_3692_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3692_, 0, v___x_3689_);
v___x_3691_ = v_reuseFailAlloc_3692_;
goto v_reusejp_3690_;
}
v_reusejp_3690_:
{
return v___x_3691_;
}
}
}
else
{
lean_object* v___x_3684_; 
v___x_3684_ = lean_box(0);
return v___x_3684_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__6___boxed(lean_object* v_k_3694_){
_start:
{
lean_object* v_res_3695_; 
v_res_3695_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__6(v_k_3694_);
lean_dec_ref(v_k_3694_);
return v_res_3695_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1(lean_object* v_e_3696_, lean_object* v_inst_3697_, lean_object* v_inst_3698_, lean_object* v_inst_3699_, lean_object* v_simpAtom_3700_, lean_object* v_toBind_3701_, lean_object* v_r_3702_, lean_object* v___y_3703_, lean_object* v___y_3704_){
_start:
{
lean_object* v___x_3705_; size_t v___x_3706_; size_t v___x_3707_; uint8_t v___x_3708_; 
v___x_3705_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_3696_, v_r_3702_);
v___x_3706_ = lean_ptr_addr(v___x_3705_);
v___x_3707_ = lean_ptr_addr(v_e_3696_);
v___x_3708_ = lean_usize_dec_eq(v___x_3706_, v___x_3707_);
if (v___x_3708_ == 0)
{
uint8_t v___x_3709_; 
v___x_3709_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(v___x_3705_);
if (v___x_3709_ == 0)
{
lean_object* v___x_3710_; 
lean_dec(v_toBind_3701_);
lean_dec(v_simpAtom_3700_);
lean_dec(v_inst_3699_);
lean_dec(v_inst_3698_);
lean_dec_ref(v_e_3696_);
v___x_3710_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3697_, v___x_3705_, v_r_3702_, v___x_3709_, v___y_3704_);
return v___x_3710_;
}
else
{
lean_object* v___f_3711_; lean_object* v___x_3712_; lean_object* v___x_3713_; 
lean_inc_ref(v___x_3705_);
lean_inc(v_inst_3698_);
lean_inc_ref(v_inst_3697_);
v___f_3711_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__0), 6, 5);
lean_closure_set(v___f_3711_, 0, v_inst_3697_);
lean_closure_set(v___f_3711_, 1, v_inst_3698_);
lean_closure_set(v___f_3711_, 2, v_e_3696_);
lean_closure_set(v___f_3711_, 3, v___x_3705_);
lean_closure_set(v___f_3711_, 4, v_r_3702_);
v___x_3712_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_3697_, v_inst_3698_, v_inst_3699_, v_simpAtom_3700_, v___x_3705_, v___y_3703_, v___y_3704_);
v___x_3713_ = lean_apply_4(v_toBind_3701_, lean_box(0), lean_box(0), v___x_3712_, v___f_3711_);
return v___x_3713_;
}
}
else
{
uint8_t v___x_3714_; lean_object* v___x_3715_; 
lean_dec(v_toBind_3701_);
lean_dec(v_simpAtom_3700_);
lean_dec(v_inst_3699_);
lean_dec(v_inst_3698_);
lean_dec_ref(v_e_3696_);
v___x_3714_ = 0;
v___x_3715_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3697_, v___x_3705_, v_r_3702_, v___x_3714_, v___y_3704_);
return v___x_3715_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1___boxed(lean_object* v_e_3716_, lean_object* v_inst_3717_, lean_object* v_inst_3718_, lean_object* v_inst_3719_, lean_object* v_simpAtom_3720_, lean_object* v_toBind_3721_, lean_object* v_r_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_){
_start:
{
lean_object* v_res_3725_; 
v_res_3725_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1(v_e_3716_, v_inst_3717_, v_inst_3718_, v_inst_3719_, v_simpAtom_3720_, v_toBind_3721_, v_r_3722_, v___y_3723_, v___y_3724_);
lean_dec_ref(v___y_3723_);
return v_res_3725_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0(void){
_start:
{
lean_object* v___x_3737_; lean_object* v___x_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; 
v___x_3737_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__2));
v___x_3738_ = lean_unsigned_to_nat(11u);
v___x_3739_ = lean_unsigned_to_nat(301u);
v___x_3740_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__1));
v___x_3741_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__0));
v___x_3742_ = l_mkPanicMessageWithDecl(v___x_3741_, v___x_3740_, v___x_3739_, v___x_3738_, v___x_3737_);
return v___x_3742_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19(lean_object* v___f_3743_, lean_object* v_fn_3744_, lean_object* v_fn_3745_, lean_object* v_arg_3746_, lean_object* v_arg_3747_, lean_object* v___y_3748_, lean_object* v_lit_x3f_3749_, lean_object* v_mk_3750_, lean_object* v_toPure_3751_, lean_object* v_e_3752_, lean_object* v_inst_3753_, lean_object* v_toBind_3754_, lean_object* v_inst_3755_, lean_object* v_inst_3756_, lean_object* v_simpAtom_3757_, lean_object* v_____x_3758_){
_start:
{
lean_object* v_fst_3759_; lean_object* v_snd_3760_; lean_object* v___f_3761_; lean_object* v___f_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; 
v_fst_3759_ = lean_ctor_get(v_____x_3758_, 0);
lean_inc_n(v_fst_3759_, 2);
v_snd_3760_ = lean_ctor_get(v_____x_3758_, 1);
lean_inc(v_snd_3760_);
lean_dec_ref(v_____x_3758_);
lean_inc_ref_n(v___y_3748_, 2);
lean_inc_ref_n(v_arg_3747_, 2);
lean_inc_ref(v_arg_3746_);
lean_inc_ref(v_fn_3745_);
lean_inc_ref(v_fn_3744_);
v___f_3761_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__15___boxed), 8, 7);
lean_closure_set(v___f_3761_, 0, v___f_3743_);
lean_closure_set(v___f_3761_, 1, v_fn_3744_);
lean_closure_set(v___f_3761_, 2, v_fn_3745_);
lean_closure_set(v___f_3761_, 3, v_arg_3746_);
lean_closure_set(v___f_3761_, 4, v_arg_3747_);
lean_closure_set(v___f_3761_, 5, v_fst_3759_);
lean_closure_set(v___f_3761_, 6, v___y_3748_);
lean_inc(v_inst_3756_);
lean_inc_ref(v_inst_3755_);
lean_inc(v_toBind_3754_);
lean_inc(v_inst_3753_);
v___f_3762_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__18___boxed), 16, 15);
lean_closure_set(v___f_3762_, 0, v_arg_3746_);
lean_closure_set(v___f_3762_, 1, v_fst_3759_);
lean_closure_set(v___f_3762_, 2, v_lit_x3f_3749_);
lean_closure_set(v___f_3762_, 3, v_mk_3750_);
lean_closure_set(v___f_3762_, 4, v_toPure_3751_);
lean_closure_set(v___f_3762_, 5, v_e_3752_);
lean_closure_set(v___f_3762_, 6, v_fn_3744_);
lean_closure_set(v___f_3762_, 7, v_fn_3745_);
lean_closure_set(v___f_3762_, 8, v_arg_3747_);
lean_closure_set(v___f_3762_, 9, v_inst_3753_);
lean_closure_set(v___f_3762_, 10, v_toBind_3754_);
lean_closure_set(v___f_3762_, 11, v_inst_3755_);
lean_closure_set(v___f_3762_, 12, v_inst_3756_);
lean_closure_set(v___f_3762_, 13, v___y_3748_);
lean_closure_set(v___f_3762_, 14, v___f_3761_);
v___x_3763_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_3755_, v_inst_3753_, v_inst_3756_, v_simpAtom_3757_, v_arg_3747_, v___y_3748_, v_snd_3760_);
v___x_3764_ = lean_apply_4(v_toBind_3754_, lean_box(0), lean_box(0), v___x_3763_, v___f_3762_);
return v___x_3764_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19___boxed(lean_object* v___f_3765_, lean_object* v_fn_3766_, lean_object* v_fn_3767_, lean_object* v_arg_3768_, lean_object* v_arg_3769_, lean_object* v___y_3770_, lean_object* v_lit_x3f_3771_, lean_object* v_mk_3772_, lean_object* v_toPure_3773_, lean_object* v_e_3774_, lean_object* v_inst_3775_, lean_object* v_toBind_3776_, lean_object* v_inst_3777_, lean_object* v_inst_3778_, lean_object* v_simpAtom_3779_, lean_object* v_____x_3780_){
_start:
{
lean_object* v_res_3781_; 
v_res_3781_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19(v___f_3765_, v_fn_3766_, v_fn_3767_, v_arg_3768_, v_arg_3769_, v___y_3770_, v_lit_x3f_3771_, v_mk_3772_, v_toPure_3773_, v_e_3774_, v_inst_3775_, v_toBind_3776_, v_inst_3777_, v_inst_3778_, v_simpAtom_3779_, v_____x_3780_);
lean_dec_ref(v___y_3770_);
return v_res_3781_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21(lean_object* v_e_3782_, lean_object* v_inst_3783_, lean_object* v_inst_3784_, lean_object* v_inst_3785_, lean_object* v_simpAtom_3786_, lean_object* v___y_3787_, lean_object* v_toBind_3788_, uint8_t v_fst_3789_, lean_object* v_____x_3790_){
_start:
{
lean_object* v_fst_3791_; lean_object* v_snd_3792_; lean_object* v___x_3793_; size_t v___x_3794_; size_t v___x_3795_; uint8_t v___x_3796_; 
v_fst_3791_ = lean_ctor_get(v_____x_3790_, 0);
lean_inc(v_fst_3791_);
v_snd_3792_ = lean_ctor_get(v_____x_3790_, 1);
lean_inc(v_snd_3792_);
lean_dec_ref(v_____x_3790_);
v___x_3793_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_e_3782_, v_fst_3791_);
v___x_3794_ = lean_ptr_addr(v___x_3793_);
v___x_3795_ = lean_ptr_addr(v_e_3782_);
v___x_3796_ = lean_usize_dec_eq(v___x_3794_, v___x_3795_);
if (v___x_3796_ == 0)
{
uint8_t v___x_3797_; 
v___x_3797_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInterpreted(v___x_3793_);
if (v___x_3797_ == 0)
{
lean_object* v___x_3798_; 
lean_dec(v_toBind_3788_);
lean_dec(v_simpAtom_3786_);
lean_dec(v_inst_3785_);
lean_dec(v_inst_3784_);
lean_dec_ref(v_e_3782_);
v___x_3798_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3783_, v___x_3793_, v_fst_3791_, v___x_3797_, v_snd_3792_);
return v___x_3798_;
}
else
{
lean_object* v___f_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; 
lean_inc_ref(v___x_3793_);
lean_inc(v_inst_3784_);
lean_inc_ref(v_inst_3783_);
v___f_3799_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__20), 6, 5);
lean_closure_set(v___f_3799_, 0, v_inst_3783_);
lean_closure_set(v___f_3799_, 1, v_inst_3784_);
lean_closure_set(v___f_3799_, 2, v_e_3782_);
lean_closure_set(v___f_3799_, 3, v___x_3793_);
lean_closure_set(v___f_3799_, 4, v_fst_3791_);
v___x_3800_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_3783_, v_inst_3784_, v_inst_3785_, v_simpAtom_3786_, v___x_3793_, v___y_3787_, v_snd_3792_);
v___x_3801_ = lean_apply_4(v_toBind_3788_, lean_box(0), lean_box(0), v___x_3800_, v___f_3799_);
return v___x_3801_;
}
}
else
{
lean_object* v___x_3802_; 
lean_dec(v_toBind_3788_);
lean_dec(v_simpAtom_3786_);
lean_dec(v_inst_3785_);
lean_dec(v_inst_3784_);
lean_dec_ref(v_e_3782_);
v___x_3802_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkAtom___redArg(v_inst_3783_, v___x_3793_, v_fst_3791_, v_fst_3789_, v_snd_3792_);
return v___x_3802_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21___boxed(lean_object* v_e_3803_, lean_object* v_inst_3804_, lean_object* v_inst_3805_, lean_object* v_inst_3806_, lean_object* v_simpAtom_3807_, lean_object* v___y_3808_, lean_object* v_toBind_3809_, lean_object* v_fst_3810_, lean_object* v_____x_3811_){
_start:
{
uint8_t v_fst_20031__boxed_3812_; lean_object* v_res_3813_; 
v_fst_20031__boxed_3812_ = lean_unbox(v_fst_3810_);
v_res_3813_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21(v_e_3803_, v_inst_3804_, v_inst_3805_, v_inst_3806_, v_simpAtom_3807_, v___y_3808_, v_toBind_3809_, v_fst_20031__boxed_3812_, v_____x_3811_);
lean_dec_ref(v___y_3808_);
return v_res_3813_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24(lean_object* v_e_3814_, lean_object* v_inst_3815_, lean_object* v_inst_3816_, lean_object* v_inst_3817_, lean_object* v_simpAtom_3818_, lean_object* v___y_3819_, lean_object* v_toBind_3820_, lean_object* v_toPure_3821_, lean_object* v___x_3822_, lean_object* v_arg_3823_, lean_object* v___f_3824_, lean_object* v_____x_3825_){
_start:
{
lean_object* v_fst_3826_; uint8_t v___x_3827_; 
v_fst_3826_ = lean_ctor_get(v_____x_3825_, 0);
v___x_3827_ = lean_unbox(v_fst_3826_);
if (v___x_3827_ == 0)
{
lean_object* v_snd_3828_; lean_object* v___f_3829_; lean_object* v___f_3830_; lean_object* v___x_3831_; lean_object* v___x_3832_; 
lean_inc(v_fst_3826_);
lean_dec(v___f_3824_);
lean_dec_ref(v_arg_3823_);
v_snd_3828_ = lean_ctor_get(v_____x_3825_, 1);
lean_inc(v_snd_3828_);
lean_dec_ref(v_____x_3825_);
lean_inc_n(v_toBind_3820_, 2);
lean_inc_ref(v___y_3819_);
v___f_3829_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__21___boxed), 9, 8);
lean_closure_set(v___f_3829_, 0, v_e_3814_);
lean_closure_set(v___f_3829_, 1, v_inst_3815_);
lean_closure_set(v___f_3829_, 2, v_inst_3816_);
lean_closure_set(v___f_3829_, 3, v_inst_3817_);
lean_closure_set(v___f_3829_, 4, v_simpAtom_3818_);
lean_closure_set(v___f_3829_, 5, v___y_3819_);
lean_closure_set(v___f_3829_, 6, v_toBind_3820_);
lean_closure_set(v___f_3829_, 7, v_fst_3826_);
v___f_3830_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3830_, 0, v_snd_3828_);
lean_closure_set(v___f_3830_, 1, v_toPure_3821_);
v___x_3831_ = lean_apply_4(v_toBind_3820_, lean_box(0), lean_box(0), v___x_3822_, v___f_3830_);
v___x_3832_ = lean_apply_4(v_toBind_3820_, lean_box(0), lean_box(0), v___x_3831_, v___f_3829_);
return v___x_3832_;
}
else
{
lean_object* v_snd_3833_; lean_object* v___x_3834_; lean_object* v___f_3835_; lean_object* v___x_3836_; lean_object* v___x_3837_; 
lean_dec(v___x_3822_);
lean_dec(v_inst_3817_);
lean_dec(v_inst_3816_);
lean_dec_ref(v_inst_3815_);
lean_dec_ref(v_e_3814_);
v_snd_3833_ = lean_ctor_get(v_____x_3825_, 1);
lean_inc(v_snd_3833_);
lean_dec_ref(v_____x_3825_);
v___x_3834_ = lean_apply_1(v_simpAtom_3818_, v_arg_3823_);
v___f_3835_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__17), 3, 2);
lean_closure_set(v___f_3835_, 0, v_snd_3833_);
lean_closure_set(v___f_3835_, 1, v_toPure_3821_);
lean_inc(v_toBind_3820_);
v___x_3836_ = lean_apply_4(v_toBind_3820_, lean_box(0), lean_box(0), v___x_3834_, v___f_3835_);
v___x_3837_ = lean_apply_4(v_toBind_3820_, lean_box(0), lean_box(0), v___x_3836_, v___f_3824_);
return v___x_3837_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24___boxed(lean_object* v_e_3838_, lean_object* v_inst_3839_, lean_object* v_inst_3840_, lean_object* v_inst_3841_, lean_object* v_simpAtom_3842_, lean_object* v___y_3843_, lean_object* v_toBind_3844_, lean_object* v_toPure_3845_, lean_object* v___x_3846_, lean_object* v_arg_3847_, lean_object* v___f_3848_, lean_object* v_____x_3849_){
_start:
{
lean_object* v_res_3850_; 
v_res_3850_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24(v_e_3838_, v_inst_3839_, v_inst_3840_, v_inst_3841_, v_simpAtom_3842_, v___y_3843_, v_toBind_3844_, v_toPure_3845_, v___x_3846_, v_arg_3847_, v___f_3848_, v_____x_3849_);
lean_dec_ref(v___y_3843_);
return v_res_3850_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22(lean_object* v___f_3851_, lean_object* v_e_3852_, lean_object* v___f_3853_, lean_object* v_toPure_3854_, lean_object* v_inst_3855_, lean_object* v_toBind_3856_, lean_object* v_inst_3857_, lean_object* v_inst_3858_, lean_object* v_simpAtom_3859_, lean_object* v___x_3860_, lean_object* v_fn_3861_, lean_object* v_lit_x3f_3862_, lean_object* v_mk_3863_, lean_object* v___y_3864_, lean_object* v___y_3865_){
_start:
{
if (lean_ptr_tag(v_e_3852_) == 5)
{
lean_object* v_fn_3870_; 
v_fn_3870_ = lean_ctor_get(v_e_3852_, 0);
if (lean_ptr_tag(v_fn_3870_) == 5)
{
lean_object* v_arg_3871_; lean_object* v_fn_3872_; lean_object* v_arg_3873_; lean_object* v___f_3874_; lean_object* v___f_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; 
v_arg_3871_ = lean_ctor_get(v_e_3852_, 1);
v_fn_3872_ = lean_ctor_get(v_fn_3870_, 0);
lean_inc_ref_n(v_fn_3872_, 2);
v_arg_3873_ = lean_ctor_get(v_fn_3870_, 1);
lean_inc_ref_n(v_arg_3873_, 2);
lean_inc(v_simpAtom_3859_);
lean_inc(v_inst_3858_);
lean_inc_ref_n(v_inst_3857_, 2);
lean_inc_n(v_toBind_3856_, 2);
lean_inc_n(v_inst_3855_, 2);
lean_inc_ref(v_e_3852_);
lean_inc(v_toPure_3854_);
lean_inc_ref_n(v___y_3864_, 2);
lean_inc_ref(v_arg_3871_);
lean_inc_ref(v_fn_3870_);
v___f_3874_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__19___boxed), 16, 15);
lean_closure_set(v___f_3874_, 0, v___f_3853_);
lean_closure_set(v___f_3874_, 1, v_fn_3870_);
lean_closure_set(v___f_3874_, 2, v_fn_3872_);
lean_closure_set(v___f_3874_, 3, v_arg_3873_);
lean_closure_set(v___f_3874_, 4, v_arg_3871_);
lean_closure_set(v___f_3874_, 5, v___y_3864_);
lean_closure_set(v___f_3874_, 6, v_lit_x3f_3862_);
lean_closure_set(v___f_3874_, 7, v_mk_3863_);
lean_closure_set(v___f_3874_, 8, v_toPure_3854_);
lean_closure_set(v___f_3874_, 9, v_e_3852_);
lean_closure_set(v___f_3874_, 10, v_inst_3855_);
lean_closure_set(v___f_3874_, 11, v_toBind_3856_);
lean_closure_set(v___f_3874_, 12, v_inst_3857_);
lean_closure_set(v___f_3874_, 13, v_inst_3858_);
lean_closure_set(v___f_3874_, 14, v_simpAtom_3859_);
v___f_3875_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__24___boxed), 12, 11);
lean_closure_set(v___f_3875_, 0, v_e_3852_);
lean_closure_set(v___f_3875_, 1, v_inst_3857_);
lean_closure_set(v___f_3875_, 2, v_inst_3855_);
lean_closure_set(v___f_3875_, 3, v_inst_3858_);
lean_closure_set(v___f_3875_, 4, v_simpAtom_3859_);
lean_closure_set(v___f_3875_, 5, v___y_3864_);
lean_closure_set(v___f_3875_, 6, v_toBind_3856_);
lean_closure_set(v___f_3875_, 7, v_toPure_3854_);
lean_closure_set(v___f_3875_, 8, v___x_3860_);
lean_closure_set(v___f_3875_, 9, v_arg_3873_);
lean_closure_set(v___f_3875_, 10, v___f_3874_);
v___x_3876_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isInst___redArg(v_inst_3857_, v_inst_3855_, v_fn_3861_, v_fn_3872_, v___y_3865_);
v___x_3877_ = lean_apply_4(v_toBind_3856_, lean_box(0), lean_box(0), v___x_3876_, v___f_3875_);
return v___x_3877_;
}
else
{
lean_dec_ref_known(v_e_3852_, 2);
lean_dec_ref(v_mk_3863_);
lean_dec_ref(v_lit_x3f_3862_);
lean_dec_ref(v_fn_3861_);
lean_dec(v___x_3860_);
lean_dec(v_simpAtom_3859_);
lean_dec(v_inst_3858_);
lean_dec_ref(v_inst_3857_);
lean_dec(v_toBind_3856_);
lean_dec(v_inst_3855_);
lean_dec(v_toPure_3854_);
lean_dec(v___f_3853_);
goto v___jp_3866_;
}
}
else
{
lean_dec_ref(v_mk_3863_);
lean_dec_ref(v_lit_x3f_3862_);
lean_dec_ref(v_fn_3861_);
lean_dec(v___x_3860_);
lean_dec(v_simpAtom_3859_);
lean_dec(v_inst_3858_);
lean_dec_ref(v_inst_3857_);
lean_dec(v_toBind_3856_);
lean_dec(v_inst_3855_);
lean_dec(v_toPure_3854_);
lean_dec(v___f_3853_);
lean_dec_ref(v_e_3852_);
goto v___jp_3866_;
}
v___jp_3866_:
{
lean_object* v___x_3867_; lean_object* v___x_18285__overap_3868_; lean_object* v___x_3869_; 
v___x_3867_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___closed__0);
v___x_18285__overap_3868_ = l_panic___redArg(v___f_3851_, v___x_3867_);
lean_inc_ref(v___y_3864_);
v___x_3869_ = lean_apply_2(v___x_18285__overap_3868_, v___y_3864_, v___y_3865_);
return v___x_3869_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___boxed(lean_object* v___f_3878_, lean_object* v_e_3879_, lean_object* v___f_3880_, lean_object* v_toPure_3881_, lean_object* v_inst_3882_, lean_object* v_toBind_3883_, lean_object* v_inst_3884_, lean_object* v_inst_3885_, lean_object* v_simpAtom_3886_, lean_object* v___x_3887_, lean_object* v_fn_3888_, lean_object* v_lit_x3f_3889_, lean_object* v_mk_3890_, lean_object* v___y_3891_, lean_object* v___y_3892_){
_start:
{
lean_object* v_res_3893_; 
v_res_3893_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22(v___f_3878_, v_e_3879_, v___f_3880_, v_toPure_3881_, v_inst_3882_, v_toBind_3883_, v_inst_3884_, v_inst_3885_, v_simpAtom_3886_, v___x_3887_, v_fn_3888_, v_lit_x3f_3889_, v_mk_3890_, v___y_3891_, v___y_3892_);
lean_dec_ref(v___y_3891_);
lean_dec(v___f_3878_);
return v_res_3893_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1(void){
_start:
{
lean_object* v___x_3895_; lean_object* v___x_3896_; 
v___x_3895_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__0));
v___x_3896_ = l_Lean_stringToMessageData(v___x_3895_);
return v___x_3896_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3(void){
_start:
{
lean_object* v___x_3897_; lean_object* v___x_3898_; lean_object* v___x_3899_; lean_object* v___x_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; 
v___x_3897_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__2));
v___x_3898_ = lean_unsigned_to_nat(11u);
v___x_3899_ = lean_unsigned_to_nat(290u);
v___x_3900_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__1));
v___x_3901_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__0));
v___x_3902_ = l_mkPanicMessageWithDecl(v___x_3901_, v___x_3900_, v___x_3899_, v___x_3898_, v___x_3897_);
return v___x_3902_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33___boxed(lean_object** _args){
lean_object* v___f_3903_ = _args[0];
lean_object* v_fn_3904_ = _args[1];
lean_object* v_fn_3905_ = _args[2];
lean_object* v_arg_3906_ = _args[3];
lean_object* v_arg_3907_ = _args[4];
lean_object* v___y_3908_ = _args[5];
lean_object* v_inst_3909_ = _args[6];
lean_object* v_inst_3910_ = _args[7];
lean_object* v_inst_3911_ = _args[8];
lean_object* v_toBind_3912_ = _args[9];
lean_object* v_toPure_3913_ = _args[10];
lean_object* v___x_3914_ = _args[11];
lean_object* v_mk_3915_ = _args[12];
lean_object* v_op_3916_ = _args[13];
lean_object* v_e_3917_ = _args[14];
lean_object* v_fn_3918_ = _args[15];
lean_object* v_simpAtom_3919_ = _args[16];
lean_object* v_____x_3920_ = _args[17];
_start:
{
lean_object* v_res_3921_; 
v_res_3921_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33(v___f_3903_, v_fn_3904_, v_fn_3905_, v_arg_3906_, v_arg_3907_, v___y_3908_, v_inst_3909_, v_inst_3910_, v_inst_3911_, v_toBind_3912_, v_toPure_3913_, v___x_3914_, v_mk_3915_, v_op_3916_, v_e_3917_, v_fn_3918_, v_simpAtom_3919_, v_____x_3920_);
lean_dec_ref(v___y_3908_);
return v_res_3921_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34(lean_object* v___f_3922_, lean_object* v_e_3923_, lean_object* v___f_3924_, lean_object* v_inst_3925_, lean_object* v_inst_3926_, lean_object* v_inst_3927_, lean_object* v_toBind_3928_, lean_object* v_toPure_3929_, lean_object* v___x_3930_, lean_object* v_simpAtom_3931_, lean_object* v_fn_3932_, lean_object* v_mk_3933_, lean_object* v_op_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_){
_start:
{
if (lean_ptr_tag(v_e_3923_) == 5)
{
lean_object* v_fn_3941_; 
v_fn_3941_ = lean_ctor_get(v_e_3923_, 0);
lean_inc_ref(v_fn_3941_);
if (lean_ptr_tag(v_fn_3941_) == 5)
{
lean_object* v_arg_3942_; lean_object* v_fn_3943_; lean_object* v_arg_3944_; lean_object* v___f_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; 
v_arg_3942_ = lean_ctor_get(v_e_3923_, 1);
lean_inc_ref(v_arg_3942_);
v_fn_3943_ = lean_ctor_get(v_fn_3941_, 0);
lean_inc_ref(v_fn_3943_);
v_arg_3944_ = lean_ctor_get(v_fn_3941_, 1);
lean_inc_ref_n(v_arg_3944_, 2);
lean_inc(v_simpAtom_3931_);
lean_inc(v_toBind_3928_);
lean_inc(v_inst_3927_);
lean_inc(v_inst_3926_);
lean_inc_ref(v_inst_3925_);
lean_inc_ref(v___y_3935_);
v___f_3945_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33___boxed), 18, 17);
lean_closure_set(v___f_3945_, 0, v___f_3924_);
lean_closure_set(v___f_3945_, 1, v_fn_3941_);
lean_closure_set(v___f_3945_, 2, v_fn_3943_);
lean_closure_set(v___f_3945_, 3, v_arg_3944_);
lean_closure_set(v___f_3945_, 4, v_arg_3942_);
lean_closure_set(v___f_3945_, 5, v___y_3935_);
lean_closure_set(v___f_3945_, 6, v_inst_3925_);
lean_closure_set(v___f_3945_, 7, v_inst_3926_);
lean_closure_set(v___f_3945_, 8, v_inst_3927_);
lean_closure_set(v___f_3945_, 9, v_toBind_3928_);
lean_closure_set(v___f_3945_, 10, v_toPure_3929_);
lean_closure_set(v___f_3945_, 11, v___x_3930_);
lean_closure_set(v___f_3945_, 12, v_mk_3933_);
lean_closure_set(v___f_3945_, 13, v_op_3934_);
lean_closure_set(v___f_3945_, 14, v_e_3923_);
lean_closure_set(v___f_3945_, 15, v_fn_3932_);
lean_closure_set(v___f_3945_, 16, v_simpAtom_3931_);
v___x_3946_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_3925_, v_inst_3926_, v_inst_3927_, v_simpAtom_3931_, v_arg_3944_, v___y_3935_, v___y_3936_);
v___x_3947_ = lean_apply_4(v_toBind_3928_, lean_box(0), lean_box(0), v___x_3946_, v___f_3945_);
return v___x_3947_;
}
else
{
lean_dec_ref_known(v_e_3923_, 2);
lean_dec_ref(v_fn_3941_);
lean_dec_ref(v_op_3934_);
lean_dec_ref(v_mk_3933_);
lean_dec_ref(v_fn_3932_);
lean_dec(v_simpAtom_3931_);
lean_dec(v___x_3930_);
lean_dec(v_toPure_3929_);
lean_dec(v_toBind_3928_);
lean_dec(v_inst_3927_);
lean_dec(v_inst_3926_);
lean_dec_ref(v_inst_3925_);
lean_dec(v___f_3924_);
goto v___jp_3937_;
}
}
else
{
lean_dec_ref(v_op_3934_);
lean_dec_ref(v_mk_3933_);
lean_dec_ref(v_fn_3932_);
lean_dec(v_simpAtom_3931_);
lean_dec(v___x_3930_);
lean_dec(v_toPure_3929_);
lean_dec(v_toBind_3928_);
lean_dec(v_inst_3927_);
lean_dec(v_inst_3926_);
lean_dec_ref(v_inst_3925_);
lean_dec(v___f_3924_);
lean_dec_ref(v_e_3923_);
goto v___jp_3937_;
}
v___jp_3937_:
{
lean_object* v___x_3938_; lean_object* v___x_18502__overap_3939_; lean_object* v___x_3940_; 
v___x_3938_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__3);
v___x_18502__overap_3939_ = l_panic___redArg(v___f_3922_, v___x_3938_);
lean_inc_ref(v___y_3935_);
v___x_3940_ = lean_apply_2(v___x_18502__overap_3939_, v___y_3935_, v___y_3936_);
return v___x_3940_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___boxed(lean_object* v___f_3948_, lean_object* v_e_3949_, lean_object* v___f_3950_, lean_object* v_inst_3951_, lean_object* v_inst_3952_, lean_object* v_inst_3953_, lean_object* v_toBind_3954_, lean_object* v_toPure_3955_, lean_object* v___x_3956_, lean_object* v_simpAtom_3957_, lean_object* v_fn_3958_, lean_object* v_mk_3959_, lean_object* v_op_3960_, lean_object* v___y_3961_, lean_object* v___y_3962_){
_start:
{
lean_object* v_res_3963_; 
v_res_3963_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34(v___f_3948_, v_e_3949_, v___f_3950_, v_inst_3951_, v_inst_3952_, v_inst_3953_, v_toBind_3954_, v_toPure_3955_, v___x_3956_, v_simpAtom_3957_, v_fn_3958_, v_mk_3959_, v_op_3960_, v___y_3961_, v___y_3962_);
lean_dec_ref(v___y_3961_);
lean_dec(v___f_3948_);
return v_res_3963_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0(void){
_start:
{
lean_object* v___x_3964_; lean_object* v___x_3965_; lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; 
v___x_3964_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__2));
v___x_3965_ = lean_unsigned_to_nat(11u);
v___x_3966_ = lean_unsigned_to_nat(322u);
v___x_3967_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__1));
v___x_3968_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___closed__0));
v___x_3969_ = l_mkPanicMessageWithDecl(v___x_3968_, v___x_3967_, v___x_3966_, v___x_3965_, v___x_3964_);
return v___x_3969_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45(lean_object* v___f_3970_, lean_object* v___f_3971_, lean_object* v_toBind_3972_, lean_object* v_a_3973_, lean_object* v___f_3974_, lean_object* v_fst_3975_, lean_object* v___f_3976_, lean_object* v___f_3977_, lean_object* v___f_3978_, lean_object* v___f_3979_, lean_object* v___f_3980_, lean_object* v___f_3981_, lean_object* v___f_3982_, lean_object* v___f_3983_, lean_object* v___f_3984_, lean_object* v___f_3985_, lean_object* v___f_3986_, lean_object* v___f_3987_, lean_object* v___f_3988_, lean_object* v___f_3989_, lean_object* v_e_3990_, lean_object* v_inst_3991_, lean_object* v_inst_3992_, lean_object* v_toPure_3993_, lean_object* v_inst_3994_, lean_object* v___x_3995_, lean_object* v_simpAtom_3996_, lean_object* v___f_3997_, lean_object* v___f_3998_, lean_object* v___f_3999_, lean_object* v___f_4000_, lean_object* v_____x_4001_){
_start:
{
lean_object* v_fst_4002_; lean_object* v_snd_4003_; lean_object* v___y_4005_; lean_object* v___x_4009_; uint8_t v___x_4010_; 
v_fst_4002_ = lean_ctor_get(v_____x_4001_, 0);
lean_inc(v_fst_4002_);
v_snd_4003_ = lean_ctor_get(v_____x_4001_, 1);
lean_inc(v_snd_4003_);
lean_dec_ref(v_____x_4001_);
v___x_4009_ = l_Lean_Expr_cleanupAnnotations(v_fst_4002_);
lean_dec(v_fst_4002_);
v___x_4010_ = l_Lean_Expr_isApp(v___x_4009_);
if (v___x_4010_ == 0)
{
lean_dec_ref(v___x_4009_);
lean_dec(v___f_4000_);
lean_dec(v___f_3999_);
lean_dec(v___f_3998_);
lean_dec(v_simpAtom_3996_);
lean_dec(v___x_3995_);
lean_dec(v_inst_3994_);
lean_dec(v_toPure_3993_);
lean_dec(v_inst_3992_);
lean_dec_ref(v_inst_3991_);
lean_dec_ref(v_e_3990_);
lean_dec_ref(v___f_3989_);
lean_dec_ref(v___f_3988_);
lean_dec(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v___f_3985_);
lean_dec(v___f_3984_);
lean_dec(v___f_3983_);
lean_dec(v___f_3982_);
lean_dec_ref(v___f_3981_);
lean_dec_ref(v___f_3980_);
lean_dec(v___f_3979_);
lean_dec_ref(v___f_3978_);
lean_dec_ref(v___f_3977_);
lean_dec(v___f_3976_);
lean_dec_ref(v_fst_3975_);
lean_dec(v___f_3974_);
v___y_4005_ = v_a_3973_;
goto v___jp_4004_;
}
else
{
lean_object* v___x_4011_; uint8_t v___x_4012_; 
v___x_4011_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4009_);
lean_dec_ref(v___x_4009_);
v___x_4012_ = l_Lean_Expr_isApp(v___x_4011_);
if (v___x_4012_ == 0)
{
lean_dec_ref(v___x_4011_);
lean_dec(v___f_4000_);
lean_dec(v___f_3999_);
lean_dec(v___f_3998_);
lean_dec(v_simpAtom_3996_);
lean_dec(v___x_3995_);
lean_dec(v_inst_3994_);
lean_dec(v_toPure_3993_);
lean_dec(v_inst_3992_);
lean_dec_ref(v_inst_3991_);
lean_dec_ref(v_e_3990_);
lean_dec_ref(v___f_3989_);
lean_dec_ref(v___f_3988_);
lean_dec(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v___f_3985_);
lean_dec(v___f_3984_);
lean_dec(v___f_3983_);
lean_dec(v___f_3982_);
lean_dec_ref(v___f_3981_);
lean_dec_ref(v___f_3980_);
lean_dec(v___f_3979_);
lean_dec_ref(v___f_3978_);
lean_dec_ref(v___f_3977_);
lean_dec(v___f_3976_);
lean_dec_ref(v_fst_3975_);
lean_dec(v___f_3974_);
v___y_4005_ = v_a_3973_;
goto v___jp_4004_;
}
else
{
lean_object* v___x_4013_; lean_object* v___x_4014_; uint8_t v___x_4015_; 
v___x_4013_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4011_);
v___x_4014_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__43));
v___x_4015_ = l_Lean_Expr_isConstOf(v___x_4013_, v___x_4014_);
if (v___x_4015_ == 0)
{
uint8_t v___x_4016_; 
lean_dec(v___f_4000_);
v___x_4016_ = l_Lean_Expr_isApp(v___x_4013_);
if (v___x_4016_ == 0)
{
lean_dec_ref(v___x_4013_);
lean_dec_ref(v___x_4011_);
lean_dec(v___f_3999_);
lean_dec(v___f_3998_);
lean_dec(v_simpAtom_3996_);
lean_dec(v___x_3995_);
lean_dec(v_inst_3994_);
lean_dec(v_toPure_3993_);
lean_dec(v_inst_3992_);
lean_dec_ref(v_inst_3991_);
lean_dec_ref(v_e_3990_);
lean_dec_ref(v___f_3989_);
lean_dec_ref(v___f_3988_);
lean_dec(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v___f_3985_);
lean_dec(v___f_3984_);
lean_dec(v___f_3983_);
lean_dec(v___f_3982_);
lean_dec_ref(v___f_3981_);
lean_dec_ref(v___f_3980_);
lean_dec(v___f_3979_);
lean_dec_ref(v___f_3978_);
lean_dec_ref(v___f_3977_);
lean_dec(v___f_3976_);
lean_dec_ref(v_fst_3975_);
lean_dec(v___f_3974_);
v___y_4005_ = v_a_3973_;
goto v___jp_4004_;
}
else
{
lean_object* v___x_4017_; lean_object* v___x_4018_; uint8_t v___x_4019_; 
v___x_4017_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4013_);
lean_dec_ref(v___x_4013_);
v___x_4018_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__22));
v___x_4019_ = l_Lean_Expr_isConstOf(v___x_4017_, v___x_4018_);
if (v___x_4019_ == 0)
{
lean_object* v___x_4020_; uint8_t v___x_4021_; 
lean_dec_ref(v___x_4011_);
lean_dec(v___f_3999_);
v___x_4020_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_4021_ = l_Lean_Expr_isConstOf(v___x_4017_, v___x_4020_);
if (v___x_4021_ == 0)
{
uint8_t v___x_4022_; 
lean_dec(v___f_3998_);
lean_dec(v_simpAtom_3996_);
lean_dec(v___x_3995_);
lean_dec(v_inst_3994_);
lean_dec(v_toPure_3993_);
lean_dec(v_inst_3992_);
lean_dec_ref(v_inst_3991_);
lean_dec_ref(v_e_3990_);
v___x_4022_ = l_Lean_Expr_isApp(v___x_4017_);
if (v___x_4022_ == 0)
{
lean_dec_ref(v___x_4017_);
lean_dec_ref(v___f_3989_);
lean_dec_ref(v___f_3988_);
lean_dec(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v___f_3985_);
lean_dec(v___f_3984_);
lean_dec(v___f_3983_);
lean_dec(v___f_3982_);
lean_dec_ref(v___f_3981_);
lean_dec_ref(v___f_3980_);
lean_dec(v___f_3979_);
lean_dec_ref(v___f_3978_);
lean_dec_ref(v___f_3977_);
lean_dec(v___f_3976_);
lean_dec_ref(v_fst_3975_);
lean_dec(v___f_3974_);
v___y_4005_ = v_a_3973_;
goto v___jp_4004_;
}
else
{
lean_object* v___x_4023_; uint8_t v___x_4024_; 
v___x_4023_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4017_);
v___x_4024_ = l_Lean_Expr_isApp(v___x_4023_);
if (v___x_4024_ == 0)
{
lean_dec_ref(v___x_4023_);
lean_dec_ref(v___x_4017_);
lean_dec_ref(v___f_3989_);
lean_dec_ref(v___f_3988_);
lean_dec(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v___f_3985_);
lean_dec(v___f_3984_);
lean_dec(v___f_3983_);
lean_dec(v___f_3982_);
lean_dec_ref(v___f_3981_);
lean_dec_ref(v___f_3980_);
lean_dec(v___f_3979_);
lean_dec_ref(v___f_3978_);
lean_dec_ref(v___f_3977_);
lean_dec(v___f_3976_);
lean_dec_ref(v_fst_3975_);
lean_dec(v___f_3974_);
v___y_4005_ = v_a_3973_;
goto v___jp_4004_;
}
else
{
lean_object* v___x_4025_; uint8_t v___x_4026_; 
v___x_4025_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4023_);
v___x_4026_ = l_Lean_Expr_isApp(v___x_4025_);
if (v___x_4026_ == 0)
{
lean_dec_ref(v___x_4025_);
lean_dec_ref(v___x_4023_);
lean_dec_ref(v___x_4017_);
lean_dec_ref(v___f_3989_);
lean_dec_ref(v___f_3988_);
lean_dec(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v___f_3985_);
lean_dec(v___f_3984_);
lean_dec(v___f_3983_);
lean_dec(v___f_3982_);
lean_dec_ref(v___f_3981_);
lean_dec_ref(v___f_3980_);
lean_dec(v___f_3979_);
lean_dec_ref(v___f_3978_);
lean_dec_ref(v___f_3977_);
lean_dec(v___f_3976_);
lean_dec_ref(v_fst_3975_);
lean_dec(v___f_3974_);
v___y_4005_ = v_a_3973_;
goto v___jp_4004_;
}
else
{
lean_object* v_arg_4027_; lean_object* v___x_4028_; lean_object* v___x_4029_; uint8_t v___x_4030_; 
v_arg_4027_ = lean_ctor_get(v___x_4025_, 1);
lean_inc_ref(v_arg_4027_);
v___x_4028_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4025_);
lean_dec_ref(v___x_4025_);
v___x_4029_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_4030_ = l_Lean_Expr_isConstOf(v___x_4028_, v___x_4029_);
if (v___x_4030_ == 0)
{
lean_object* v_arg_4031_; lean_object* v_arg_4032_; lean_object* v___x_4033_; uint8_t v___x_4034_; 
lean_dec_ref(v___f_3989_);
lean_dec_ref(v___f_3988_);
lean_dec(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v___f_3985_);
lean_dec(v___f_3984_);
lean_dec(v___f_3983_);
v_arg_4031_ = lean_ctor_get(v___x_4017_, 1);
lean_inc_ref(v_arg_4031_);
lean_dec_ref(v___x_4017_);
v_arg_4032_ = lean_ctor_get(v___x_4023_, 1);
lean_inc_ref(v_arg_4032_);
lean_dec_ref(v___x_4023_);
v___x_4033_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6));
v___x_4034_ = l_Lean_Expr_isConstOf(v___x_4028_, v___x_4033_);
if (v___x_4034_ == 0)
{
lean_object* v___x_4035_; uint8_t v___x_4036_; 
lean_dec(v___f_3982_);
lean_dec_ref(v___f_3981_);
lean_dec_ref(v___f_3980_);
lean_dec(v___f_3979_);
v___x_4035_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31));
v___x_4036_ = l_Lean_Expr_isConstOf(v___x_4028_, v___x_4035_);
lean_dec_ref(v___x_4028_);
if (v___x_4036_ == 0)
{
lean_dec_ref(v_arg_4032_);
lean_dec_ref(v_arg_4031_);
lean_dec_ref(v_arg_4027_);
lean_dec_ref(v___f_3978_);
lean_dec_ref(v___f_3977_);
lean_dec(v___f_3976_);
lean_dec_ref(v_fst_3975_);
lean_dec(v___f_3974_);
v___y_4005_ = v_a_3973_;
goto v___jp_4004_;
}
else
{
lean_object* v___x_4037_; 
lean_dec(v___f_3970_);
v___x_4037_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_arg_4027_, v_arg_4032_, v_arg_4031_);
lean_dec_ref(v_arg_4031_);
lean_dec_ref(v_arg_4032_);
if (!lean_is_scalar(v___x_4037_))
{
lean_object* v_addFn_4040_; lean_object* v___x_4041_; 
lean_dec_ref_known(v___x_4037_, 1);
lean_dec(v___f_3974_);
lean_dec(v_toBind_3972_);
lean_dec(v___f_3971_);
v_addFn_4040_ = lean_ctor_get(v_fst_3975_, 4);
lean_inc_ref(v_addFn_4040_);
lean_dec_ref(v_fst_3975_);
lean_inc_ref(v_a_3973_);
v___x_4041_ = lean_apply_5(v___f_3976_, v_addFn_4040_, v___f_3977_, v___f_3978_, v_a_3973_, v_snd_4003_);
return v___x_4041_;
}
else
{
lean_object* v___x_4038_; lean_object* v___x_4039_; 
lean_dec_ref(v___f_3978_);
lean_dec_ref(v___f_3977_);
lean_dec(v___f_3976_);
lean_dec_ref(v_fst_3975_);
lean_inc_ref(v_a_3973_);
v___x_4038_ = lean_apply_2(v___f_3971_, v_a_3973_, v_snd_4003_);
v___x_4039_ = lean_apply_4(v_toBind_3972_, lean_box(0), lean_box(0), v___x_4038_, v___f_3974_);
return v___x_4039_;
}
}
}
else
{
lean_object* v_subFn_x3f_4042_; 
lean_dec_ref(v___x_4028_);
lean_dec_ref(v___f_3978_);
lean_dec_ref(v___f_3977_);
lean_dec(v___f_3974_);
lean_dec(v___f_3970_);
v_subFn_x3f_4042_ = lean_ctor_get(v_fst_3975_, 8);
lean_inc(v_subFn_x3f_4042_);
lean_dec_ref(v_fst_3975_);
if (lean_obj_tag(v_subFn_x3f_4042_) == 1)
{
lean_object* v_val_4043_; lean_object* v___x_4044_; 
lean_dec(v___f_3982_);
v_val_4043_ = lean_ctor_get(v_subFn_x3f_4042_, 0);
lean_inc(v_val_4043_);
lean_dec_ref_known(v_subFn_x3f_4042_, 1);
v___x_4044_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_arg_4027_, v_arg_4032_, v_arg_4031_);
lean_dec_ref(v_arg_4031_);
lean_dec_ref(v_arg_4032_);
if (!lean_is_scalar(v___x_4044_))
{
lean_object* v___x_4047_; 
lean_dec_ref_known(v___x_4044_, 1);
lean_dec(v___f_3979_);
lean_dec(v_toBind_3972_);
lean_dec(v___f_3971_);
lean_inc_ref(v_a_3973_);
v___x_4047_ = lean_apply_5(v___f_3976_, v_val_4043_, v___f_3980_, v___f_3981_, v_a_3973_, v_snd_4003_);
return v___x_4047_;
}
else
{
lean_object* v___x_4045_; lean_object* v___x_4046_; 
lean_dec(v_val_4043_);
lean_dec_ref(v___f_3981_);
lean_dec_ref(v___f_3980_);
lean_dec(v___f_3976_);
lean_inc_ref(v_a_3973_);
v___x_4045_ = lean_apply_2(v___f_3971_, v_a_3973_, v_snd_4003_);
v___x_4046_ = lean_apply_4(v_toBind_3972_, lean_box(0), lean_box(0), v___x_4045_, v___f_3979_);
return v___x_4046_;
}
}
else
{
lean_object* v___x_4048_; lean_object* v___x_4049_; 
lean_dec(v_subFn_x3f_4042_);
lean_dec_ref(v_arg_4032_);
lean_dec_ref(v_arg_4031_);
lean_dec_ref(v_arg_4027_);
lean_dec_ref(v___f_3981_);
lean_dec_ref(v___f_3980_);
lean_dec(v___f_3979_);
lean_dec(v___f_3976_);
lean_inc_ref(v_a_3973_);
v___x_4048_ = lean_apply_2(v___f_3971_, v_a_3973_, v_snd_4003_);
v___x_4049_ = lean_apply_4(v_toBind_3972_, lean_box(0), lean_box(0), v___x_4048_, v___f_3982_);
return v___x_4049_;
}
}
}
else
{
lean_object* v___x_4050_; uint8_t v___x_4051_; 
lean_dec_ref(v___x_4028_);
lean_dec_ref(v___x_4023_);
lean_dec_ref(v___x_4017_);
lean_dec(v___f_3982_);
lean_dec_ref(v___f_3981_);
lean_dec_ref(v___f_3980_);
lean_dec(v___f_3979_);
lean_dec_ref(v___f_3978_);
lean_dec_ref(v___f_3977_);
lean_dec(v___f_3976_);
lean_dec(v___f_3974_);
lean_dec(v___f_3970_);
v___x_4050_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_4051_ = l_Lean_Expr_isConstOf(v_arg_4027_, v___x_4050_);
if (v___x_4051_ == 0)
{
lean_object* v___x_4052_; uint8_t v___x_4053_; 
lean_dec_ref(v___f_3989_);
lean_dec_ref(v___f_3988_);
v___x_4052_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_4053_ = l_Lean_Expr_isConstOf(v_arg_4027_, v___x_4052_);
lean_dec_ref(v_arg_4027_);
if (v___x_4053_ == 0)
{
lean_object* v___x_4054_; lean_object* v___x_4055_; 
lean_dec(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v___f_3985_);
lean_dec(v___f_3984_);
lean_dec_ref(v_fst_3975_);
lean_inc_ref(v_a_3973_);
v___x_4054_ = lean_apply_2(v___f_3971_, v_a_3973_, v_snd_4003_);
v___x_4055_ = lean_apply_4(v_toBind_3972_, lean_box(0), lean_box(0), v___x_4054_, v___f_3983_);
return v___x_4055_;
}
else
{
lean_object* v_intSMulFn_x3f_4056_; 
lean_dec(v___f_3983_);
v_intSMulFn_x3f_4056_ = lean_ctor_get(v_fst_3975_, 10);
lean_inc(v_intSMulFn_x3f_4056_);
lean_dec_ref(v_fst_3975_);
if (lean_obj_tag(v_intSMulFn_x3f_4056_) == 1)
{
lean_object* v_val_4057_; lean_object* v___x_4058_; 
lean_dec(v___f_3987_);
lean_dec(v_toBind_3972_);
lean_dec(v___f_3971_);
v_val_4057_ = lean_ctor_get(v_intSMulFn_x3f_4056_, 0);
lean_inc(v_val_4057_);
lean_dec_ref_known(v_intSMulFn_x3f_4056_, 1);
lean_inc_ref(v_a_3973_);
v___x_4058_ = lean_apply_5(v___f_3984_, v_val_4057_, v___f_3985_, v___f_3986_, v_a_3973_, v_snd_4003_);
return v___x_4058_;
}
else
{
lean_object* v___x_4059_; lean_object* v___x_4060_; 
lean_dec(v_intSMulFn_x3f_4056_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v___f_3985_);
lean_dec(v___f_3984_);
lean_inc_ref(v_a_3973_);
v___x_4059_ = lean_apply_2(v___f_3971_, v_a_3973_, v_snd_4003_);
v___x_4060_ = lean_apply_4(v_toBind_3972_, lean_box(0), lean_box(0), v___x_4059_, v___f_3987_);
return v___x_4060_;
}
}
}
else
{
lean_object* v_natSMulFn_4061_; lean_object* v___x_4062_; 
lean_dec_ref(v_arg_4027_);
lean_dec(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v___f_3985_);
lean_dec(v___f_3983_);
lean_dec(v_toBind_3972_);
lean_dec(v___f_3971_);
v_natSMulFn_4061_ = lean_ctor_get(v_fst_3975_, 5);
lean_inc_ref(v_natSMulFn_4061_);
lean_dec_ref(v_fst_3975_);
lean_inc_ref(v_a_3973_);
v___x_4062_ = lean_apply_5(v___f_3984_, v_natSMulFn_4061_, v___f_3988_, v___f_3989_, v_a_3973_, v_snd_4003_);
return v___x_4062_;
}
}
}
}
}
}
else
{
lean_object* v_negFn_x3f_4063_; 
lean_dec_ref(v___x_4017_);
lean_dec_ref(v___f_3989_);
lean_dec_ref(v___f_3988_);
lean_dec(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v___f_3985_);
lean_dec(v___f_3984_);
lean_dec(v___f_3983_);
lean_dec(v___f_3982_);
lean_dec_ref(v___f_3981_);
lean_dec_ref(v___f_3980_);
lean_dec(v___f_3979_);
lean_dec_ref(v___f_3978_);
lean_dec_ref(v___f_3977_);
lean_dec(v___f_3976_);
lean_dec(v___f_3974_);
lean_dec(v___f_3970_);
v_negFn_x3f_4063_ = lean_ctor_get(v_fst_3975_, 9);
lean_inc(v_negFn_x3f_4063_);
lean_dec_ref(v_fst_3975_);
if (lean_obj_tag(v_negFn_x3f_4063_) == 1)
{
lean_dec(v___f_3998_);
lean_dec(v___f_3971_);
if (lean_ptr_tag(v_e_3990_) == 5)
{
lean_object* v_val_4064_; lean_object* v_fn_4065_; lean_object* v_arg_4066_; lean_object* v___x_4067_; lean_object* v___f_4068_; lean_object* v___f_4069_; lean_object* v___x_4070_; lean_object* v___f_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; 
v_val_4064_ = lean_ctor_get(v_negFn_x3f_4063_, 0);
lean_inc(v_val_4064_);
lean_dec_ref_known(v_negFn_x3f_4063_, 1);
v_fn_4065_ = lean_ctor_get(v_e_3990_, 0);
lean_inc_ref_n(v_fn_4065_, 2);
v_arg_4066_ = lean_ctor_get(v_e_3990_, 1);
lean_inc_ref_n(v_arg_4066_, 3);
v___x_4067_ = lean_box(v___x_4021_);
lean_inc_ref_n(v_e_3990_, 2);
lean_inc_ref_n(v_inst_3991_, 2);
v___f_4068_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__36___boxed), 4, 3);
lean_closure_set(v___f_4068_, 0, v_inst_3991_);
lean_closure_set(v___f_4068_, 1, v_e_3990_);
lean_closure_set(v___f_4068_, 2, v___x_4067_);
lean_inc_n(v_toBind_3972_, 2);
lean_inc(v_toPure_3993_);
lean_inc_n(v_inst_3992_, 2);
v___f_4069_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__38), 8, 7);
lean_closure_set(v___f_4069_, 0, v_e_3990_);
lean_closure_set(v___f_4069_, 1, v_fn_4065_);
lean_closure_set(v___f_4069_, 2, v_arg_4066_);
lean_closure_set(v___f_4069_, 3, v_inst_3992_);
lean_closure_set(v___f_4069_, 4, v_toPure_3993_);
lean_closure_set(v___f_4069_, 5, v_toBind_3972_);
lean_closure_set(v___f_4069_, 6, v___f_4068_);
v___x_4070_ = lean_box(v___x_4019_);
lean_inc_ref(v_a_3973_);
lean_inc(v_inst_3994_);
v___f_4071_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__40___boxed), 14, 13);
lean_closure_set(v___f_4071_, 0, v___x_4070_);
lean_closure_set(v___f_4071_, 1, v_toPure_3993_);
lean_closure_set(v___f_4071_, 2, v_inst_3991_);
lean_closure_set(v___f_4071_, 3, v_inst_3992_);
lean_closure_set(v___f_4071_, 4, v_inst_3994_);
lean_closure_set(v___f_4071_, 5, v_arg_4066_);
lean_closure_set(v___f_4071_, 6, v_a_3973_);
lean_closure_set(v___f_4071_, 7, v_toBind_3972_);
lean_closure_set(v___f_4071_, 8, v___f_4069_);
lean_closure_set(v___f_4071_, 9, v___x_3995_);
lean_closure_set(v___f_4071_, 10, v_e_3990_);
lean_closure_set(v___f_4071_, 11, v_fn_4065_);
lean_closure_set(v___f_4071_, 12, v_val_4064_);
v___x_4072_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_3991_, v_inst_3992_, v_inst_3994_, v_simpAtom_3996_, v_arg_4066_, v_a_3973_, v_snd_4003_);
v___x_4073_ = lean_apply_4(v_toBind_3972_, lean_box(0), lean_box(0), v___x_4072_, v___f_4071_);
return v___x_4073_;
}
else
{
lean_object* v___x_4074_; lean_object* v___x_18773__overap_4075_; lean_object* v___x_4076_; 
lean_dec_ref_known(v_negFn_x3f_4063_, 1);
lean_dec(v_simpAtom_3996_);
lean_dec(v___x_3995_);
lean_dec(v_inst_3994_);
lean_dec(v_toPure_3993_);
lean_dec(v_inst_3992_);
lean_dec_ref(v_inst_3991_);
lean_dec_ref(v_e_3990_);
lean_dec(v_toBind_3972_);
v___x_4074_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___closed__0);
v___x_18773__overap_4075_ = l_panic___redArg(v___f_3997_, v___x_4074_);
lean_inc_ref(v_a_3973_);
v___x_4076_ = lean_apply_2(v___x_18773__overap_4075_, v_a_3973_, v_snd_4003_);
return v___x_4076_;
}
}
else
{
lean_object* v___x_4077_; lean_object* v___x_4078_; 
lean_dec(v_negFn_x3f_4063_);
lean_dec(v_simpAtom_3996_);
lean_dec(v___x_3995_);
lean_dec(v_inst_3994_);
lean_dec(v_toPure_3993_);
lean_dec(v_inst_3992_);
lean_dec_ref(v_inst_3991_);
lean_dec_ref(v_e_3990_);
lean_inc_ref(v_a_3973_);
v___x_4077_ = lean_apply_2(v___f_3971_, v_a_3973_, v_snd_4003_);
v___x_4078_ = lean_apply_4(v_toBind_3972_, lean_box(0), lean_box(0), v___x_4077_, v___f_3998_);
return v___x_4078_;
}
}
}
else
{
lean_object* v_arg_4079_; lean_object* v___x_4080_; lean_object* v___f_4081_; lean_object* v___x_4082_; lean_object* v___f_4083_; lean_object* v___x_4084_; lean_object* v___x_4085_; 
lean_dec_ref(v___x_4017_);
lean_dec(v___f_3998_);
lean_dec(v_simpAtom_3996_);
lean_dec(v___x_3995_);
lean_dec_ref(v___f_3989_);
lean_dec_ref(v___f_3988_);
lean_dec(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v___f_3985_);
lean_dec(v___f_3984_);
lean_dec(v___f_3983_);
lean_dec(v___f_3982_);
lean_dec_ref(v___f_3981_);
lean_dec_ref(v___f_3980_);
lean_dec(v___f_3979_);
lean_dec_ref(v___f_3978_);
lean_dec_ref(v___f_3977_);
lean_dec(v___f_3976_);
lean_dec(v___f_3974_);
lean_dec(v___f_3970_);
v_arg_4079_ = lean_ctor_get(v___x_4011_, 1);
lean_inc_ref(v_arg_4079_);
lean_dec_ref(v___x_4011_);
v___x_4080_ = lean_box(v___x_4015_);
lean_inc(v_toPure_3993_);
lean_inc_n(v_toBind_3972_, 2);
lean_inc_ref_n(v_a_3973_, 2);
v___f_4081_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__41___boxed), 9, 8);
lean_closure_set(v___f_4081_, 0, v___f_3971_);
lean_closure_set(v___f_4081_, 1, v_a_3973_);
lean_closure_set(v___f_4081_, 2, v_toBind_3972_);
lean_closure_set(v___f_4081_, 3, v___f_3999_);
lean_closure_set(v___f_4081_, 4, v_arg_4079_);
lean_closure_set(v___f_4081_, 5, v_fst_3975_);
lean_closure_set(v___f_4081_, 6, v___x_4080_);
lean_closure_set(v___f_4081_, 7, v_toPure_3993_);
v___x_4082_ = lean_box(v___x_4015_);
lean_inc_ref(v_e_3990_);
lean_inc_ref(v_inst_3991_);
v___f_4083_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__44___boxed), 9, 8);
lean_closure_set(v___f_4083_, 0, v_inst_3991_);
lean_closure_set(v___f_4083_, 1, v_inst_3992_);
lean_closure_set(v___f_4083_, 2, v_a_3973_);
lean_closure_set(v___f_4083_, 3, v___x_4082_);
lean_closure_set(v___f_4083_, 4, v_toPure_3993_);
lean_closure_set(v___f_4083_, 5, v_e_3990_);
lean_closure_set(v___f_4083_, 6, v_toBind_3972_);
lean_closure_set(v___f_4083_, 7, v___f_4081_);
v___x_4084_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg(v_inst_3991_, v_inst_3994_, v_e_3990_, v_snd_4003_);
lean_dec_ref(v_e_3990_);
v___x_4085_ = lean_apply_4(v_toBind_3972_, lean_box(0), lean_box(0), v___x_4084_, v___f_4083_);
return v___x_4085_;
}
}
}
else
{
lean_object* v___x_4086_; lean_object* v___x_4087_; lean_object* v___f_4088_; lean_object* v___x_4089_; lean_object* v___x_4090_; 
lean_dec_ref(v___x_4013_);
lean_dec_ref(v___x_4011_);
lean_dec(v___f_3999_);
lean_dec(v___f_3998_);
lean_dec(v_simpAtom_3996_);
lean_dec(v___x_3995_);
lean_dec(v_inst_3994_);
lean_dec_ref(v_inst_3991_);
lean_dec_ref(v___f_3989_);
lean_dec_ref(v___f_3988_);
lean_dec(v___f_3987_);
lean_dec_ref(v___f_3986_);
lean_dec_ref(v___f_3985_);
lean_dec(v___f_3984_);
lean_dec(v___f_3983_);
lean_dec(v___f_3982_);
lean_dec_ref(v___f_3981_);
lean_dec_ref(v___f_3980_);
lean_dec(v___f_3979_);
lean_dec_ref(v___f_3978_);
lean_dec_ref(v___f_3977_);
lean_dec(v___f_3976_);
lean_dec_ref(v_fst_3975_);
lean_dec(v___f_3974_);
lean_dec(v___f_3971_);
lean_dec(v___f_3970_);
v___x_4086_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_canonFn___boxed), 8, 1);
lean_closure_set(v___x_4086_, 0, v_e_3990_);
v___x_4087_ = lean_apply_2(v_inst_3992_, lean_box(0), v___x_4086_);
v___f_4088_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_4088_, 0, v_snd_4003_);
lean_closure_set(v___f_4088_, 1, v_toPure_3993_);
lean_inc(v_toBind_3972_);
v___x_4089_ = lean_apply_4(v_toBind_3972_, lean_box(0), lean_box(0), v___x_4087_, v___f_4088_);
v___x_4090_ = lean_apply_4(v_toBind_3972_, lean_box(0), lean_box(0), v___x_4089_, v___f_4000_);
return v___x_4090_;
}
}
}
v___jp_4004_:
{
lean_object* v___f_4006_; lean_object* v___x_4007_; lean_object* v___x_4008_; 
lean_inc_ref_n(v___y_4005_, 2);
v___f_4006_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__35___boxed), 3, 2);
lean_closure_set(v___f_4006_, 0, v___f_3970_);
lean_closure_set(v___f_4006_, 1, v___y_4005_);
v___x_4007_ = lean_apply_2(v___f_3971_, v___y_4005_, v_snd_4003_);
v___x_4008_ = lean_apply_4(v_toBind_3972_, lean_box(0), lean_box(0), v___x_4007_, v___f_4006_);
return v___x_4008_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___boxed(lean_object** _args){
lean_object* v___f_4091_ = _args[0];
lean_object* v___f_4092_ = _args[1];
lean_object* v_toBind_4093_ = _args[2];
lean_object* v_a_4094_ = _args[3];
lean_object* v___f_4095_ = _args[4];
lean_object* v_fst_4096_ = _args[5];
lean_object* v___f_4097_ = _args[6];
lean_object* v___f_4098_ = _args[7];
lean_object* v___f_4099_ = _args[8];
lean_object* v___f_4100_ = _args[9];
lean_object* v___f_4101_ = _args[10];
lean_object* v___f_4102_ = _args[11];
lean_object* v___f_4103_ = _args[12];
lean_object* v___f_4104_ = _args[13];
lean_object* v___f_4105_ = _args[14];
lean_object* v___f_4106_ = _args[15];
lean_object* v___f_4107_ = _args[16];
lean_object* v___f_4108_ = _args[17];
lean_object* v___f_4109_ = _args[18];
lean_object* v___f_4110_ = _args[19];
lean_object* v_e_4111_ = _args[20];
lean_object* v_inst_4112_ = _args[21];
lean_object* v_inst_4113_ = _args[22];
lean_object* v_toPure_4114_ = _args[23];
lean_object* v_inst_4115_ = _args[24];
lean_object* v___x_4116_ = _args[25];
lean_object* v_simpAtom_4117_ = _args[26];
lean_object* v___f_4118_ = _args[27];
lean_object* v___f_4119_ = _args[28];
lean_object* v___f_4120_ = _args[29];
lean_object* v___f_4121_ = _args[30];
lean_object* v_____x_4122_ = _args[31];
_start:
{
lean_object* v_res_4123_; 
v_res_4123_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45(v___f_4091_, v___f_4092_, v_toBind_4093_, v_a_4094_, v___f_4095_, v_fst_4096_, v___f_4097_, v___f_4098_, v___f_4099_, v___f_4100_, v___f_4101_, v___f_4102_, v___f_4103_, v___f_4104_, v___f_4105_, v___f_4106_, v___f_4107_, v___f_4108_, v___f_4109_, v___f_4110_, v_e_4111_, v_inst_4112_, v_inst_4113_, v_toPure_4114_, v_inst_4115_, v___x_4116_, v_simpAtom_4117_, v___f_4118_, v___f_4119_, v___f_4120_, v___f_4121_, v_____x_4122_);
lean_dec(v___f_4118_);
lean_dec_ref(v_a_4094_);
return v_res_4123_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46(lean_object* v_e_4124_, lean_object* v_inst_4125_, lean_object* v_inst_4126_, lean_object* v_toPure_4127_, lean_object* v_toBind_4128_, lean_object* v_inst_4129_, lean_object* v_simpAtom_4130_, lean_object* v_a_4131_, lean_object* v___f_4132_, lean_object* v___f_4133_, lean_object* v___f_4134_, lean_object* v___f_4135_, lean_object* v___f_4136_, lean_object* v___f_4137_, lean_object* v___f_4138_, lean_object* v___f_4139_, lean_object* v___f_4140_, lean_object* v___f_4141_, lean_object* v___f_4142_, lean_object* v___f_4143_, lean_object* v___f_4144_, lean_object* v___f_4145_, lean_object* v___f_4146_, lean_object* v___f_4147_, lean_object* v___f_4148_, lean_object* v___f_4149_, lean_object* v___f_4150_, lean_object* v_____x_4151_){
_start:
{
if (lean_ptr_tag(v_e_4124_) == 10)
{
lean_object* v_snd_4152_; lean_object* v_expr_4153_; lean_object* v___f_4154_; lean_object* v___x_4155_; lean_object* v___x_4156_; 
lean_dec(v___f_4150_);
lean_dec(v___f_4149_);
lean_dec_ref(v___f_4148_);
lean_dec_ref(v___f_4147_);
lean_dec(v___f_4146_);
lean_dec_ref(v___f_4145_);
lean_dec_ref(v___f_4144_);
lean_dec(v___f_4143_);
lean_dec(v___f_4142_);
lean_dec_ref(v___f_4141_);
lean_dec_ref(v___f_4140_);
lean_dec(v___f_4139_);
lean_dec_ref(v___f_4138_);
lean_dec_ref(v___f_4137_);
lean_dec(v___f_4136_);
lean_dec(v___f_4135_);
lean_dec(v___f_4134_);
lean_dec(v___f_4133_);
lean_dec(v___f_4132_);
v_snd_4152_ = lean_ctor_get(v_____x_4151_, 1);
lean_inc(v_snd_4152_);
lean_dec_ref(v_____x_4151_);
v_expr_4153_ = lean_ctor_get(v_e_4124_, 1);
lean_inc_ref_n(v_expr_4153_, 2);
lean_inc(v_toBind_4128_);
lean_inc(v_inst_4126_);
lean_inc_ref(v_inst_4125_);
v___f_4154_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__14), 7, 6);
lean_closure_set(v___f_4154_, 0, v_expr_4153_);
lean_closure_set(v___f_4154_, 1, v_inst_4125_);
lean_closure_set(v___f_4154_, 2, v_inst_4126_);
lean_closure_set(v___f_4154_, 3, v_e_4124_);
lean_closure_set(v___f_4154_, 4, v_toPure_4127_);
lean_closure_set(v___f_4154_, 5, v_toBind_4128_);
v___x_4155_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4125_, v_inst_4126_, v_inst_4129_, v_simpAtom_4130_, v_expr_4153_, v_a_4131_, v_snd_4152_);
v___x_4156_ = lean_apply_4(v_toBind_4128_, lean_box(0), lean_box(0), v___x_4155_, v___f_4154_);
return v___x_4156_;
}
else
{
lean_object* v_fst_4157_; lean_object* v_snd_4158_; lean_object* v___x_4160_; uint8_t v_isShared_4161_; uint8_t v_isSharedCheck_4180_; 
v_fst_4157_ = lean_ctor_get(v_____x_4151_, 0);
v_snd_4158_ = lean_ctor_get(v_____x_4151_, 1);
v_isSharedCheck_4180_ = !lean_is_exclusive(v_____x_4151_);
if (v_isSharedCheck_4180_ == 0)
{
v___x_4160_ = v_____x_4151_;
v_isShared_4161_ = v_isSharedCheck_4180_;
goto v_resetjp_4159_;
}
else
{
lean_inc(v_snd_4158_);
lean_inc(v_fst_4157_);
lean_dec(v_____x_4151_);
v___x_4160_ = lean_box(0);
v_isShared_4161_ = v_isSharedCheck_4180_;
goto v_resetjp_4159_;
}
v_resetjp_4159_:
{
lean_object* v___x_4162_; lean_object* v___x_4163_; lean_object* v___f_4164_; lean_object* v___f_4165_; lean_object* v___f_4166_; lean_object* v___x_4167_; lean_object* v___x_4169_; 
lean_inc_n(v_simpAtom_4130_, 2);
lean_inc_ref_n(v_e_4124_, 3);
v___x_4162_ = lean_apply_1(v_simpAtom_4130_, v_e_4124_);
v___x_4163_ = l_Lean_indentExpr(v_e_4124_);
lean_inc(v___x_4162_);
lean_inc(v_inst_4129_);
lean_inc_ref(v_inst_4125_);
lean_inc_n(v_toBind_4128_, 3);
lean_inc(v_inst_4126_);
lean_inc_n(v_toPure_4127_, 3);
lean_inc(v___f_4133_);
lean_inc(v___f_4132_);
v___f_4164_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__22___boxed), 15, 10);
lean_closure_set(v___f_4164_, 0, v___f_4132_);
lean_closure_set(v___f_4164_, 1, v_e_4124_);
lean_closure_set(v___f_4164_, 2, v___f_4133_);
lean_closure_set(v___f_4164_, 3, v_toPure_4127_);
lean_closure_set(v___f_4164_, 4, v_inst_4126_);
lean_closure_set(v___f_4164_, 5, v_toBind_4128_);
lean_closure_set(v___f_4164_, 6, v_inst_4125_);
lean_closure_set(v___f_4164_, 7, v_inst_4129_);
lean_closure_set(v___f_4164_, 8, v_simpAtom_4130_);
lean_closure_set(v___f_4164_, 9, v___x_4162_);
v___f_4165_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__25___boxed), 5, 3);
lean_closure_set(v___f_4165_, 0, v_toPure_4127_);
lean_closure_set(v___f_4165_, 1, v_toBind_4128_);
lean_closure_set(v___f_4165_, 2, v___x_4162_);
lean_inc_ref(v_a_4131_);
lean_inc_ref(v___f_4165_);
lean_inc(v_fst_4157_);
v___f_4166_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__23___boxed), 7, 6);
lean_closure_set(v___f_4166_, 0, v_fst_4157_);
lean_closure_set(v___f_4166_, 1, v___f_4165_);
lean_closure_set(v___f_4166_, 2, v_a_4131_);
lean_closure_set(v___f_4166_, 3, v_toBind_4128_);
lean_closure_set(v___f_4166_, 4, v___f_4134_);
lean_closure_set(v___f_4166_, 5, v_toPure_4127_);
v___x_4167_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___closed__1);
if (v_isShared_4161_ == 0)
{
lean_ctor_set_tag(v___x_4160_, 8);
lean_ctor_set(v___x_4160_, 1, v___x_4163_);
lean_ctor_set(v___x_4160_, 0, v___x_4167_);
v___x_4169_ = v___x_4160_;
goto v_reusejp_4168_;
}
else
{
lean_object* v_reuseFailAlloc_4179_; 
v_reuseFailAlloc_4179_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4179_, 0, v___x_4167_);
lean_ctor_set(v_reuseFailAlloc_4179_, 1, v___x_4163_);
v___x_4169_ = v_reuseFailAlloc_4179_;
goto v_reusejp_4168_;
}
v_reusejp_4168_:
{
lean_object* v___x_4170_; lean_object* v___x_4171_; lean_object* v___f_4172_; lean_object* v___f_4173_; lean_object* v___x_4174_; lean_object* v___x_4175_; lean_object* v___f_4176_; lean_object* v___x_4177_; lean_object* v___x_4178_; 
v___x_4170_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_reportIssueIfVerbose___boxed), 8, 1);
lean_closure_set(v___x_4170_, 0, v___x_4169_);
lean_inc_n(v_inst_4126_, 2);
v___x_4171_ = lean_apply_2(v_inst_4126_, lean_box(0), v___x_4170_);
lean_inc(v_simpAtom_4130_);
lean_inc(v___x_4171_);
lean_inc_n(v_toPure_4127_, 2);
lean_inc_n(v_toBind_4128_, 3);
lean_inc_n(v_inst_4129_, 2);
lean_inc_ref(v_inst_4125_);
lean_inc_ref_n(v_e_4124_, 2);
lean_inc(v___f_4132_);
v___f_4172_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__34___boxed), 15, 10);
lean_closure_set(v___f_4172_, 0, v___f_4132_);
lean_closure_set(v___f_4172_, 1, v_e_4124_);
lean_closure_set(v___f_4172_, 2, v___f_4133_);
lean_closure_set(v___f_4172_, 3, v_inst_4125_);
lean_closure_set(v___f_4172_, 4, v_inst_4126_);
lean_closure_set(v___f_4172_, 5, v_inst_4129_);
lean_closure_set(v___f_4172_, 6, v_toBind_4128_);
lean_closure_set(v___f_4172_, 7, v_toPure_4127_);
lean_closure_set(v___f_4172_, 8, v___x_4171_);
lean_closure_set(v___f_4172_, 9, v_simpAtom_4130_);
lean_inc_ref(v_a_4131_);
v___f_4173_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__45___boxed), 32, 31);
lean_closure_set(v___f_4173_, 0, v___f_4135_);
lean_closure_set(v___f_4173_, 1, v___f_4165_);
lean_closure_set(v___f_4173_, 2, v_toBind_4128_);
lean_closure_set(v___f_4173_, 3, v_a_4131_);
lean_closure_set(v___f_4173_, 4, v___f_4136_);
lean_closure_set(v___f_4173_, 5, v_fst_4157_);
lean_closure_set(v___f_4173_, 6, v___f_4172_);
lean_closure_set(v___f_4173_, 7, v___f_4137_);
lean_closure_set(v___f_4173_, 8, v___f_4138_);
lean_closure_set(v___f_4173_, 9, v___f_4139_);
lean_closure_set(v___f_4173_, 10, v___f_4140_);
lean_closure_set(v___f_4173_, 11, v___f_4141_);
lean_closure_set(v___f_4173_, 12, v___f_4142_);
lean_closure_set(v___f_4173_, 13, v___f_4143_);
lean_closure_set(v___f_4173_, 14, v___f_4164_);
lean_closure_set(v___f_4173_, 15, v___f_4144_);
lean_closure_set(v___f_4173_, 16, v___f_4145_);
lean_closure_set(v___f_4173_, 17, v___f_4146_);
lean_closure_set(v___f_4173_, 18, v___f_4147_);
lean_closure_set(v___f_4173_, 19, v___f_4148_);
lean_closure_set(v___f_4173_, 20, v_e_4124_);
lean_closure_set(v___f_4173_, 21, v_inst_4125_);
lean_closure_set(v___f_4173_, 22, v_inst_4126_);
lean_closure_set(v___f_4173_, 23, v_toPure_4127_);
lean_closure_set(v___f_4173_, 24, v_inst_4129_);
lean_closure_set(v___f_4173_, 25, v___x_4171_);
lean_closure_set(v___f_4173_, 26, v_simpAtom_4130_);
lean_closure_set(v___f_4173_, 27, v___f_4132_);
lean_closure_set(v___f_4173_, 28, v___f_4149_);
lean_closure_set(v___f_4173_, 29, v___f_4150_);
lean_closure_set(v___f_4173_, 30, v___f_4166_);
v___x_4174_ = lean_alloc_closure((void*)(l_Lean_Meta_instantiateMVarsIfMVarApp___boxed), 6, 1);
lean_closure_set(v___x_4174_, 0, v_e_4124_);
v___x_4175_ = lean_apply_2(v_inst_4129_, lean_box(0), v___x_4174_);
v___f_4176_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__13), 3, 2);
lean_closure_set(v___f_4176_, 0, v_snd_4158_);
lean_closure_set(v___f_4176_, 1, v_toPure_4127_);
v___x_4177_ = lean_apply_4(v_toBind_4128_, lean_box(0), lean_box(0), v___x_4175_, v___f_4176_);
v___x_4178_ = lean_apply_4(v_toBind_4128_, lean_box(0), lean_box(0), v___x_4177_, v___f_4173_);
return v___x_4178_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___boxed(lean_object** _args){
lean_object* v_e_4181_ = _args[0];
lean_object* v_inst_4182_ = _args[1];
lean_object* v_inst_4183_ = _args[2];
lean_object* v_toPure_4184_ = _args[3];
lean_object* v_toBind_4185_ = _args[4];
lean_object* v_inst_4186_ = _args[5];
lean_object* v_simpAtom_4187_ = _args[6];
lean_object* v_a_4188_ = _args[7];
lean_object* v___f_4189_ = _args[8];
lean_object* v___f_4190_ = _args[9];
lean_object* v___f_4191_ = _args[10];
lean_object* v___f_4192_ = _args[11];
lean_object* v___f_4193_ = _args[12];
lean_object* v___f_4194_ = _args[13];
lean_object* v___f_4195_ = _args[14];
lean_object* v___f_4196_ = _args[15];
lean_object* v___f_4197_ = _args[16];
lean_object* v___f_4198_ = _args[17];
lean_object* v___f_4199_ = _args[18];
lean_object* v___f_4200_ = _args[19];
lean_object* v___f_4201_ = _args[20];
lean_object* v___f_4202_ = _args[21];
lean_object* v___f_4203_ = _args[22];
lean_object* v___f_4204_ = _args[23];
lean_object* v___f_4205_ = _args[24];
lean_object* v___f_4206_ = _args[25];
lean_object* v___f_4207_ = _args[26];
lean_object* v_____x_4208_ = _args[27];
_start:
{
lean_object* v_res_4209_; 
v_res_4209_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46(v_e_4181_, v_inst_4182_, v_inst_4183_, v_toPure_4184_, v_toBind_4185_, v_inst_4186_, v_simpAtom_4187_, v_a_4188_, v___f_4189_, v___f_4190_, v___f_4191_, v___f_4192_, v___f_4193_, v___f_4194_, v___f_4195_, v___f_4196_, v___f_4197_, v___f_4198_, v___f_4199_, v___f_4200_, v___f_4201_, v___f_4202_, v___f_4203_, v___f_4204_, v___f_4205_, v___f_4206_, v___f_4207_, v_____x_4208_);
lean_dec_ref(v_a_4188_);
return v_res_4209_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(lean_object* v_inst_4210_, lean_object* v_inst_4211_, lean_object* v_inst_4212_, lean_object* v_simpAtom_4213_, lean_object* v_e_4214_, lean_object* v_a_4215_, lean_object* v_a_4216_){
_start:
{
lean_object* v___f_4217_; lean_object* v___f_4218_; lean_object* v___f_4219_; lean_object* v___f_4220_; lean_object* v___x_4221_; lean_object* v___x_4222_; lean_object* v___x_4223_; lean_object* v___x_4224_; lean_object* v___x_4225_; lean_object* v___x_4226_; lean_object* v_toApplicative_4227_; lean_object* v_toBind_4228_; lean_object* v_toPure_4229_; lean_object* v___f_4230_; lean_object* v___f_4231_; lean_object* v___f_4232_; lean_object* v___f_4233_; lean_object* v___f_4234_; lean_object* v___f_4235_; lean_object* v___f_4236_; lean_object* v___f_4237_; lean_object* v___f_4238_; lean_object* v___f_4239_; lean_object* v___f_4240_; lean_object* v___f_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; lean_object* v___f_4244_; lean_object* v___f_4245_; lean_object* v___x_4246_; lean_object* v___x_4247_; lean_object* v___x_4248_; 
lean_inc_ref_n(v_inst_4210_, 9);
v___f_4217_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4217_, 0, v_inst_4210_);
v___f_4218_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4218_, 0, v_inst_4210_);
v___f_4219_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_4219_, 0, v_inst_4210_);
v___f_4220_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_4220_, 0, v_inst_4210_);
v___x_4221_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4221_, 0, lean_box(0));
lean_closure_set(v___x_4221_, 1, lean_box(0));
lean_closure_set(v___x_4221_, 2, v_inst_4210_);
v___x_4222_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4222_, 0, v___x_4221_);
lean_ctor_set(v___x_4222_, 1, v___f_4217_);
v___x_4223_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4223_, 0, lean_box(0));
lean_closure_set(v___x_4223_, 1, lean_box(0));
lean_closure_set(v___x_4223_, 2, v_inst_4210_);
v___x_4224_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4224_, 0, v___x_4222_);
lean_ctor_set(v___x_4224_, 1, v___x_4223_);
lean_ctor_set(v___x_4224_, 2, v___f_4218_);
lean_ctor_set(v___x_4224_, 3, v___f_4219_);
lean_ctor_set(v___x_4224_, 4, v___f_4220_);
v___x_4225_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4225_, 0, lean_box(0));
lean_closure_set(v___x_4225_, 1, lean_box(0));
lean_closure_set(v___x_4225_, 2, v_inst_4210_);
v___x_4226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4226_, 0, v___x_4224_);
lean_ctor_set(v___x_4226_, 1, v___x_4225_);
v_toApplicative_4227_ = lean_ctor_get(v_inst_4210_, 0);
v_toBind_4228_ = lean_ctor_get(v_inst_4210_, 1);
lean_inc_n(v_toBind_4228_, 4);
v_toPure_4229_ = lean_ctor_get(v_toApplicative_4227_, 1);
lean_inc_n(v_toPure_4229_, 3);
lean_inc(v_simpAtom_4213_);
lean_inc(v_inst_4212_);
lean_inc_n(v_inst_4211_, 2);
lean_inc_ref_n(v_e_4214_, 3);
v___f_4230_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__1___boxed), 9, 6);
lean_closure_set(v___f_4230_, 0, v_e_4214_);
lean_closure_set(v___f_4230_, 1, v_inst_4210_);
lean_closure_set(v___f_4230_, 2, v_inst_4211_);
lean_closure_set(v___f_4230_, 3, v_inst_4212_);
lean_closure_set(v___f_4230_, 4, v_simpAtom_4213_);
lean_closure_set(v___f_4230_, 5, v_toBind_4228_);
lean_inc_ref_n(v_a_4215_, 3);
lean_inc_ref(v___f_4230_);
v___f_4231_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4231_, 0, v___f_4230_);
lean_closure_set(v___f_4231_, 1, v_a_4215_);
v___f_4232_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__10___boxed), 3, 2);
lean_closure_set(v___f_4232_, 0, v_e_4214_);
lean_closure_set(v___f_4232_, 1, v_inst_4210_);
v___f_4233_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__4___boxed), 15, 5);
lean_closure_set(v___f_4233_, 0, v_e_4214_);
lean_closure_set(v___f_4233_, 1, v_inst_4211_);
lean_closure_set(v___f_4233_, 2, v_toPure_4229_);
lean_closure_set(v___f_4233_, 3, v_toBind_4228_);
lean_closure_set(v___f_4233_, 4, v___f_4232_);
v___f_4234_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__0));
v___f_4235_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__1));
v___f_4236_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__2));
v___f_4237_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__3));
v___f_4238_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__4));
v___f_4239_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__5));
v___f_4240_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__6));
v___f_4241_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___closed__7));
v___x_4242_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode));
v___x_4243_ = l_instInhabitedOfMonad___redArg(v___x_4226_, v___x_4242_);
v___f_4244_ = lean_alloc_closure((void*)(l_instInhabitedReaderT___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_4244_, 0, v___x_4243_);
lean_inc_ref_n(v___f_4231_, 7);
v___f_4245_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__46___boxed), 28, 27);
lean_closure_set(v___f_4245_, 0, v_e_4214_);
lean_closure_set(v___f_4245_, 1, v_inst_4210_);
lean_closure_set(v___f_4245_, 2, v_inst_4211_);
lean_closure_set(v___f_4245_, 3, v_toPure_4229_);
lean_closure_set(v___f_4245_, 4, v_toBind_4228_);
lean_closure_set(v___f_4245_, 5, v_inst_4212_);
lean_closure_set(v___f_4245_, 6, v_simpAtom_4213_);
lean_closure_set(v___f_4245_, 7, v_a_4215_);
lean_closure_set(v___f_4245_, 8, v___f_4244_);
lean_closure_set(v___f_4245_, 9, v___f_4233_);
lean_closure_set(v___f_4245_, 10, v___f_4231_);
lean_closure_set(v___f_4245_, 11, v___f_4230_);
lean_closure_set(v___f_4245_, 12, v___f_4231_);
lean_closure_set(v___f_4245_, 13, v___f_4241_);
lean_closure_set(v___f_4245_, 14, v___f_4240_);
lean_closure_set(v___f_4245_, 15, v___f_4231_);
lean_closure_set(v___f_4245_, 16, v___f_4239_);
lean_closure_set(v___f_4245_, 17, v___f_4238_);
lean_closure_set(v___f_4245_, 18, v___f_4231_);
lean_closure_set(v___f_4245_, 19, v___f_4231_);
lean_closure_set(v___f_4245_, 20, v___f_4237_);
lean_closure_set(v___f_4245_, 21, v___f_4236_);
lean_closure_set(v___f_4245_, 22, v___f_4231_);
lean_closure_set(v___f_4245_, 23, v___f_4235_);
lean_closure_set(v___f_4245_, 24, v___f_4234_);
lean_closure_set(v___f_4245_, 25, v___f_4231_);
lean_closure_set(v___f_4245_, 26, v___f_4231_);
v___x_4246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4246_, 0, v_a_4215_);
lean_ctor_set(v___x_4246_, 1, v_a_4216_);
v___x_4247_ = lean_apply_2(v_toPure_4229_, lean_box(0), v___x_4246_);
v___x_4248_ = lean_apply_4(v_toBind_4228_, lean_box(0), lean_box(0), v___x_4247_, v___f_4245_);
return v___x_4248_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__33(lean_object* v___f_4249_, lean_object* v_fn_4250_, lean_object* v_fn_4251_, lean_object* v_arg_4252_, lean_object* v_arg_4253_, lean_object* v___y_4254_, lean_object* v_inst_4255_, lean_object* v_inst_4256_, lean_object* v_inst_4257_, lean_object* v_toBind_4258_, lean_object* v_toPure_4259_, lean_object* v___x_4260_, lean_object* v_mk_4261_, lean_object* v_op_4262_, lean_object* v_e_4263_, lean_object* v_fn_4264_, lean_object* v_simpAtom_4265_, lean_object* v_____x_4266_){
_start:
{
lean_object* v_fst_4267_; lean_object* v_snd_4268_; lean_object* v___f_4269_; lean_object* v___x_4270_; lean_object* v___x_4271_; 
v_fst_4267_ = lean_ctor_get(v_____x_4266_, 0);
lean_inc(v_fst_4267_);
v_snd_4268_ = lean_ctor_get(v_____x_4266_, 1);
lean_inc(v_snd_4268_);
lean_dec_ref(v_____x_4266_);
lean_inc(v_toBind_4258_);
lean_inc(v_inst_4257_);
lean_inc(v_inst_4256_);
lean_inc_ref(v_inst_4255_);
lean_inc_ref(v___y_4254_);
lean_inc_ref(v_arg_4253_);
v___f_4269_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___lam__32___boxed), 18, 17);
lean_closure_set(v___f_4269_, 0, v___f_4249_);
lean_closure_set(v___f_4269_, 1, v_fn_4250_);
lean_closure_set(v___f_4269_, 2, v_fn_4251_);
lean_closure_set(v___f_4269_, 3, v_arg_4252_);
lean_closure_set(v___f_4269_, 4, v_arg_4253_);
lean_closure_set(v___f_4269_, 5, v___y_4254_);
lean_closure_set(v___f_4269_, 6, v_inst_4255_);
lean_closure_set(v___f_4269_, 7, v_inst_4256_);
lean_closure_set(v___f_4269_, 8, v_inst_4257_);
lean_closure_set(v___f_4269_, 9, v_toBind_4258_);
lean_closure_set(v___f_4269_, 10, v_fst_4267_);
lean_closure_set(v___f_4269_, 11, v_toPure_4259_);
lean_closure_set(v___f_4269_, 12, v___x_4260_);
lean_closure_set(v___f_4269_, 13, v_mk_4261_);
lean_closure_set(v___f_4269_, 14, v_op_4262_);
lean_closure_set(v___f_4269_, 15, v_e_4263_);
lean_closure_set(v___f_4269_, 16, v_fn_4264_);
v___x_4270_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4255_, v_inst_4256_, v_inst_4257_, v_simpAtom_4265_, v_arg_4253_, v___y_4254_, v_snd_4268_);
v___x_4271_ = lean_apply_4(v_toBind_4258_, lean_box(0), lean_box(0), v___x_4270_, v___f_4269_);
return v___x_4271_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg___boxed(lean_object* v_inst_4272_, lean_object* v_inst_4273_, lean_object* v_inst_4274_, lean_object* v_simpAtom_4275_, lean_object* v_e_4276_, lean_object* v_a_4277_, lean_object* v_a_4278_){
_start:
{
lean_object* v_res_4279_; 
v_res_4279_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4272_, v_inst_4273_, v_inst_4274_, v_simpAtom_4275_, v_e_4276_, v_a_4277_, v_a_4278_);
lean_dec_ref(v_a_4277_);
return v_res_4279_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit(lean_object* v_m_4280_, lean_object* v_inst_4281_, lean_object* v_inst_4282_, lean_object* v_inst_4283_, lean_object* v_simpAtom_4284_, lean_object* v_e_4285_, lean_object* v_a_4286_, lean_object* v_a_4287_){
_start:
{
lean_object* v___x_4288_; 
v___x_4288_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4281_, v_inst_4282_, v_inst_4283_, v_simpAtom_4284_, v_e_4285_, v_a_4286_, v_a_4287_);
return v___x_4288_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___boxed(lean_object* v_m_4289_, lean_object* v_inst_4290_, lean_object* v_inst_4291_, lean_object* v_inst_4292_, lean_object* v_simpAtom_4293_, lean_object* v_e_4294_, lean_object* v_a_4295_, lean_object* v_a_4296_){
_start:
{
lean_object* v_res_4297_; 
v_res_4297_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit(v_m_4289_, v_inst_4290_, v_inst_4291_, v_inst_4292_, v_simpAtom_4293_, v_e_4294_, v_a_4295_, v_a_4296_);
lean_dec_ref(v_a_4295_);
return v_res_4297_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0(lean_object* v___y_4298_, lean_object* v___y_4299_, lean_object* v___y_4300_, lean_object* v___y_4301_){
_start:
{
lean_object* v___x_4303_; uint8_t v_tag_4304_; 
v___x_4303_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_4300_);
v_tag_4304_ = 0;
struct lean_results_1 _res = {v___x_4303_, v_tag_4304_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0___boxed(lean_object* v___y_4305_, lean_object* v___y_4306_, lean_object* v___y_4307_, lean_object* v___y_4308_, lean_object* v___y_4309_){
_start:
{
lean_object* v_res_4310_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__0(v___y_4305_, v___y_4306_, v___y_4307_, v___y_4308_);
v_res_4310_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4310_, 0, _res.v0);
}
lean_dec(v___y_4308_);
lean_dec_ref(v___y_4307_);
lean_dec(v___y_4306_);
lean_dec_ref(v___y_4305_);
return v_res_4310_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__1(lean_object* v_toPure_4311_, lean_object* v_____do__lift_4312_){
_start:
{
lean_object* v_fst_4313_; lean_object* v___x_4314_; 
v_fst_4313_ = lean_ctor_get(v_____do__lift_4312_, 0);
lean_inc(v_fst_4313_);
lean_dec_ref(v_____do__lift_4312_);
v___x_4314_ = lean_apply_2(v_toPure_4311_, lean_box(0), v_fst_4313_);
return v___x_4314_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1(void){
_start:
{
lean_object* v___x_4317_; 
v___x_4317_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_4317_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2(void){
_start:
{
lean_object* v___x_4318_; lean_object* v___x_4319_; 
v___x_4318_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__1);
v___x_4319_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4319_, 0, v___x_4318_);
return v___x_4319_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2(lean_object* v___x_4320_, lean_object* v_x_4321_, lean_object* v_mod_4322_, lean_object* v_toBind_4323_, lean_object* v___f_4324_, lean_object* v_____do__lift_4325_){
_start:
{
lean_object* v___x_4326_; lean_object* v_maxTerms_4327_; lean_object* v___x_4328_; lean_object* v___x_4329_; lean_object* v___x_4330_; lean_object* v___x_4331_; lean_object* v___x_4332_; lean_object* v___x_4333_; 
v___x_4326_ = l_Lean_Meta_Sym_Arith_sym_arith_maxTerms;
v_maxTerms_4327_ = l_Lean_Option_get___redArg(v___x_4320_, v_____do__lift_4325_, v___x_4326_);
v___x_4328_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__0));
v___x_4329_ = lean_obj_once(&l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2, &l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2_once, _init_l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___closed__2);
v___x_4330_ = lean_box(0);
v___x_4331_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_4331_, 0, v___x_4328_);
lean_ctor_set(v___x_4331_, 1, v___x_4329_);
lean_ctor_set(v___x_4331_, 2, v___x_4330_);
lean_ctor_set(v___x_4331_, 3, v_maxTerms_4327_);
v___x_4332_ = lean_apply_2(v_x_4321_, v_mod_4322_, v___x_4331_);
v___x_4333_ = lean_apply_4(v_toBind_4323_, lean_box(0), lean_box(0), v___x_4332_, v___f_4324_);
return v___x_4333_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___boxed(lean_object* v___x_4334_, lean_object* v_x_4335_, lean_object* v_mod_4336_, lean_object* v_toBind_4337_, lean_object* v___f_4338_, lean_object* v_____do__lift_4339_){
_start:
{
lean_object* v_res_4340_; 
v_res_4340_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2(v___x_4334_, v_x_4335_, v_mod_4336_, v_toBind_4337_, v___f_4338_, v_____do__lift_4339_);
lean_dec_ref(v_____do__lift_4339_);
return v_res_4340_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(lean_object* v_inst_4342_, lean_object* v_inst_4343_, lean_object* v_mod_4344_, lean_object* v_x_4345_){
_start:
{
lean_object* v___x_4346_; lean_object* v_toApplicative_4347_; lean_object* v_toBind_4348_; lean_object* v_toPure_4349_; lean_object* v___f_4350_; lean_object* v___x_4351_; lean_object* v___f_4352_; lean_object* v___f_4353_; lean_object* v___x_4354_; 
v___x_4346_ = l_Lean_KVMap_instValueNat;
v_toApplicative_4347_ = lean_ctor_get(v_inst_4342_, 0);
lean_inc_ref(v_toApplicative_4347_);
v_toBind_4348_ = lean_ctor_get(v_inst_4342_, 1);
lean_inc_n(v_toBind_4348_, 2);
lean_dec_ref(v_inst_4342_);
v_toPure_4349_ = lean_ctor_get(v_toApplicative_4347_, 1);
lean_inc(v_toPure_4349_);
lean_dec_ref(v_toApplicative_4347_);
v___f_4350_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___closed__0));
v___x_4351_ = lean_apply_2(v_inst_4343_, lean_box(0), v___f_4350_);
v___f_4352_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__1), 2, 1);
lean_closure_set(v___f_4352_, 0, v_toPure_4349_);
v___f_4353_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg___lam__2___boxed), 6, 5);
lean_closure_set(v___f_4353_, 0, v___x_4346_);
lean_closure_set(v___f_4353_, 1, v_x_4345_);
lean_closure_set(v___f_4353_, 2, v_mod_4344_);
lean_closure_set(v___f_4353_, 3, v_toBind_4348_);
lean_closure_set(v___f_4353_, 4, v___f_4352_);
v___x_4354_ = lean_apply_4(v_toBind_4348_, lean_box(0), lean_box(0), v___x_4351_, v___f_4353_);
return v___x_4354_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit(lean_object* v_m_4355_, lean_object* v_00_u03b1_4356_, lean_object* v_inst_4357_, lean_object* v_inst_4358_, lean_object* v_mod_4359_, lean_object* v_x_4360_){
_start:
{
lean_object* v___x_4361_; 
v___x_4361_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(v_inst_4357_, v_inst_4358_, v_mod_4359_, v_x_4360_);
return v___x_4361_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f(lean_object* v_e_4362_, lean_object* v_a_4363_, lean_object* v_a_4364_, lean_object* v_a_4365_, lean_object* v_a_4366_, lean_object* v_a_4367_, lean_object* v_a_4368_){
_start:
{
lean_object* v___x_4373_; lean_object* v_val_4375_; lean_object* v___y_4376_; lean_object* v___y_4377_; lean_object* v___y_4378_; lean_object* v___y_4379_; lean_object* v___y_4380_; lean_object* v___y_4381_; lean_object* v_00_u03b1_4402_; lean_object* v_00_u03b2_4403_; lean_object* v_00_u03b3_4404_; lean_object* v___y_4405_; lean_object* v___y_4406_; lean_object* v___y_4407_; lean_object* v___y_4408_; lean_object* v___y_4409_; lean_object* v___y_4410_; lean_object* v___y_4413_; uint8_t v___y_4414_; 
v___x_4373_ = l_Lean_Meta_Sym_Arith_instInhabitedModule_default;
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_4362_, v_a_4366_);
v___y_4413_ = _res.v0;
v___y_4414_ = _res.v1;
}
if (v___y_4414_ == 0)
{
lean_object* v___x_4415_; uint8_t v___x_4416_; 
v___x_4415_ = l_Lean_Expr_cleanupAnnotations(v___y_4413_);
lean_dec(v___y_4413_);
v___x_4416_ = l_Lean_Expr_isApp(v___x_4415_);
if (v___x_4416_ == 0)
{
lean_dec_ref(v___x_4415_);
goto v___jp_4370_;
}
else
{
lean_object* v___x_4417_; uint8_t v___x_4418_; 
v___x_4417_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4415_);
lean_dec_ref(v___x_4415_);
v___x_4418_ = l_Lean_Expr_isApp(v___x_4417_);
if (v___x_4418_ == 0)
{
lean_dec_ref(v___x_4417_);
goto v___jp_4370_;
}
else
{
lean_object* v___x_4419_; uint8_t v___x_4420_; 
v___x_4419_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4417_);
lean_dec_ref(v___x_4417_);
v___x_4420_ = l_Lean_Expr_isApp(v___x_4419_);
if (v___x_4420_ == 0)
{
lean_dec_ref(v___x_4419_);
goto v___jp_4370_;
}
else
{
lean_object* v___x_4421_; lean_object* v___x_4422_; uint8_t v___x_4423_; 
v___x_4421_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4419_);
v___x_4422_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__14));
v___x_4423_ = l_Lean_Expr_isConstOf(v___x_4421_, v___x_4422_);
if (v___x_4423_ == 0)
{
uint8_t v___x_4424_; 
lean_dec_ref(v___x_4419_);
v___x_4424_ = l_Lean_Expr_isApp(v___x_4421_);
if (v___x_4424_ == 0)
{
lean_dec_ref(v___x_4421_);
goto v___jp_4370_;
}
else
{
lean_object* v___x_4425_; uint8_t v___x_4426_; 
v___x_4425_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4421_);
v___x_4426_ = l_Lean_Expr_isApp(v___x_4425_);
if (v___x_4426_ == 0)
{
lean_dec_ref(v___x_4425_);
lean_dec_ref(v___x_4421_);
goto v___jp_4370_;
}
else
{
lean_object* v___x_4427_; uint8_t v___x_4428_; 
v___x_4427_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4425_);
v___x_4428_ = l_Lean_Expr_isApp(v___x_4427_);
if (v___x_4428_ == 0)
{
lean_dec_ref(v___x_4427_);
lean_dec_ref(v___x_4425_);
lean_dec_ref(v___x_4421_);
goto v___jp_4370_;
}
else
{
lean_object* v_arg_4429_; lean_object* v_arg_4430_; lean_object* v_arg_4435_; lean_object* v___x_4436_; lean_object* v___x_4437_; uint8_t v___x_4438_; 
v_arg_4429_ = lean_ctor_get(v___x_4421_, 1);
lean_inc_ref(v_arg_4429_);
lean_dec_ref(v___x_4421_);
v_arg_4430_ = lean_ctor_get(v___x_4425_, 1);
lean_inc_ref(v_arg_4430_);
lean_dec_ref(v___x_4425_);
v_arg_4435_ = lean_ctor_get(v___x_4427_, 1);
lean_inc_ref(v_arg_4435_);
v___x_4436_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4427_);
lean_dec_ref(v___x_4427_);
v___x_4437_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Functions_0__Lean_Meta_Sym_Arith_mkSMulFn___at___00Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0_spec__1___closed__6));
v___x_4438_ = l_Lean_Expr_isConstOf(v___x_4436_, v___x_4437_);
if (v___x_4438_ == 0)
{
lean_object* v___x_4439_; uint8_t v___x_4440_; 
v___x_4439_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__6));
v___x_4440_ = l_Lean_Expr_isConstOf(v___x_4436_, v___x_4439_);
if (v___x_4440_ == 0)
{
lean_object* v___x_4441_; uint8_t v___x_4442_; 
v___x_4441_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_mkModule___at___00__private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_tryModule_x3f_spec__0___closed__31));
v___x_4442_ = l_Lean_Expr_isConstOf(v___x_4436_, v___x_4441_);
lean_dec_ref(v___x_4436_);
if (v___x_4442_ == 0)
{
lean_dec_ref(v_arg_4435_);
lean_dec_ref(v_arg_4430_);
lean_dec_ref(v_arg_4429_);
goto v___jp_4370_;
}
else
{
v_00_u03b1_4402_ = v_arg_4435_;
v_00_u03b2_4403_ = v_arg_4430_;
v_00_u03b3_4404_ = v_arg_4429_;
v___y_4405_ = v_a_4363_;
v___y_4406_ = v_a_4364_;
v___y_4407_ = v_a_4365_;
v___y_4408_ = v_a_4366_;
v___y_4409_ = v_a_4367_;
v___y_4410_ = v_a_4368_;
goto v___jp_4401_;
}
}
else
{
lean_dec_ref(v___x_4436_);
v_00_u03b1_4402_ = v_arg_4435_;
v_00_u03b2_4403_ = v_arg_4430_;
v_00_u03b3_4404_ = v_arg_4429_;
v___y_4405_ = v_a_4363_;
v___y_4406_ = v_a_4364_;
v___y_4407_ = v_a_4365_;
v___y_4408_ = v_a_4366_;
v___y_4409_ = v_a_4367_;
v___y_4410_ = v_a_4368_;
goto v___jp_4401_;
}
}
else
{
lean_object* v___x_4443_; uint8_t v___x_4444_; 
lean_dec_ref(v___x_4436_);
v___x_4443_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_isCarrierNumeral_x3f___redArg___closed__1));
v___x_4444_ = l_Lean_Expr_isConstOf(v_arg_4435_, v___x_4443_);
if (v___x_4444_ == 0)
{
lean_object* v___x_4445_; uint8_t v___x_4446_; 
v___x_4445_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__3___closed__5));
v___x_4446_ = l_Lean_Expr_isConstOf(v_arg_4435_, v___x_4445_);
lean_dec_ref(v_arg_4435_);
if (v___x_4446_ == 0)
{
lean_dec_ref(v_arg_4430_);
lean_dec_ref(v_arg_4429_);
goto v___jp_4370_;
}
else
{
goto v___jp_4431_;
}
}
else
{
lean_dec_ref(v_arg_4435_);
goto v___jp_4431_;
}
}
v___jp_4431_:
{
size_t v___x_4432_; size_t v___x_4433_; uint8_t v___x_4434_; 
v___x_4432_ = lean_ptr_addr(v_arg_4430_);
v___x_4433_ = lean_ptr_addr(v_arg_4429_);
lean_dec_ref(v_arg_4429_);
v___x_4434_ = lean_usize_dec_eq(v___x_4432_, v___x_4433_);
if (v___x_4434_ == 0)
{
lean_dec_ref(v_arg_4430_);
goto v___jp_4370_;
}
else
{
v_val_4375_ = v_arg_4430_;
v___y_4376_ = v_a_4363_;
v___y_4377_ = v_a_4364_;
v___y_4378_ = v_a_4365_;
v___y_4379_ = v_a_4366_;
v___y_4380_ = v_a_4367_;
v___y_4381_ = v_a_4368_;
goto v___jp_4374_;
}
}
}
}
}
}
else
{
lean_object* v_arg_4447_; 
lean_dec_ref(v___x_4421_);
v_arg_4447_ = lean_ctor_get(v___x_4419_, 1);
lean_inc_ref(v_arg_4447_);
lean_dec_ref(v___x_4419_);
v_val_4375_ = v_arg_4447_;
v___y_4376_ = v_a_4363_;
v___y_4377_ = v_a_4364_;
v___y_4378_ = v_a_4365_;
v___y_4379_ = v_a_4366_;
v___y_4380_ = v_a_4367_;
v___y_4381_ = v_a_4368_;
goto v___jp_4374_;
}
}
}
}
}
else
{
uint8_t v_tag_4448_; 
v_tag_4448_ = 1;
struct lean_results_1 _res = {v___y_4413_, v_tag_4448_};
return _res;
}
v___jp_4370_:
{
lean_object* v___x_4371_; uint8_t v_tag_4372_; 
v___x_4371_ = lean_box(0);
v_tag_4372_ = 0;
struct lean_results_1 _res = {v___x_4371_, v_tag_4372_};
return _res;
}
v___jp_4374_:
{
lean_object* v___y_4382_; uint8_t v___y_4383_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_classifyModule_x3f(v_val_4375_, v___y_4376_, v___y_4377_, v___y_4378_, v___y_4379_, v___y_4380_, v___y_4381_);
v___y_4382_ = _res.v0;
v___y_4383_ = _res.v1;
}
if (v___y_4383_ == 0)
{
if (lean_obj_tag(v___y_4382_) == 1)
{
lean_object* v_val_4384_; lean_object* v___x_4386_; uint8_t v_isShared_4387_; uint8_t v_isSharedCheck_4397_; 
v_val_4384_ = lean_ctor_get(v___y_4382_, 0);
v_isSharedCheck_4397_ = !lean_is_exclusive(v___y_4382_);
if (v_isSharedCheck_4397_ == 0)
{
v___x_4386_ = v___y_4382_;
v_isShared_4387_ = v_isSharedCheck_4397_;
goto v_resetjp_4385_;
}
else
{
lean_inc(v_val_4384_);
lean_dec(v___y_4382_);
v___x_4386_ = lean_box(0);
v_isShared_4387_ = v_isSharedCheck_4397_;
goto v_resetjp_4385_;
}
v_resetjp_4385_:
{
lean_object* v___y_4388_; uint8_t v___y_4389_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Arith_getArithState___redArg(v___y_4377_, v___y_4380_);
v___y_4388_ = _res.v0;
v___y_4389_ = _res.v1;
}
if (v___y_4389_ == 0)
{
lean_object* v_modules_4390_; lean_object* v___x_4391_; lean_object* v___x_4393_; 
v_modules_4390_ = lean_ctor_get(v___y_4388_, 8);
lean_inc_ref(v_modules_4390_);
lean_dec(v___y_4388_);
v___x_4391_ = lean_array_get(v___x_4373_, v_modules_4390_, v_val_4384_);
lean_dec(v_val_4384_);
lean_dec_ref(v_modules_4390_);
if (v_isShared_4387_ == 0)
{
lean_ctor_set(v___x_4386_, 0, v___x_4391_);
v___x_4393_ = v___x_4386_;
goto v_reusejp_4392_;
}
else
{
lean_object* v_reuseFailAlloc_4395_; 
v_reuseFailAlloc_4395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4395_, 0, v___x_4391_);
v___x_4393_ = v_reuseFailAlloc_4395_;
goto v_reusejp_4392_;
}
v_reusejp_4392_:
{
uint8_t v_tag_4394_; 
v_tag_4394_ = 0;
struct lean_results_1 _res = {v___x_4393_, v_tag_4394_};
return _res;
}
}
else
{
uint8_t v_tag_4396_; 
lean_del_object(v___x_4386_);
lean_dec(v_val_4384_);
v_tag_4396_ = 1;
struct lean_results_1 _res = {v___y_4388_, v_tag_4396_};
return _res;
}
}
}
else
{
lean_object* v___x_4398_; uint8_t v_tag_4399_; 
lean_dec(v___y_4382_);
v___x_4398_ = lean_box(0);
v_tag_4399_ = 0;
struct lean_results_1 _res = {v___x_4398_, v_tag_4399_};
return _res;
}
}
else
{
uint8_t v_tag_4400_; 
v_tag_4400_ = 1;
struct lean_results_1 _res = {v___y_4382_, v_tag_4400_};
return _res;
}
}
v___jp_4401_:
{
lean_object* v___x_4411_; 
v___x_4411_ = l_Lean_Meta_Sym_Arith_homoType_x3f(v_00_u03b1_4402_, v_00_u03b2_4403_, v_00_u03b3_4404_);
lean_dec_ref(v_00_u03b3_4404_);
lean_dec_ref(v_00_u03b2_4403_);
if (lean_obj_tag(v___x_4411_) == 1)
{
lean_object* v_val_4412_; 
v_val_4412_ = lean_ctor_get(v___x_4411_, 0);
lean_inc(v_val_4412_);
lean_dec_ref_known(v___x_4411_, 1);
v_val_4375_ = v_val_4412_;
v___y_4376_ = v___y_4405_;
v___y_4377_ = v___y_4406_;
v___y_4378_ = v___y_4407_;
v___y_4379_ = v___y_4408_;
v___y_4380_ = v___y_4409_;
v___y_4381_ = v___y_4410_;
goto v___jp_4374_;
}
else
{
lean_dec(v___x_4411_);
goto v___jp_4370_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f___boxed(lean_object* v_e_4449_, lean_object* v_a_4450_, lean_object* v_a_4451_, lean_object* v_a_4452_, lean_object* v_a_4453_, lean_object* v_a_4454_, lean_object* v_a_4455_, lean_object* v_a_4456_){
_start:
{
lean_object* v_res_4457_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f(v_e_4449_, v_a_4450_, v_a_4451_, v_a_4452_, v_a_4453_, v_a_4454_, v_a_4455_);
v_res_4457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4457_, 0, _res.v0);
}
lean_dec(v_a_4455_);
lean_dec_ref(v_a_4454_);
lean_dec(v_a_4453_);
lean_dec_ref(v_a_4452_);
lean_dec(v_a_4451_);
lean_dec_ref(v_a_4450_);
return v_res_4457_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0(lean_object* v_inst_4458_, lean_object* v_inst_4459_, lean_object* v_inst_4460_, lean_object* v_e_4461_, lean_object* v_n_4462_, lean_object* v___y_4463_, lean_object* v___y_4464_){
_start:
{
lean_object* v___x_4465_; 
v___x_4465_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_normalizeNode___redArg(v_inst_4458_, v_inst_4459_, v_inst_4460_, v_e_4461_, v_n_4462_, v___y_4463_, v___y_4464_);
return v___x_4465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0___boxed(lean_object* v_inst_4466_, lean_object* v_inst_4467_, lean_object* v_inst_4468_, lean_object* v_e_4469_, lean_object* v_n_4470_, lean_object* v___y_4471_, lean_object* v___y_4472_){
_start:
{
lean_object* v_res_4473_; 
v_res_4473_ = l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0(v_inst_4466_, v_inst_4467_, v_inst_4468_, v_e_4469_, v_n_4470_, v___y_4471_, v___y_4472_);
lean_dec_ref(v___y_4471_);
return v_res_4473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__1(lean_object* v_inst_4474_, lean_object* v_inst_4475_, lean_object* v_inst_4476_, lean_object* v_simpAtom_4477_, lean_object* v_e_4478_, lean_object* v___x_4479_, lean_object* v___f_4480_, lean_object* v_toPure_4481_, lean_object* v_____x_4482_){
_start:
{
if (lean_obj_tag(v_____x_4482_) == 1)
{
lean_object* v_val_4483_; lean_object* v___x_4484_; lean_object* v___x_4485_; lean_object* v___x_4486_; 
lean_dec(v_toPure_4481_);
v_val_4483_ = lean_ctor_get(v_____x_4482_, 0);
lean_inc(v_val_4483_);
lean_dec_ref_known(v_____x_4482_, 1);
lean_inc(v_inst_4476_);
lean_inc_ref(v_inst_4474_);
v___x_4484_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___boxed), 8, 6);
lean_closure_set(v___x_4484_, 0, lean_box(0));
lean_closure_set(v___x_4484_, 1, v_inst_4474_);
lean_closure_set(v___x_4484_, 2, v_inst_4475_);
lean_closure_set(v___x_4484_, 3, v_inst_4476_);
lean_closure_set(v___x_4484_, 4, v_simpAtom_4477_);
lean_closure_set(v___x_4484_, 5, v_e_4478_);
v___x_4485_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_4485_, 0, lean_box(0));
lean_closure_set(v___x_4485_, 1, lean_box(0));
lean_closure_set(v___x_4485_, 2, v___x_4479_);
lean_closure_set(v___x_4485_, 3, lean_box(0));
lean_closure_set(v___x_4485_, 4, lean_box(0));
lean_closure_set(v___x_4485_, 5, v___x_4484_);
lean_closure_set(v___x_4485_, 6, v___f_4480_);
v___x_4486_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(v_inst_4474_, v_inst_4476_, v_val_4483_, v___x_4485_);
return v___x_4486_;
}
else
{
lean_object* v___x_4487_; lean_object* v___x_4488_; 
lean_dec(v_____x_4482_);
lean_dec(v___f_4480_);
lean_dec_ref(v___x_4479_);
lean_dec_ref(v_e_4478_);
lean_dec(v_simpAtom_4477_);
lean_dec(v_inst_4476_);
lean_dec(v_inst_4475_);
lean_dec_ref(v_inst_4474_);
v___x_4487_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_instInhabitedNode___closed__0));
v___x_4488_ = lean_apply_2(v_toPure_4481_, lean_box(0), v___x_4487_);
return v___x_4488_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg(lean_object* v_inst_4489_, lean_object* v_inst_4490_, lean_object* v_inst_4491_, lean_object* v_e_4492_, lean_object* v_simpAtom_4493_){
_start:
{
lean_object* v_toApplicative_4494_; lean_object* v_toBind_4495_; lean_object* v___f_4496_; lean_object* v___f_4497_; lean_object* v___f_4498_; lean_object* v___f_4499_; lean_object* v___x_4500_; lean_object* v___x_4501_; lean_object* v___x_4502_; lean_object* v___x_4503_; lean_object* v___x_4504_; lean_object* v___x_4505_; lean_object* v_toPure_4506_; lean_object* v___f_4507_; lean_object* v___x_4508_; lean_object* v___x_4509_; lean_object* v___f_4510_; lean_object* v___x_4511_; 
v_toApplicative_4494_ = lean_ctor_get(v_inst_4489_, 0);
v_toBind_4495_ = lean_ctor_get(v_inst_4489_, 1);
lean_inc(v_toBind_4495_);
lean_inc_ref_n(v_inst_4489_, 8);
v___f_4496_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4496_, 0, v_inst_4489_);
v___f_4497_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4497_, 0, v_inst_4489_);
v___f_4498_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_4498_, 0, v_inst_4489_);
v___f_4499_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_4499_, 0, v_inst_4489_);
v___x_4500_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4500_, 0, lean_box(0));
lean_closure_set(v___x_4500_, 1, lean_box(0));
lean_closure_set(v___x_4500_, 2, v_inst_4489_);
v___x_4501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4501_, 0, v___x_4500_);
lean_ctor_set(v___x_4501_, 1, v___f_4496_);
v___x_4502_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4502_, 0, lean_box(0));
lean_closure_set(v___x_4502_, 1, lean_box(0));
lean_closure_set(v___x_4502_, 2, v_inst_4489_);
v___x_4503_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4503_, 0, v___x_4501_);
lean_ctor_set(v___x_4503_, 1, v___x_4502_);
lean_ctor_set(v___x_4503_, 2, v___f_4497_);
lean_ctor_set(v___x_4503_, 3, v___f_4498_);
lean_ctor_set(v___x_4503_, 4, v___f_4499_);
v___x_4504_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4504_, 0, lean_box(0));
lean_closure_set(v___x_4504_, 1, lean_box(0));
lean_closure_set(v___x_4504_, 2, v_inst_4489_);
v___x_4505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4505_, 0, v___x_4503_);
lean_ctor_set(v___x_4505_, 1, v___x_4504_);
v_toPure_4506_ = lean_ctor_get(v_toApplicative_4494_, 1);
lean_inc(v_toPure_4506_);
lean_inc_ref_n(v_e_4492_, 2);
lean_inc(v_inst_4491_);
lean_inc_n(v_inst_4490_, 2);
v___f_4507_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__0___boxed), 7, 4);
lean_closure_set(v___f_4507_, 0, v_inst_4489_);
lean_closure_set(v___f_4507_, 1, v_inst_4490_);
lean_closure_set(v___f_4507_, 2, v_inst_4491_);
lean_closure_set(v___f_4507_, 3, v_e_4492_);
v___x_4508_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getModuleOf_x3f___boxed), 8, 1);
lean_closure_set(v___x_4508_, 0, v_e_4492_);
v___x_4509_ = lean_apply_2(v_inst_4490_, lean_box(0), v___x_4508_);
v___f_4510_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg___lam__1), 9, 8);
lean_closure_set(v___f_4510_, 0, v_inst_4489_);
lean_closure_set(v___f_4510_, 1, v_inst_4490_);
lean_closure_set(v___f_4510_, 2, v_inst_4491_);
lean_closure_set(v___f_4510_, 3, v_simpAtom_4493_);
lean_closure_set(v___f_4510_, 4, v_e_4492_);
lean_closure_set(v___f_4510_, 5, v___x_4505_);
lean_closure_set(v___f_4510_, 6, v___f_4507_);
lean_closure_set(v___f_4510_, 7, v_toPure_4506_);
v___x_4511_ = lean_apply_4(v_toBind_4495_, lean_box(0), lean_box(0), v___x_4509_, v___f_4510_);
return v___x_4511_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_normalizeAdd_x3f(lean_object* v_m_4512_, lean_object* v_inst_4513_, lean_object* v_inst_4514_, lean_object* v_inst_4515_, lean_object* v_e_4516_, lean_object* v_simpAtom_4517_){
_start:
{
lean_object* v___x_4518_; 
v___x_4518_ = l_Lean_Meta_Sym_Arith_normalizeAdd_x3f___redArg(v_inst_4513_, v_inst_4514_, v_inst_4515_, v_e_4516_, v_simpAtom_4517_);
return v___x_4518_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0(lean_object* v_e_4519_, lean_object* v_toPure_4520_, lean_object* v_h_4521_, lean_object* v___y_4522_, lean_object* v___y_4523_){
_start:
{
lean_object* v___x_4524_; lean_object* v___x_4525_; lean_object* v___x_4526_; lean_object* v___x_4527_; 
v___x_4524_ = l_Lean_Meta_mkExpectedPropHint(v_h_4521_, v_e_4519_);
v___x_4525_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4525_, 0, v___x_4524_);
v___x_4526_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4526_, 0, v___x_4525_);
lean_ctor_set(v___x_4526_, 1, v___y_4523_);
v___x_4527_ = lean_apply_2(v_toPure_4520_, lean_box(0), v___x_4526_);
return v___x_4527_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0___boxed(lean_object* v_e_4528_, lean_object* v_toPure_4529_, lean_object* v_h_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_){
_start:
{
lean_object* v_res_4533_; 
v_res_4533_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0(v_e_4528_, v_toPure_4529_, v_h_4530_, v___y_4531_, v___y_4532_);
lean_dec_ref(v___y_4531_);
return v_res_4533_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2(lean_object* v___f_4534_, lean_object* v___y_4535_, lean_object* v_____x_4536_){
_start:
{
lean_object* v_fst_4537_; lean_object* v_snd_4538_; lean_object* v___x_4539_; 
v_fst_4537_ = lean_ctor_get(v_____x_4536_, 0);
lean_inc(v_fst_4537_);
v_snd_4538_ = lean_ctor_get(v_____x_4536_, 1);
lean_inc(v_snd_4538_);
lean_dec_ref(v_____x_4536_);
lean_inc_ref(v___y_4535_);
v___x_4539_ = lean_apply_3(v___f_4534_, v_fst_4537_, v___y_4535_, v_snd_4538_);
return v___x_4539_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed(lean_object* v___f_4540_, lean_object* v___y_4541_, lean_object* v_____x_4542_){
_start:
{
lean_object* v_res_4543_; 
v_res_4543_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2(v___f_4540_, v___y_4541_, v_____x_4542_);
lean_dec_ref(v___y_4541_);
return v_res_4543_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__1(lean_object* v___y_4544_, lean_object* v_toPure_4545_, lean_object* v_a_4546_){
_start:
{
lean_object* v___x_4547_; lean_object* v___x_4548_; 
v___x_4547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4547_, 0, v_a_4546_);
lean_ctor_set(v___x_4547_, 1, v___y_4544_);
v___x_4548_ = lean_apply_2(v_toPure_4545_, lean_box(0), v___x_4547_);
return v___x_4548_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4(lean_object* v_r_4550_, lean_object* v___f_4551_, lean_object* v_toPure_4552_, lean_object* v_toBind_4553_, lean_object* v_mod_4554_, lean_object* v___x_4555_, lean_object* v_arg_4556_, lean_object* v_arg_4557_, lean_object* v___x_4558_, lean_object* v_arg_4559_, lean_object* v_inst_4560_, lean_object* v_h_4561_, lean_object* v___y_4562_, lean_object* v___y_4563_){
_start:
{
if (lean_ptr_tag(v_r_4550_) == 0)
{
lean_object* v___f_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; lean_object* v___x_4567_; 
lean_dec_ref_known(v_r_4550_, 0);
lean_dec(v_inst_4560_);
lean_dec_ref(v_arg_4559_);
lean_dec_ref(v___x_4558_);
lean_dec_ref(v_arg_4557_);
lean_dec_ref(v_arg_4556_);
lean_dec_ref(v___x_4555_);
lean_dec_ref(v_mod_4554_);
lean_inc_ref(v___y_4562_);
v___f_4564_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4564_, 0, v___f_4551_);
lean_closure_set(v___f_4564_, 1, v___y_4562_);
v___x_4565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4565_, 0, v_h_4561_);
lean_ctor_set(v___x_4565_, 1, v___y_4563_);
v___x_4566_ = lean_apply_2(v_toPure_4552_, lean_box(0), v___x_4565_);
v___x_4567_ = lean_apply_4(v_toBind_4553_, lean_box(0), lean_box(0), v___x_4566_, v___f_4564_);
return v___x_4567_;
}
else
{
lean_object* v_proof_4568_; lean_object* v_u_4569_; lean_object* v___f_4570_; lean_object* v___f_4571_; lean_object* v___x_4572_; lean_object* v___x_4573_; lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; lean_object* v___x_4577_; lean_object* v___x_4578_; lean_object* v___x_4579_; lean_object* v___x_4580_; lean_object* v___x_4581_; lean_object* v___x_4582_; 
v_proof_4568_ = lean_ctor_get(v_r_4550_, 1);
lean_inc_ref(v_proof_4568_);
lean_dec_ref_known(v_r_4550_, 2);
v_u_4569_ = lean_ctor_get(v_mod_4554_, 2);
lean_inc(v_u_4569_);
lean_dec_ref(v_mod_4554_);
v___f_4570_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__1), 3, 2);
lean_closure_set(v___f_4570_, 0, v___y_4563_);
lean_closure_set(v___f_4570_, 1, v_toPure_4552_);
lean_inc_ref(v___y_4562_);
v___f_4571_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4571_, 0, v___f_4551_);
lean_closure_set(v___f_4571_, 1, v___y_4562_);
v___x_4572_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___closed__0));
v___x_4573_ = l_Lean_Name_mkStr2(v___x_4555_, v___x_4572_);
v___x_4574_ = l_Lean_Level_succ___override(v_u_4569_);
v___x_4575_ = lean_box(0);
v___x_4576_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4576_, 0, v___x_4574_);
lean_ctor_set(v___x_4576_, 1, v___x_4575_);
v___x_4577_ = l_Lean_mkConst(v___x_4573_, v___x_4576_);
lean_inc_ref(v___x_4558_);
lean_inc_ref(v_arg_4557_);
v___x_4578_ = l_Lean_mkApp4(v___x_4577_, v_arg_4556_, v_arg_4557_, v___x_4558_, v_proof_4568_);
v___x_4579_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkEqTrans___boxed), 12, 5);
lean_closure_set(v___x_4579_, 0, v_arg_4559_);
lean_closure_set(v___x_4579_, 1, v___x_4558_);
lean_closure_set(v___x_4579_, 2, v_h_4561_);
lean_closure_set(v___x_4579_, 3, v_arg_4557_);
lean_closure_set(v___x_4579_, 4, v___x_4578_);
v___x_4580_ = lean_apply_2(v_inst_4560_, lean_box(0), v___x_4579_);
lean_inc(v_toBind_4553_);
v___x_4581_ = lean_apply_4(v_toBind_4553_, lean_box(0), lean_box(0), v___x_4580_, v___f_4570_);
v___x_4582_ = lean_apply_4(v_toBind_4553_, lean_box(0), lean_box(0), v___x_4581_, v___f_4571_);
return v___x_4582_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___boxed(lean_object* v_r_4583_, lean_object* v___f_4584_, lean_object* v_toPure_4585_, lean_object* v_toBind_4586_, lean_object* v_mod_4587_, lean_object* v___x_4588_, lean_object* v_arg_4589_, lean_object* v_arg_4590_, lean_object* v___x_4591_, lean_object* v_arg_4592_, lean_object* v_inst_4593_, lean_object* v_h_4594_, lean_object* v___y_4595_, lean_object* v___y_4596_){
_start:
{
lean_object* v_res_4597_; 
v_res_4597_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4(v_r_4583_, v___f_4584_, v_toPure_4585_, v_toBind_4586_, v_mod_4587_, v___x_4588_, v_arg_4589_, v_arg_4590_, v___x_4591_, v_arg_4592_, v_inst_4593_, v_h_4594_, v___y_4595_, v___y_4596_);
lean_dec_ref(v___y_4595_);
return v_res_4597_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__7(lean_object* v_r_4598_, lean_object* v_toPure_4599_, lean_object* v_toBind_4600_, lean_object* v___f_4601_, lean_object* v_arg_4602_, lean_object* v___x_4603_, lean_object* v___x_4604_, lean_object* v_inst_4605_, lean_object* v___f_4606_, lean_object* v_____x_4607_){
_start:
{
if (lean_ptr_tag(v_r_4598_) == 0)
{
lean_object* v___x_4608_; lean_object* v___x_4609_; 
lean_dec_ref_known(v_r_4598_, 0);
lean_dec(v___f_4606_);
lean_dec(v_inst_4605_);
lean_dec_ref(v___x_4604_);
lean_dec_ref(v___x_4603_);
lean_dec_ref(v_arg_4602_);
v___x_4608_ = lean_apply_2(v_toPure_4599_, lean_box(0), v_____x_4607_);
v___x_4609_ = lean_apply_4(v_toBind_4600_, lean_box(0), lean_box(0), v___x_4608_, v___f_4601_);
return v___x_4609_;
}
else
{
lean_object* v_fst_4610_; lean_object* v_snd_4611_; lean_object* v_proof_4612_; lean_object* v___f_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; lean_object* v___x_4616_; lean_object* v___x_4617_; 
lean_dec(v___f_4601_);
v_fst_4610_ = lean_ctor_get(v_____x_4607_, 0);
lean_inc(v_fst_4610_);
v_snd_4611_ = lean_ctor_get(v_____x_4607_, 1);
lean_inc(v_snd_4611_);
lean_dec_ref(v_____x_4607_);
v_proof_4612_ = lean_ctor_get(v_r_4598_, 1);
lean_inc_ref(v_proof_4612_);
lean_dec_ref_known(v_r_4598_, 2);
v___f_4613_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_4613_, 0, v_snd_4611_);
lean_closure_set(v___f_4613_, 1, v_toPure_4599_);
v___x_4614_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_mkEqTrans___boxed), 12, 5);
lean_closure_set(v___x_4614_, 0, v_arg_4602_);
lean_closure_set(v___x_4614_, 1, v___x_4603_);
lean_closure_set(v___x_4614_, 2, v_proof_4612_);
lean_closure_set(v___x_4614_, 3, v___x_4604_);
lean_closure_set(v___x_4614_, 4, v_fst_4610_);
v___x_4615_ = lean_apply_2(v_inst_4605_, lean_box(0), v___x_4614_);
lean_inc(v_toBind_4600_);
v___x_4616_ = lean_apply_4(v_toBind_4600_, lean_box(0), lean_box(0), v___x_4615_, v___f_4613_);
v___x_4617_ = lean_apply_4(v_toBind_4600_, lean_box(0), lean_box(0), v___x_4616_, v___f_4606_);
return v___x_4617_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3(lean_object* v_p_4618_, lean_object* v_p_4619_, lean_object* v_toPure_4620_, lean_object* v_re_4621_, lean_object* v_re_4622_, lean_object* v_arg_4623_, lean_object* v_r_4624_, lean_object* v_arg_4625_, lean_object* v_r_4626_, lean_object* v___f_4627_, lean_object* v_toBind_4628_, lean_object* v_mod_4629_, lean_object* v___x_4630_, lean_object* v_arg_4631_, lean_object* v_inst_4632_, lean_object* v___y_4633_, lean_object* v_inst_4634_, lean_object* v_____x_4635_){
_start:
{
lean_object* v_fst_4636_; lean_object* v_snd_4637_; lean_object* v_fst_4638_; lean_object* v_snd_4639_; lean_object* v___x_4641_; uint8_t v_isShared_4642_; uint8_t v_isSharedCheck_4663_; 
v_fst_4636_ = lean_ctor_get(v_____x_4635_, 0);
lean_inc(v_fst_4636_);
v_snd_4637_ = lean_ctor_get(v_____x_4635_, 1);
lean_inc(v_snd_4637_);
lean_dec_ref(v_____x_4635_);
v_fst_4638_ = lean_ctor_get(v_fst_4636_, 0);
v_snd_4639_ = lean_ctor_get(v_fst_4636_, 1);
v_isSharedCheck_4663_ = !lean_is_exclusive(v_fst_4636_);
if (v_isSharedCheck_4663_ == 0)
{
v___x_4641_ = v_fst_4636_;
v_isShared_4642_ = v_isSharedCheck_4663_;
goto v_resetjp_4640_;
}
else
{
lean_inc(v_snd_4639_);
lean_inc(v_fst_4638_);
lean_dec(v_fst_4636_);
v___x_4641_ = lean_box(0);
v_isShared_4642_ = v_isSharedCheck_4663_;
goto v_resetjp_4640_;
}
v_resetjp_4640_:
{
lean_object* v___x_4643_; lean_object* v___x_4644_; uint8_t v___x_4645_; 
v___x_4643_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_4618_, v_fst_4638_);
v___x_4644_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_renamePoly(v_p_4619_, v_fst_4638_);
v___x_4645_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_4643_, v___x_4644_);
lean_dec(v___x_4644_);
lean_dec(v___x_4643_);
if (v___x_4645_ == 0)
{
lean_object* v___x_4646_; lean_object* v___x_4648_; 
lean_dec(v_snd_4639_);
lean_dec(v_fst_4638_);
lean_dec(v_inst_4634_);
lean_dec(v_inst_4632_);
lean_dec_ref(v_arg_4631_);
lean_dec_ref(v___x_4630_);
lean_dec_ref(v_mod_4629_);
lean_dec(v_toBind_4628_);
lean_dec(v___f_4627_);
lean_dec_ref(v_r_4626_);
lean_dec_ref(v_arg_4625_);
lean_dec_ref(v_r_4624_);
lean_dec_ref(v_arg_4623_);
lean_dec(v_re_4622_);
lean_dec(v_re_4621_);
v___x_4646_ = lean_box(0);
if (v_isShared_4642_ == 0)
{
lean_ctor_set(v___x_4641_, 1, v_snd_4637_);
lean_ctor_set(v___x_4641_, 0, v___x_4646_);
v___x_4648_ = v___x_4641_;
goto v_reusejp_4647_;
}
else
{
lean_object* v_reuseFailAlloc_4650_; 
v_reuseFailAlloc_4650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4650_, 0, v___x_4646_);
lean_ctor_set(v_reuseFailAlloc_4650_, 1, v_snd_4637_);
v___x_4648_ = v_reuseFailAlloc_4650_;
goto v_reusejp_4647_;
}
v_reusejp_4647_:
{
lean_object* v___x_4649_; 
v___x_4649_ = lean_apply_2(v_toPure_4620_, lean_box(0), v___x_4648_);
return v___x_4649_;
}
}
else
{
lean_object* v___f_4651_; lean_object* v___x_4652_; lean_object* v___x_4653_; lean_object* v___x_4654_; lean_object* v___x_4655_; lean_object* v___f_4656_; lean_object* v___f_4657_; lean_object* v___f_4658_; lean_object* v___x_4659_; lean_object* v___x_4660_; lean_object* v___x_4661_; lean_object* v___x_4662_; 
lean_del_object(v___x_4641_);
lean_inc_n(v_toPure_4620_, 2);
v___f_4651_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_getOne___redArg___lam__2), 3, 2);
lean_closure_set(v___f_4651_, 0, v_snd_4637_);
lean_closure_set(v___f_4651_, 1, v_toPure_4620_);
v___x_4652_ = l_Lean_Grind_Linarith_Expr_renameVars(v_re_4621_, v_fst_4638_);
v___x_4653_ = l_Lean_Grind_Linarith_Expr_renameVars(v_re_4622_, v_fst_4638_);
lean_dec(v_fst_4638_);
v___x_4654_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_arg_4623_, v_r_4624_);
v___x_4655_ = l_Lean_Meta_Sym_Simp_Result_getResultExpr(v_arg_4625_, v_r_4626_);
lean_inc(v_inst_4632_);
lean_inc_ref(v_arg_4623_);
lean_inc_ref_n(v___x_4655_, 2);
lean_inc_ref(v_mod_4629_);
lean_inc_n(v_toBind_4628_, 3);
v___f_4656_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__4___boxed), 14, 11);
lean_closure_set(v___f_4656_, 0, v_r_4626_);
lean_closure_set(v___f_4656_, 1, v___f_4627_);
lean_closure_set(v___f_4656_, 2, v_toPure_4620_);
lean_closure_set(v___f_4656_, 3, v_toBind_4628_);
lean_closure_set(v___f_4656_, 4, v_mod_4629_);
lean_closure_set(v___f_4656_, 5, v___x_4630_);
lean_closure_set(v___f_4656_, 6, v_arg_4631_);
lean_closure_set(v___f_4656_, 7, v_arg_4625_);
lean_closure_set(v___f_4656_, 8, v___x_4655_);
lean_closure_set(v___f_4656_, 9, v_arg_4623_);
lean_closure_set(v___f_4656_, 10, v_inst_4632_);
lean_inc_ref(v___y_4633_);
v___f_4657_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_4657_, 0, v___f_4656_);
lean_closure_set(v___f_4657_, 1, v___y_4633_);
lean_inc_ref(v___x_4654_);
lean_inc_ref(v___f_4657_);
v___f_4658_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__7), 10, 9);
lean_closure_set(v___f_4658_, 0, v_r_4624_);
lean_closure_set(v___f_4658_, 1, v_toPure_4620_);
lean_closure_set(v___f_4658_, 2, v_toBind_4628_);
lean_closure_set(v___f_4658_, 3, v___f_4657_);
lean_closure_set(v___f_4658_, 4, v_arg_4623_);
lean_closure_set(v___f_4658_, 5, v___x_4654_);
lean_closure_set(v___f_4658_, 6, v___x_4655_);
lean_closure_set(v___f_4658_, 7, v_inst_4632_);
lean_closure_set(v___f_4658_, 8, v___f_4657_);
v___x_4659_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___boxed), 11, 6);
lean_closure_set(v___x_4659_, 0, v_mod_4629_);
lean_closure_set(v___x_4659_, 1, v_snd_4639_);
lean_closure_set(v___x_4659_, 2, v___x_4654_);
lean_closure_set(v___x_4659_, 3, v___x_4655_);
lean_closure_set(v___x_4659_, 4, v___x_4652_);
lean_closure_set(v___x_4659_, 5, v___x_4653_);
v___x_4660_ = lean_apply_2(v_inst_4634_, lean_box(0), v___x_4659_);
v___x_4661_ = lean_apply_4(v_toBind_4628_, lean_box(0), lean_box(0), v___x_4660_, v___f_4651_);
v___x_4662_ = lean_apply_4(v_toBind_4628_, lean_box(0), lean_box(0), v___x_4661_, v___f_4658_);
return v___x_4662_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3___boxed(lean_object** _args){
lean_object* v_p_4664_ = _args[0];
lean_object* v_p_4665_ = _args[1];
lean_object* v_toPure_4666_ = _args[2];
lean_object* v_re_4667_ = _args[3];
lean_object* v_re_4668_ = _args[4];
lean_object* v_arg_4669_ = _args[5];
lean_object* v_r_4670_ = _args[6];
lean_object* v_arg_4671_ = _args[7];
lean_object* v_r_4672_ = _args[8];
lean_object* v___f_4673_ = _args[9];
lean_object* v_toBind_4674_ = _args[10];
lean_object* v_mod_4675_ = _args[11];
lean_object* v___x_4676_ = _args[12];
lean_object* v_arg_4677_ = _args[13];
lean_object* v_inst_4678_ = _args[14];
lean_object* v___y_4679_ = _args[15];
lean_object* v_inst_4680_ = _args[16];
lean_object* v_____x_4681_ = _args[17];
_start:
{
lean_object* v_res_4682_; 
v_res_4682_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3(v_p_4664_, v_p_4665_, v_toPure_4666_, v_re_4667_, v_re_4668_, v_arg_4669_, v_r_4670_, v_arg_4671_, v_r_4672_, v___f_4673_, v_toBind_4674_, v_mod_4675_, v___x_4676_, v_arg_4677_, v_inst_4678_, v___y_4679_, v_inst_4680_, v_____x_4681_);
lean_dec_ref(v___y_4679_);
lean_dec(v_p_4665_);
lean_dec(v_p_4664_);
return v_res_4682_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5(lean_object* v_nl_4683_, lean_object* v_toPure_4684_, lean_object* v_arg_4685_, lean_object* v_arg_4686_, lean_object* v___f_4687_, lean_object* v_toBind_4688_, lean_object* v_mod_4689_, lean_object* v___x_4690_, lean_object* v_arg_4691_, lean_object* v_inst_4692_, lean_object* v___y_4693_, lean_object* v_inst_4694_, lean_object* v_inst_4695_, lean_object* v_____x_4696_){
_start:
{
lean_object* v_fst_4697_; lean_object* v_snd_4698_; lean_object* v___x_4700_; uint8_t v_isShared_4701_; uint8_t v_isSharedCheck_4714_; 
v_fst_4697_ = lean_ctor_get(v_____x_4696_, 0);
v_snd_4698_ = lean_ctor_get(v_____x_4696_, 1);
v_isSharedCheck_4714_ = !lean_is_exclusive(v_____x_4696_);
if (v_isSharedCheck_4714_ == 0)
{
v___x_4700_ = v_____x_4696_;
v_isShared_4701_ = v_isSharedCheck_4714_;
goto v_resetjp_4699_;
}
else
{
lean_inc(v_snd_4698_);
lean_inc(v_fst_4697_);
lean_dec(v_____x_4696_);
v___x_4700_ = lean_box(0);
v_isShared_4701_ = v_isSharedCheck_4714_;
goto v_resetjp_4699_;
}
v_resetjp_4699_:
{
lean_object* v_r_4702_; lean_object* v_re_4703_; lean_object* v_p_4704_; lean_object* v_r_4705_; lean_object* v_re_4706_; lean_object* v_p_4707_; lean_object* v___f_4708_; lean_object* v___x_4710_; 
v_r_4702_ = lean_ctor_get(v_nl_4683_, 0);
lean_inc_ref(v_r_4702_);
v_re_4703_ = lean_ctor_get(v_nl_4683_, 1);
lean_inc_n(v_re_4703_, 2);
v_p_4704_ = lean_ctor_get(v_nl_4683_, 2);
lean_inc(v_p_4704_);
lean_dec_ref(v_nl_4683_);
v_r_4705_ = lean_ctor_get(v_fst_4697_, 0);
lean_inc_ref(v_r_4705_);
v_re_4706_ = lean_ctor_get(v_fst_4697_, 1);
lean_inc_n(v_re_4706_, 2);
v_p_4707_ = lean_ctor_get(v_fst_4697_, 2);
lean_inc(v_p_4707_);
lean_dec(v_fst_4697_);
lean_inc_ref(v___y_4693_);
lean_inc(v_toBind_4688_);
v___f_4708_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__3___boxed), 18, 17);
lean_closure_set(v___f_4708_, 0, v_p_4704_);
lean_closure_set(v___f_4708_, 1, v_p_4707_);
lean_closure_set(v___f_4708_, 2, v_toPure_4684_);
lean_closure_set(v___f_4708_, 3, v_re_4703_);
lean_closure_set(v___f_4708_, 4, v_re_4706_);
lean_closure_set(v___f_4708_, 5, v_arg_4685_);
lean_closure_set(v___f_4708_, 6, v_r_4702_);
lean_closure_set(v___f_4708_, 7, v_arg_4686_);
lean_closure_set(v___f_4708_, 8, v_r_4705_);
lean_closure_set(v___f_4708_, 9, v___f_4687_);
lean_closure_set(v___f_4708_, 10, v_toBind_4688_);
lean_closure_set(v___f_4708_, 11, v_mod_4689_);
lean_closure_set(v___f_4708_, 12, v___x_4690_);
lean_closure_set(v___f_4708_, 13, v_arg_4691_);
lean_closure_set(v___f_4708_, 14, v_inst_4692_);
lean_closure_set(v___f_4708_, 15, v___y_4693_);
lean_closure_set(v___f_4708_, 16, v_inst_4694_);
if (v_isShared_4701_ == 0)
{
lean_ctor_set_tag(v___x_4700_, 2);
lean_ctor_set(v___x_4700_, 1, v_re_4706_);
lean_ctor_set(v___x_4700_, 0, v_re_4703_);
v___x_4710_ = v___x_4700_;
goto v_reusejp_4709_;
}
else
{
lean_object* v_reuseFailAlloc_4713_; 
v_reuseFailAlloc_4713_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4713_, 0, v_re_4703_);
lean_ctor_set(v_reuseFailAlloc_4713_, 1, v_re_4706_);
v___x_4710_ = v_reuseFailAlloc_4713_;
goto v_reusejp_4709_;
}
v_reusejp_4709_:
{
lean_object* v___x_4711_; lean_object* v___x_4712_; 
v___x_4711_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_compactVars___redArg(v_inst_4695_, v___x_4710_, v_snd_4698_);
v___x_4712_ = lean_apply_4(v_toBind_4688_, lean_box(0), lean_box(0), v___x_4711_, v___f_4708_);
return v___x_4712_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5___boxed(lean_object* v_nl_4715_, lean_object* v_toPure_4716_, lean_object* v_arg_4717_, lean_object* v_arg_4718_, lean_object* v___f_4719_, lean_object* v_toBind_4720_, lean_object* v_mod_4721_, lean_object* v___x_4722_, lean_object* v_arg_4723_, lean_object* v_inst_4724_, lean_object* v___y_4725_, lean_object* v_inst_4726_, lean_object* v_inst_4727_, lean_object* v_____x_4728_){
_start:
{
lean_object* v_res_4729_; 
v_res_4729_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5(v_nl_4715_, v_toPure_4716_, v_arg_4717_, v_arg_4718_, v___f_4719_, v_toBind_4720_, v_mod_4721_, v___x_4722_, v_arg_4723_, v_inst_4724_, v___y_4725_, v_inst_4726_, v_inst_4727_, v_____x_4728_);
lean_dec_ref(v___y_4725_);
return v_res_4729_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6(lean_object* v_toPure_4730_, lean_object* v_arg_4731_, lean_object* v_arg_4732_, lean_object* v___f_4733_, lean_object* v_toBind_4734_, lean_object* v_mod_4735_, lean_object* v___x_4736_, lean_object* v_arg_4737_, lean_object* v_inst_4738_, lean_object* v_inst_4739_, lean_object* v_inst_4740_, lean_object* v_simpAtom_4741_, lean_object* v_nl_4742_, lean_object* v___y_4743_, lean_object* v___y_4744_){
_start:
{
lean_object* v___f_4745_; lean_object* v___x_4746_; lean_object* v___x_4747_; 
lean_inc_ref(v_inst_4740_);
lean_inc(v_inst_4739_);
lean_inc_ref(v___y_4743_);
lean_inc(v_inst_4738_);
lean_inc(v_toBind_4734_);
lean_inc_ref(v_arg_4732_);
v___f_4745_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__5___boxed), 14, 13);
lean_closure_set(v___f_4745_, 0, v_nl_4742_);
lean_closure_set(v___f_4745_, 1, v_toPure_4730_);
lean_closure_set(v___f_4745_, 2, v_arg_4731_);
lean_closure_set(v___f_4745_, 3, v_arg_4732_);
lean_closure_set(v___f_4745_, 4, v___f_4733_);
lean_closure_set(v___f_4745_, 5, v_toBind_4734_);
lean_closure_set(v___f_4745_, 6, v_mod_4735_);
lean_closure_set(v___f_4745_, 7, v___x_4736_);
lean_closure_set(v___f_4745_, 8, v_arg_4737_);
lean_closure_set(v___f_4745_, 9, v_inst_4738_);
lean_closure_set(v___f_4745_, 10, v___y_4743_);
lean_closure_set(v___f_4745_, 11, v_inst_4739_);
lean_closure_set(v___f_4745_, 12, v_inst_4740_);
v___x_4746_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___redArg(v_inst_4740_, v_inst_4738_, v_inst_4739_, v_simpAtom_4741_, v_arg_4732_, v___y_4743_, v___y_4744_);
v___x_4747_ = lean_apply_4(v_toBind_4734_, lean_box(0), lean_box(0), v___x_4746_, v___f_4745_);
return v___x_4747_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6___boxed(lean_object* v_toPure_4748_, lean_object* v_arg_4749_, lean_object* v_arg_4750_, lean_object* v___f_4751_, lean_object* v_toBind_4752_, lean_object* v_mod_4753_, lean_object* v___x_4754_, lean_object* v_arg_4755_, lean_object* v_inst_4756_, lean_object* v_inst_4757_, lean_object* v_inst_4758_, lean_object* v_simpAtom_4759_, lean_object* v_nl_4760_, lean_object* v___y_4761_, lean_object* v___y_4762_){
_start:
{
lean_object* v_res_4763_; 
v_res_4763_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6(v_toPure_4748_, v_arg_4749_, v_arg_4750_, v___f_4751_, v_toBind_4752_, v_mod_4753_, v___x_4754_, v_arg_4755_, v_inst_4756_, v_inst_4757_, v_inst_4758_, v_simpAtom_4759_, v_nl_4760_, v___y_4761_, v___y_4762_);
lean_dec_ref(v___y_4761_);
return v_res_4763_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8(lean_object* v___x_4764_, lean_object* v_val_4765_, lean_object* v_toPure_4766_, lean_object* v_arg_4767_, lean_object* v_arg_4768_, lean_object* v___f_4769_, lean_object* v_toBind_4770_, lean_object* v___x_4771_, lean_object* v_arg_4772_, lean_object* v_inst_4773_, lean_object* v_inst_4774_, lean_object* v_inst_4775_, lean_object* v_simpAtom_4776_, lean_object* v___x_4777_, lean_object* v_____do__lift_4778_){
_start:
{
lean_object* v_modules_4779_; lean_object* v_mod_4780_; lean_object* v___f_4781_; lean_object* v___x_4782_; lean_object* v___x_4783_; lean_object* v___x_4784_; 
v_modules_4779_ = lean_ctor_get(v_____do__lift_4778_, 8);
v_mod_4780_ = lean_array_get_borrowed(v___x_4764_, v_modules_4779_, v_val_4765_);
lean_inc(v_simpAtom_4776_);
lean_inc_ref_n(v_inst_4775_, 2);
lean_inc_n(v_inst_4774_, 2);
lean_inc(v_inst_4773_);
lean_inc_n(v_mod_4780_, 2);
lean_inc_ref(v_arg_4767_);
v___f_4781_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__6___boxed), 15, 12);
lean_closure_set(v___f_4781_, 0, v_toPure_4766_);
lean_closure_set(v___f_4781_, 1, v_arg_4767_);
lean_closure_set(v___f_4781_, 2, v_arg_4768_);
lean_closure_set(v___f_4781_, 3, v___f_4769_);
lean_closure_set(v___f_4781_, 4, v_toBind_4770_);
lean_closure_set(v___f_4781_, 5, v_mod_4780_);
lean_closure_set(v___f_4781_, 6, v___x_4771_);
lean_closure_set(v___f_4781_, 7, v_arg_4772_);
lean_closure_set(v___f_4781_, 8, v_inst_4773_);
lean_closure_set(v___f_4781_, 9, v_inst_4774_);
lean_closure_set(v___f_4781_, 10, v_inst_4775_);
lean_closure_set(v___f_4781_, 11, v_simpAtom_4776_);
v___x_4782_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_visit___boxed), 8, 6);
lean_closure_set(v___x_4782_, 0, lean_box(0));
lean_closure_set(v___x_4782_, 1, v_inst_4775_);
lean_closure_set(v___x_4782_, 2, v_inst_4773_);
lean_closure_set(v___x_4782_, 3, v_inst_4774_);
lean_closure_set(v___x_4782_, 4, v_simpAtom_4776_);
lean_closure_set(v___x_4782_, 5, v_arg_4767_);
v___x_4783_ = lean_alloc_closure((void*)(l_ReaderT_bind___boxed), 8, 7);
lean_closure_set(v___x_4783_, 0, lean_box(0));
lean_closure_set(v___x_4783_, 1, lean_box(0));
lean_closure_set(v___x_4783_, 2, v___x_4777_);
lean_closure_set(v___x_4783_, 3, lean_box(0));
lean_closure_set(v___x_4783_, 4, lean_box(0));
lean_closure_set(v___x_4783_, 5, v___x_4782_);
lean_closure_set(v___x_4783_, 6, v___f_4781_);
v___x_4784_ = l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_runVisit___redArg(v_inst_4775_, v_inst_4774_, v_mod_4780_, v___x_4783_);
return v___x_4784_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8___boxed(lean_object* v___x_4785_, lean_object* v_val_4786_, lean_object* v_toPure_4787_, lean_object* v_arg_4788_, lean_object* v_arg_4789_, lean_object* v___f_4790_, lean_object* v_toBind_4791_, lean_object* v___x_4792_, lean_object* v_arg_4793_, lean_object* v_inst_4794_, lean_object* v_inst_4795_, lean_object* v_inst_4796_, lean_object* v_simpAtom_4797_, lean_object* v___x_4798_, lean_object* v_____do__lift_4799_){
_start:
{
lean_object* v_res_4800_; 
v_res_4800_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8(v___x_4785_, v_val_4786_, v_toPure_4787_, v_arg_4788_, v_arg_4789_, v___f_4790_, v_toBind_4791_, v___x_4792_, v_arg_4793_, v_inst_4794_, v_inst_4795_, v_inst_4796_, v_simpAtom_4797_, v___x_4798_, v_____do__lift_4799_);
lean_dec_ref(v_____do__lift_4799_);
lean_dec(v_val_4786_);
lean_dec_ref(v___x_4785_);
return v_res_4800_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9(lean_object* v___x_4802_, lean_object* v_toPure_4803_, lean_object* v_arg_4804_, lean_object* v_arg_4805_, lean_object* v___f_4806_, lean_object* v_toBind_4807_, lean_object* v___x_4808_, lean_object* v_arg_4809_, lean_object* v_inst_4810_, lean_object* v_inst_4811_, lean_object* v_inst_4812_, lean_object* v_simpAtom_4813_, lean_object* v___x_4814_, lean_object* v_____x_4815_){
_start:
{
if (lean_obj_tag(v_____x_4815_) == 1)
{
lean_object* v_val_4816_; lean_object* v___f_4817_; lean_object* v___x_4818_; lean_object* v___x_4819_; lean_object* v___x_4820_; 
v_val_4816_ = lean_ctor_get(v_____x_4815_, 0);
lean_inc(v_val_4816_);
lean_dec_ref_known(v_____x_4815_, 1);
lean_inc(v_inst_4810_);
lean_inc(v_toBind_4807_);
v___f_4817_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__8___boxed), 15, 14);
lean_closure_set(v___f_4817_, 0, v___x_4802_);
lean_closure_set(v___f_4817_, 1, v_val_4816_);
lean_closure_set(v___f_4817_, 2, v_toPure_4803_);
lean_closure_set(v___f_4817_, 3, v_arg_4804_);
lean_closure_set(v___f_4817_, 4, v_arg_4805_);
lean_closure_set(v___f_4817_, 5, v___f_4806_);
lean_closure_set(v___f_4817_, 6, v_toBind_4807_);
lean_closure_set(v___f_4817_, 7, v___x_4808_);
lean_closure_set(v___f_4817_, 8, v_arg_4809_);
lean_closure_set(v___f_4817_, 9, v_inst_4810_);
lean_closure_set(v___f_4817_, 10, v_inst_4811_);
lean_closure_set(v___f_4817_, 11, v_inst_4812_);
lean_closure_set(v___f_4817_, 12, v_simpAtom_4813_);
lean_closure_set(v___f_4817_, 13, v___x_4814_);
v___x_4818_ = ((lean_object*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9___closed__0));
v___x_4819_ = lean_apply_2(v_inst_4810_, lean_box(0), v___x_4818_);
v___x_4820_ = lean_apply_4(v_toBind_4807_, lean_box(0), lean_box(0), v___x_4819_, v___f_4817_);
return v___x_4820_;
}
else
{
lean_object* v___x_4821_; lean_object* v___x_4822_; 
lean_dec(v_____x_4815_);
lean_dec_ref(v___x_4814_);
lean_dec(v_simpAtom_4813_);
lean_dec_ref(v_inst_4812_);
lean_dec(v_inst_4811_);
lean_dec(v_inst_4810_);
lean_dec_ref(v_arg_4809_);
lean_dec_ref(v___x_4808_);
lean_dec(v_toBind_4807_);
lean_dec(v___f_4806_);
lean_dec_ref(v_arg_4805_);
lean_dec_ref(v_arg_4804_);
lean_dec_ref(v___x_4802_);
v___x_4821_ = lean_box(0);
v___x_4822_ = lean_apply_2(v_toPure_4803_, lean_box(0), v___x_4821_);
return v___x_4822_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg(lean_object* v_inst_4823_, lean_object* v_inst_4824_, lean_object* v_inst_4825_, lean_object* v_e_4826_, lean_object* v_simpAtom_4827_){
_start:
{
lean_object* v_toApplicative_4828_; lean_object* v_toBind_4829_; lean_object* v___f_4830_; lean_object* v___f_4831_; lean_object* v___f_4832_; lean_object* v___f_4833_; lean_object* v___x_4834_; lean_object* v___x_4835_; lean_object* v___x_4836_; lean_object* v___x_4837_; lean_object* v___x_4838_; lean_object* v___x_4839_; lean_object* v_toPure_4840_; lean_object* v___x_4844_; uint8_t v___x_4845_; 
v_toApplicative_4828_ = lean_ctor_get(v_inst_4823_, 0);
v_toBind_4829_ = lean_ctor_get(v_inst_4823_, 1);
lean_inc(v_toBind_4829_);
lean_inc_ref_n(v_inst_4823_, 7);
v___f_4830_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__1), 6, 1);
lean_closure_set(v___f_4830_, 0, v_inst_4823_);
v___f_4831_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__4), 6, 1);
lean_closure_set(v___f_4831_, 0, v_inst_4823_);
v___f_4832_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__7), 6, 1);
lean_closure_set(v___f_4832_, 0, v_inst_4823_);
v___f_4833_ = lean_alloc_closure((void*)(l_StateT_instMonad___redArg___lam__9), 6, 1);
lean_closure_set(v___f_4833_, 0, v_inst_4823_);
v___x_4834_ = lean_alloc_closure((void*)(l_StateT_map), 8, 3);
lean_closure_set(v___x_4834_, 0, lean_box(0));
lean_closure_set(v___x_4834_, 1, lean_box(0));
lean_closure_set(v___x_4834_, 2, v_inst_4823_);
v___x_4835_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4835_, 0, v___x_4834_);
lean_ctor_set(v___x_4835_, 1, v___f_4830_);
v___x_4836_ = lean_alloc_closure((void*)(l_StateT_pure), 6, 3);
lean_closure_set(v___x_4836_, 0, lean_box(0));
lean_closure_set(v___x_4836_, 1, lean_box(0));
lean_closure_set(v___x_4836_, 2, v_inst_4823_);
v___x_4837_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4837_, 0, v___x_4835_);
lean_ctor_set(v___x_4837_, 1, v___x_4836_);
lean_ctor_set(v___x_4837_, 2, v___f_4831_);
lean_ctor_set(v___x_4837_, 3, v___f_4832_);
lean_ctor_set(v___x_4837_, 4, v___f_4833_);
v___x_4838_ = lean_alloc_closure((void*)(l_StateT_bind), 8, 3);
lean_closure_set(v___x_4838_, 0, lean_box(0));
lean_closure_set(v___x_4838_, 1, lean_box(0));
lean_closure_set(v___x_4838_, 2, v_inst_4823_);
v___x_4839_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4839_, 0, v___x_4837_);
lean_ctor_set(v___x_4839_, 1, v___x_4838_);
v_toPure_4840_ = lean_ctor_get(v_toApplicative_4828_, 1);
lean_inc(v_toPure_4840_);
v___x_4844_ = l_Lean_Expr_cleanupAnnotations(v_e_4826_);
v___x_4845_ = l_Lean_Expr_isApp(v___x_4844_);
if (v___x_4845_ == 0)
{
lean_dec_ref(v___x_4844_);
lean_dec_ref_known(v___x_4839_, 2);
lean_dec(v_toBind_4829_);
lean_dec(v_simpAtom_4827_);
lean_dec_ref(v_e_4826_);
lean_dec(v_inst_4825_);
lean_dec(v_inst_4824_);
lean_dec_ref(v_inst_4823_);
goto v___jp_4841_;
}
else
{
lean_object* v___x_4846_; uint8_t v___x_4847_; 
v___x_4846_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4844_);
v___x_4847_ = l_Lean_Expr_isApp(v___x_4846_);
if (v___x_4847_ == 0)
{
lean_dec_ref(v___x_4846_);
lean_dec_ref(v___x_4844_);
lean_dec_ref_known(v___x_4839_, 2);
lean_dec(v_toBind_4829_);
lean_dec(v_simpAtom_4827_);
lean_dec_ref(v_e_4826_);
lean_dec(v_inst_4825_);
lean_dec(v_inst_4824_);
lean_dec_ref(v_inst_4823_);
goto v___jp_4841_;
}
else
{
lean_object* v___x_4848_; uint8_t v___x_4849_; 
v___x_4848_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4846_);
v___x_4849_ = l_Lean_Expr_isApp(v___x_4848_);
if (v___x_4849_ == 0)
{
lean_dec_ref(v___x_4848_);
lean_dec_ref(v___x_4846_);
lean_dec_ref(v___x_4844_);
lean_dec_ref_known(v___x_4839_, 2);
lean_dec(v_toBind_4829_);
lean_dec(v_simpAtom_4827_);
lean_dec_ref(v_e_4826_);
lean_dec(v_inst_4825_);
lean_dec(v_inst_4824_);
lean_dec_ref(v_inst_4823_);
goto v___jp_4841_;
}
else
{
lean_object* v___x_4850_; lean_object* v___x_4851_; lean_object* v___x_4852_; uint8_t v___x_4853_; 
v___x_4850_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4848_);
v___x_4851_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__0));
v___x_4852_ = ((lean_object*)(l___private_Lean_Meta_Sym_Arith_Module_0__Lean_Meta_Sym_Arith_mkCertificate___closed__1));
v___x_4853_ = l_Lean_Expr_isConstOf(v___x_4850_, v___x_4852_);
lean_dec_ref(v___x_4850_);
if (v___x_4853_ == 0)
{
lean_dec_ref(v___x_4848_);
lean_dec_ref(v___x_4846_);
lean_dec_ref(v___x_4844_);
lean_dec_ref_known(v___x_4839_, 2);
lean_dec(v_toBind_4829_);
lean_dec(v_simpAtom_4827_);
lean_dec_ref(v_e_4826_);
lean_dec(v_inst_4825_);
lean_dec(v_inst_4824_);
lean_dec_ref(v_inst_4823_);
goto v___jp_4841_;
}
else
{
lean_object* v_arg_4854_; lean_object* v_arg_4855_; lean_object* v_arg_4856_; lean_object* v___f_4857_; lean_object* v___x_4858_; lean_object* v___f_4859_; lean_object* v___x_4860_; lean_object* v___x_4861_; lean_object* v___x_4862_; 
v_arg_4854_ = lean_ctor_get(v___x_4844_, 1);
lean_inc_ref(v_arg_4854_);
lean_dec_ref(v___x_4844_);
v_arg_4855_ = lean_ctor_get(v___x_4846_, 1);
lean_inc_ref(v_arg_4855_);
lean_dec_ref(v___x_4846_);
v_arg_4856_ = lean_ctor_get(v___x_4848_, 1);
lean_inc_ref_n(v_arg_4856_, 2);
lean_dec_ref(v___x_4848_);
lean_inc(v_toPure_4840_);
v___f_4857_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__0___boxed), 5, 2);
lean_closure_set(v___f_4857_, 0, v_e_4826_);
lean_closure_set(v___f_4857_, 1, v_toPure_4840_);
v___x_4858_ = l_Lean_Meta_Sym_Arith_instInhabitedModule_default;
lean_inc(v_inst_4824_);
lean_inc(v_toBind_4829_);
v___f_4859_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg___lam__9), 14, 13);
lean_closure_set(v___f_4859_, 0, v___x_4858_);
lean_closure_set(v___f_4859_, 1, v_toPure_4840_);
lean_closure_set(v___f_4859_, 2, v_arg_4855_);
lean_closure_set(v___f_4859_, 3, v_arg_4854_);
lean_closure_set(v___f_4859_, 4, v___f_4857_);
lean_closure_set(v___f_4859_, 5, v_toBind_4829_);
lean_closure_set(v___f_4859_, 6, v___x_4851_);
lean_closure_set(v___f_4859_, 7, v_arg_4856_);
lean_closure_set(v___f_4859_, 8, v_inst_4824_);
lean_closure_set(v___f_4859_, 9, v_inst_4825_);
lean_closure_set(v___f_4859_, 10, v_inst_4823_);
lean_closure_set(v___f_4859_, 11, v_simpAtom_4827_);
lean_closure_set(v___f_4859_, 12, v___x_4839_);
v___x_4860_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Arith_classifyModule_x3f___boxed), 8, 1);
lean_closure_set(v___x_4860_, 0, v_arg_4856_);
v___x_4861_ = lean_apply_2(v_inst_4824_, lean_box(0), v___x_4860_);
v___x_4862_ = lean_apply_4(v_toBind_4829_, lean_box(0), lean_box(0), v___x_4861_, v___f_4859_);
return v___x_4862_;
}
}
}
}
v___jp_4841_:
{
lean_object* v___x_4842_; lean_object* v___x_4843_; 
v___x_4842_ = lean_box(0);
v___x_4843_ = lean_apply_2(v_toPure_4840_, lean_box(0), v___x_4842_);
return v___x_4843_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Arith_proveAddEq_x3f(lean_object* v_m_4863_, lean_object* v_inst_4864_, lean_object* v_inst_4865_, lean_object* v_inst_4866_, lean_object* v_e_4867_, lean_object* v_simpAtom_4868_){
_start:
{
lean_object* v___x_4869_; 
v___x_4869_ = l_Lean_Meta_Sym_Arith_proveAddEq_x3f___redArg(v_inst_4864_, v_inst_4865_, v_inst_4866_, v_e_4867_, v_simpAtom_4868_);
return v___x_4869_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_App(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Functions(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Norm(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Arith_ToExpr(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Canon(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_SynthInstance(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_LitValues(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_IntInstTesters(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_VarRename(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_RArray(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Module_NatModuleNorm(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Arith_Module(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Arith_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Functions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_ToExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Canon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_IntInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_VarRename(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_RArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Module_NatModuleNorm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Arith_Module(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Arith_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_Result(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Simp_App(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_Functions(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_Norm(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Arith_ToExpr(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Canon(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_SynthInstance(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_LitValues(uint8_t builtin);
lean_object* initialize_Lean_Meta_NatInstTesters(uint8_t builtin);
lean_object* initialize_Lean_Meta_IntInstTesters(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_VarRename(uint8_t builtin);
lean_object* initialize_Lean_Meta_AppBuilder(uint8_t builtin);
lean_object* initialize_Lean_Data_RArray(uint8_t builtin);
lean_object* initialize_Init_Grind_Module_NatModuleNorm(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Arith_Module(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Arith_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Simp_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_Functions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_Norm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Arith_ToExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Canon(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_SynthInstance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_NatInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_IntInstTesters(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_VarRename(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_AppBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_RArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Module_NatModuleNorm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Arith_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Arith_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Arith_Module(builtin);
}
#ifdef __cplusplus
}
#endif
